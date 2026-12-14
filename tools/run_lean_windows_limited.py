"""Run one local Lean workload with Windows job-wide CPU and memory limits."""

import argparse
import ctypes
from ctypes import wintypes
from datetime import datetime, timezone
from errno import EACCES, EAGAIN, EDEADLK
import json
from pathlib import Path
import subprocess
import sys
import time


DWORD = wintypes.DWORD
SIZE_T = ctypes.c_size_t
HANDLE = wintypes.HANDLE
MIB = 1024 * 1024
MAX_JOB_MEMORY_MIB = 12 * 1024
MEMORY_CEILING_EXIT_CODE = 137
EXTENDED_LIMITS = 9
CPU_RATE_CONTROL = 15
JOB_PROCESS_IDS = 3
JOB_ACCOUNTING = 1
JOB_MEMORY_LIMIT = 0x0200
KILL_ON_JOB_CLOSE = 0x2000
CPU_HARD_CAP = 0x0001 | 0x0004
CPU_RATE = 5000
LOCK = Path(__file__).resolve().parents[1] / ".build/companion-lean-resource.lock"
STATUS = LOCK.with_name("companion-lean-resource-status.json")


class BasicLimits(ctypes.Structure):
    _fields_ = [
        ("process_time", ctypes.c_longlong), ("job_time", ctypes.c_longlong),
        ("flags", DWORD), ("min_working_set", SIZE_T), ("max_working_set", SIZE_T),
        ("active_process_limit", DWORD), ("affinity", SIZE_T), ("priority_class", DWORD),
        ("scheduling_class", DWORD),
    ]


class IoCounters(ctypes.Structure):
    _fields_ = [(name, ctypes.c_ulonglong) for name in (
        "read_ops", "write_ops", "other_ops", "read_bytes", "write_bytes", "other_bytes",
    )]


class ExtendedLimits(ctypes.Structure):
    _fields_ = [
        ("basic", BasicLimits), ("io", IoCounters), ("process_memory", SIZE_T),
        ("job_memory", SIZE_T), ("peak_process_memory", SIZE_T), ("peak_job_memory", SIZE_T),
    ]


class CpuRate(ctypes.Structure):
    _fields_ = [("flags", DWORD), ("rate", DWORD)]


class MemoryStatus(ctypes.Structure):
    _fields_ = [("length", DWORD), ("load", DWORD), ("total_physical", ctypes.c_ulonglong)] + [
        (name, ctypes.c_ulonglong) for name in (
            "available_physical", "total_page", "available_page", "total_virtual",
            "available_virtual", "extended_virtual",
        )
    ]


class ProcessMemory(ctypes.Structure):
    _fields_ = [("length", DWORD), ("page_faults", DWORD)] + [
        (name, SIZE_T) for name in (
            "peak_working_set", "working_set", "peak_paged_pool", "paged_pool",
            "peak_nonpaged_pool", "nonpaged_pool", "pagefile_usage", "peak_pagefile_usage",
        )
    ]


class JobAccounting(ctypes.Structure):
    _fields_ = [
        ("user_time", ctypes.c_longlong), ("kernel_time", ctypes.c_longlong),
        ("period_user_time", ctypes.c_longlong), ("period_kernel_time", ctypes.c_longlong),
        ("page_faults", DWORD), ("process_count", DWORD),
        ("active_process_count", DWORD), ("terminated_process_count", DWORD),
    ]


def windows_api():
    api = ctypes.WinDLL("kernel32", use_last_error=True)
    declarations = (
        ("CreateJobObjectW", HANDLE, (ctypes.c_void_p, wintypes.LPCWSTR)),
        ("CloseHandle", wintypes.BOOL, (HANDLE,)),
        ("SetInformationJobObject", wintypes.BOOL, (HANDLE, ctypes.c_int, ctypes.c_void_p, DWORD)),
        ("QueryInformationJobObject", wintypes.BOOL,
         (HANDLE, ctypes.c_int, ctypes.c_void_p, DWORD, ctypes.POINTER(DWORD))),
        ("OpenProcess", HANDLE, (DWORD, wintypes.BOOL, DWORD)),
        ("GetExitCodeProcess", wintypes.BOOL, (HANDLE, ctypes.POINTER(DWORD))),
        ("K32GetProcessMemoryInfo", wintypes.BOOL, (HANDLE, ctypes.POINTER(ProcessMemory), DWORD)),
        ("AssignProcessToJobObject", wintypes.BOOL, (HANDLE, HANDLE)),
        ("TerminateJobObject", wintypes.BOOL, (HANDLE, wintypes.UINT)),
        ("GlobalMemoryStatusEx", wintypes.BOOL, (ctypes.POINTER(MemoryStatus),)),
    )
    for name, result, arguments in declarations:
        entry = getattr(api, name)
        entry.restype, entry.argtypes = result, arguments
    return api


def checked(result, operation):
    if not result:
        raise OSError(f"{operation}: {ctypes.WinError(ctypes.get_last_error())}")
    return result


def query(api, job, info_class, value):
    checked(api.QueryInformationJobObject(job, info_class, ctypes.byref(value),
                                          ctypes.sizeof(value), None), "Read back job limit")
    return value


def apply_caps(api, job, max_memory):
    memory = ExtendedLimits()
    memory.basic.flags = JOB_MEMORY_LIMIT | KILL_ON_JOB_CLOSE
    memory.job_memory = max_memory
    cpu = CpuRate(CPU_HARD_CAP, CPU_RATE)
    for info_class, value in ((EXTENDED_LIMITS, memory), (CPU_RATE_CONTROL, cpu)):
        checked(api.SetInformationJobObject(job, info_class, ctypes.byref(value),
                                            ctypes.sizeof(value)), "Set job limit")
    actual_memory = query(api, job, EXTENDED_LIMITS, ExtendedLimits())
    actual_cpu = query(api, job, CPU_RATE_CONTROL, CpuRate())
    if (actual_memory.basic.flags != memory.basic.flags or actual_memory.job_memory != max_memory
            or actual_cpu.flags != cpu.flags or actual_cpu.rate != CPU_RATE):
        raise RuntimeError("The kernel did not report both requested hard limits")


def working_set(api, job):
    capacity = 32
    while True:
        class JobProcessIds(ctypes.Structure):
            _fields_ = [("assigned", DWORD), ("returned", DWORD), ("ids", SIZE_T * capacity)]

        pids = JobProcessIds()
        if api.QueryInformationJobObject(job, JOB_PROCESS_IDS, ctypes.byref(pids), ctypes.sizeof(pids), None):
            break
        if ctypes.get_last_error() != 234:  # ERROR_MORE_DATA
            checked(False, "Read the job process list")
        capacity = max(capacity * 2, pids.assigned)

    total = 0
    for pid in pids.ids[:pids.returned]:
        handle = api.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
        if not handle and ctypes.get_last_error() == 87:
            continue  # The process exited since the job query.
        checked(handle, "Open a job member for memory accounting")
        try:
            memory = ProcessMemory()
            memory.length = ctypes.sizeof(memory)
            if not api.K32GetProcessMemoryInfo(handle, ctypes.byref(memory), memory.length):
                memory_error = ctypes.get_last_error()
                exit_code = DWORD()
                if api.GetExitCodeProcess(handle, ctypes.byref(exit_code)) and exit_code.value != 259:
                    continue
                raise OSError(f"Read the job member's working set: {ctypes.WinError(memory_error)}")
            total += memory.working_set
        finally:
            api.CloseHandle(handle)
    return total


def acquire_slot(stream, wait_seconds):
    import msvcrt

    deadline = time.monotonic() + wait_seconds
    reported = False
    stream.seek(0)
    while True:
        try:
            msvcrt.locking(stream.fileno(), msvcrt.LK_NBLCK, 1)
            return
        except OSError as error:
            if error.errno not in (EACCES, EAGAIN, EDEADLK):
                raise
            delay = deadline - time.monotonic()
            if delay <= 0:
                raise RuntimeError("Another capped companion workload holds the shared resource slot") from error
            if not reported:
                print("Waiting for the shared Lean resource slot", flush=True)
                reported = True
            time.sleep(min(2, delay))


def write_status(api, job, pid, max_memory, resident, result=None, *, memory_ceiling_reached=False):
    try:
        counts = query(api, job, JOB_ACCOUNTING, JobAccounting())
        payload = {
            "schema": "lean-companion-windows-job-status-v1",
            "observed_utc": datetime.now(timezone.utc).isoformat(),
            "launcher_pid": pid,
            "active_processes": counts.active_process_count,
            "accumulated_cpu_seconds": round((counts.user_time + counts.kernel_time) / 10_000_000, 3),
            "last_sampled_working_set_bytes": resident,
            "committed_memory_limit_bytes": max_memory,
            "cpu_percent_limit": CPU_RATE // 100,
            "exit_code": result,
            "working_set_ceiling_reached": memory_ceiling_reached,
        }
        temporary = STATUS.with_suffix(".tmp")
        temporary.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
        temporary.replace(STATUS)
    except OSError as error:
        print(f"Windows job status update unavailable: {error}", file=sys.stderr, flush=True)


def run_limited(api, command, folder, max_memory):
    job = checked(api.CreateJobObjectW(None, None), "Create resource job")
    child = None
    try:
        apply_caps(api, job, max_memory)
        # A small helper waits for one byte. No workload starts before it joins the job.
        gate = (
            "import subprocess, sys\n"
            "if sys.stdin.buffer.read(1) != b'1':\n"
            "    raise SystemExit(125)\n"
            "raise SystemExit(subprocess.call(sys.argv[1:], stdin=subprocess.DEVNULL))\n"
        )
        child = subprocess.Popen([sys.executable, "-B", "-c", gate, *command],
                                 cwd=folder, stdin=subprocess.PIPE)
        handle = checked(api.OpenProcess(0x0101, False, child.pid), "Open the waiting helper")
        try:
            checked(api.AssignProcessToJobObject(job, handle), "Attach helper and its future children to the job")
        finally:
            api.CloseHandle(handle)
        print(f"Windows hard caps active: CPU 50%, committed job memory {max_memory // MIB} MiB",
              flush=True)
        child.stdin.write(b"1")
        child.stdin.close()
        resident_peak = 0
        resident = 0
        memory_ceiling_reached = False
        next_report = time.monotonic()
        while True:
            try:
                result = child.wait(timeout=0.5)
                break
            except subprocess.TimeoutExpired:
                resident = working_set(api, job)
                resident_peak = max(resident_peak, resident)
                if resident >= max_memory:
                    print(f"Job working sets reached the {max_memory // MIB} MiB ceiling", file=sys.stderr,
                          flush=True)
                    checked(api.TerminateJobObject(job, MEMORY_CEILING_EXIT_CODE), "Stop the resource job")
                    child.wait(timeout=5)
                    result = MEMORY_CEILING_EXIT_CODE
                    memory_ceiling_reached = True
                    break
                now = time.monotonic()
                if now >= next_report:
                    write_status(api, job, child.pid, max_memory, resident)
                    next_report = now + 15
        write_status(api, job, child.pid, max_memory, resident, result,
                     memory_ceiling_reached=memory_ceiling_reached)
        usage = query(api, job, EXTENDED_LIMITS, ExtendedLimits())
        print(f"Peak sampled working-set sum: {resident_peak / MIB:.1f} MiB; "
              f"Windows job memory peak counter: {usage.peak_job_memory / MIB:.1f} MiB", flush=True)
        return result
    finally:
        api.CloseHandle(job)
        if child is not None and child.poll() is None:
            if not child.stdin.closed:
                child.stdin.close()
            try:
                child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                child.terminate()
                child.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cwd", type=Path, default=Path.cwd())
    parser.add_argument("--memory-mib", type=int, help="Optional lower cap for the shared workload")
    parser.add_argument("--wait-seconds", type=int, default=0, help="Wait for the shared resource slot")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if sys.platform != "win32" or not command:
        parser.error("A Windows executable and its arguments are required")
    if args.wait_seconds < 0:
        parser.error("--wait-seconds cannot be negative")
    api = windows_api()
    status = MemoryStatus()
    status.length = ctypes.sizeof(status)
    checked(api.GlobalMemoryStatusEx(ctypes.byref(status)), "Read installed memory")
    limit_mib = min(MAX_JOB_MEMORY_MIB, status.total_physical // (2 * MIB))
    memory_mib = limit_mib if args.memory_mib is None else args.memory_mib
    if not 0 < memory_mib <= limit_mib:
        parser.error(f"The job memory cap must be between 1 and {limit_mib} MiB")
    folder = args.cwd.resolve(strict=True)
    LOCK.parent.mkdir(parents=True, exist_ok=True)
    # Kernel file locks are shared even when the launchers run in separate Windows sandboxes.
    with LOCK.open("a+b") as slot:
        acquire_slot(slot, args.wait_seconds)
        result = run_limited(api, command, folder, memory_mib * MIB)
    raise SystemExit(result)


if __name__ == "__main__":
    main()
