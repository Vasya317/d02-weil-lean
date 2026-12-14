# Proof replay matrix for D02

**42 of 42 checks passed** across seven theorem exports and six checkers. This evidence is bound to the Lean companion [v0.1.1 release](https://github.com/Vasya317/d02-weil-lean/releases/tag/v0.1.1) at commit `a99c7aa3bb31f70b5cd6f37d0a93bd624db05f2f` for the paper [Exact Bilinear Rank of the Weil Form, v0.2.0](https://doi.org/10.5281/zenodo.22075464). The [machine-readable receipt](independent-replay.json) gives the source export digests, checker results, and available evidence for each cell.

| Theorem in `D02Companion` | `leanchecker` | `leanchecker-paranoid` | `lean4lean` | Nanoda | con-leche | con-ron |
| --- | --- | --- | --- | --- | --- | --- |
| `exact_form_summable` | CI | CI | CI | CI | CI | CI |
| `explicit_formula` | Local | Local | Local | CI | CI | CI |
| `archimedean_identity` | CI | CI | CI | CI | CI | CI |
| `arbitrary_minor` | Local | Local | Local | CI | CI | CI |
| `infinite_rank` | Local | Local | Local | CI | CI | CI |
| `correction_classification` | CI | CI | CI | CI | CI | CI |
| `finite_codimension_obstruction` | Local | Local | Local | CI | CI | CI |

**CI** denotes 30 successful GitHub Actions checks. **Local** denotes the final 12 successful checks, run on Windows on December 14, 2026 with the pinned Lean 4.37.0-rc1 distribution. The local replay used a shared 50% CPU and 11 GiB Windows Job Object limit. The peak sampled working-set sum in the final batch was 4,907.5 MiB.

Each column represents a checker executable. The default and paranoid executables share the Lean kernel. The paranoid build uses a hardened memory allocator.

## What the local checks establish

The 12 local verdicts use composed replay. The earlier monolithic replay exhausted its memory budget while checking `TauCeti.Contour.Cycle.isLocallyConstant_windingNumber`. Each local checker accepted an unchanged prefix, the exact original term of that theorem under verified prefix premises, and the complete export with the separately certified theorem represented by its type.

The prefix check establishes the original declarations used as premises and takes place with the cut theorem absent. The isolated theorem check can hide selected definition bodies, so restoring those bodies preserves the conversions it used. The complete-export check preserves every other declaration byte-for-byte. The three parts together discharge all temporary premises. The resulting axiom set is `propext`, `Classical.choice`, and `Quot.sound`.

## Repeat the 12 local checks

Use Windows, Python 3.12 or later, and a checkout containing this guide. Download the [fixed Comparator exports](https://github.com/Vasya317/d02-weil-lean/releases/download/v0.1.1/d02-comparator-exports.zip) and the [pinned Windows Lean archive](https://github.com/leanprover/lean4/releases/download/v4.37.0-rc1/lean-4.37.0-rc1-windows.tar.zst). The expected SHA-256 values are in the [export bundle pin](proof-exports.json) and the [Windows archive pin](toolchain-windows.json). Verify both downloads before unpacking Lean. The driver also verifies the three individual checker executables against the receipt.

Run from the checkout root in PowerShell. Set `$lean` to the extracted Windows distribution and `$bundle` to the downloaded Comparator ZIP. Use fresh output directories for each repeat. The recorded 11 GiB job limit requires at least 22 GiB of physical RAM visible to Windows.

```powershell
$lean = 'C:\lean\lean-4.37.0-rc1-windows'
$bundle = 'C:\downloads\d02-comparator-exports.zip'
$env:PATH = "$lean\bin;$env:PATH"
$env:LEAN_NUM_THREADS = '6'

python -B tools/run_lean_windows_limited.py --memory-mib 11264 -- lake --fail-fast build +Challenge +Solution
if ($LASTEXITCODE -ne 0) { throw 'Challenge or solution build failed.' }

python -B tools/run_lean_windows_limited.py --memory-mib 11264 -- lake env python -B tools/prepare_replay_batches.py `
  $bundle .build/independent-exports `
  --target D02Companion.explicit_formula `
  --target D02Companion.arbitrary_minor `
  --target D02Companion.infinite_rank `
  --target D02Companion.finite_codimension_obstruction
if ($LASTEXITCODE -ne 0) { throw 'Proof export preparation failed.' }

python -B tools/run_lean_windows_limited.py --memory-mib 11264 -- python -B tools/replay_bounded.py `
  $lean .build/independent-exports .build/independent-replay
if ($LASTEXITCODE -ne 0) { throw 'Bounded proof replay failed.' }
```

The export step checks the regenerated declarations against the fixed export. The replay driver verifies every split digest before it runs a checker. It requires the expected success output and exit code for each part and records the log digests under the output directory. Add `--prepare-only` to the last command to check input digests alone. See the [verification guide](../REPRODUCE.md) for the original Linux Comparator procedure.
