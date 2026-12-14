# Reproduce the D02 checks

Run the commands from the companion checkout. The package's own `lean-toolchain` and `lake-manifest.json` fix the versions. A first Lake build uses the pinned dependency commits. An offline run starts from materialized copies of those exact commits under `.lake/packages` and the matching Lean distribution.

## Check the downloaded release files

Save `asset-pins.json` and the release files in one directory. From a Git checkout at the release tag, run the following command.

```sh
python -B tools/verify_release_assets.py path/to/downloads
```

The verifier checks the paper DOI and Git commit in the manifest, compares the proof and toolchain pins with the tagged checkout, and hashes each downloaded file. To check a subset, repeat `--asset FILE` for the files you downloaded. With the source ZIP checkout, pass the exact release commit as `--commit SHA`.

## Build and apply a theorem

```sh
lake --fail-fast build D02Weil
lake env lean --trust=0 -DwarningAsError=true examples/AnyRank.lean
```

The example imports `D02Weil`, obtains a nonsingular minor and uses it to give an explicit lower bound on the rank.

For a separate Lake project, check out the desired companion revision from a Git source and use its full commit hash:

```sh
python -B tools/check_git_consumer.py new-consumer --source SOURCE_URL --revision COMMIT_SHA
```

Set `SOURCE_URL` to the companion's Git URL and `COMMIT_SHA` to the 40-character release commit. The runner checks the actual Git HEAD of the companion and each dependency against the locks before and after the build. It records the commit, toolchain, example digest and downstream lock digest in `consumer-receipt.json`. For an offline rehearsal, use a `file://` Git source and pre-materialized checkout copies via `--seed-packages`.

The [CI reader job](../.github/workflows/lean.yml) runs when dispatched on a release tag. It verifies all release attachments against the manifest and builds the example in a fresh Lake project using the tag's full commit. It saves the attachment checks, the downstream lock and the consumer receipt as job artifacts.

## Audit the library

```sh
python -B verify.py --jobs 6
```

The verifier checks the Lean version and the Git revision of each materialized dependency. It builds the mathematical modules with `--trust=0`, checks the axiom dependencies of the local declarations and runs `LeanChecker.replayFromImports` for each library module. Only `propext`, `Classical.choice` and `Quot.sound` are accepted. Use `--lean-bin` for a pinned Lean distribution outside `PATH`, or `--git` for a specific Git executable.

## Export and compare the selected statements

For the bounded Windows replay of the final 12 reported checks, see the [proof replay matrix](verification/INDEPENDENT_REPLAY.md#repeat-the-12-local-checks).

```sh
lake --fail-fast build +Challenge +Solution
lake env python -B tools/export_proofs.py .build/audit-exports
```

Use a fresh output directory for each export. `exports.json` records SHA-256 digests of the lock, Comparator configuration, audited definition list and generated files. The challenge contains statement placeholders. The solution proofs use the public Lean library and carry the same target names. The seven targets cover summability, the two normalized analytic identities, minors of every order, infinite rank, uniqueness for correction domains and the target-rank obstruction. The material definitions shared by both sides are listed in [audited-definitions.json](../tools/audited-definitions.json) for exact comparison.

Full Comparator replay uses Linux with a working `bubblewrap` sandbox. For a local comparison of the exported statement types, exact definition records and allowed axioms, run the supplied Lean comparison program. On Windows, load `bin/libLake_shared.dll` from the directory returned by `lean --print-prefix`. On Linux, load `lib/lean/libLake_shared.so` from the same prefix.

To check a downloaded proof bundle against the [pinned source and export hashes](verification/proof-exports.json), run `python -B tools/replay_bundle.py path/to/d02-comparator-exports.zip`. On Linux with `bubblewrap`, the following command checks every theorem against the fixed export and runs the sandboxed Comparator on each theorem and its dependency closure. It records all targets, hashes and outcomes in `.build/paranoid`.

```sh
lake env python -B tools/prepare_replay_batches.py \
  path/to/d02-comparator-exports.zip .build/paranoid --replay sandbox
```

The exact explicit-formula export can also be replayed with Nanoda from the pinned Lean distribution. This command checks the regenerated declarations against the fixed export and requires every axiom in the solution to be on the configured allowlist.

```sh
lake env python -B tools/prepare_replay_batches.py \
  path/to/d02-comparator-exports.zip .build/explicit-nanoda \
  --target D02Companion.explicit_formula --replay nanoda
```

```sh
lean --load-dynlib="$(lean --print-prefix)/lib/lean/libLake_shared.so" \
  --run tools/CompareProofExports.lean comparator.json tools/audited-definitions.json \
  .build/audit-exports/challenge.ndjson .build/audit-exports/solution.ndjson
```

Use the [normalization guide](EXACT_WEIL_NORMALIZATION.md) and [paper-to-Lean map](../SCOPE.md) to relate the compared types to the published mathematics. The local comparison command checks the exports. `verify.py` replays the library, and the sandboxed Comparator replays the submitted proof export.

## Test that changed content is detected

```sh
lake env python -B tools/check_negative_control.py \
  .build/audit-exports/solution.ndjson .build/negative-gamma-coefficient
```

The test recompiles a synthetic statement with twice the correct Gamma term, exports it and checks for a statement mismatch at `D02Companion.explicit_formula`. The saved digest describes the new export. The expected rejection therefore comes from comparing mathematical statements.

## Export the proof dependency graph

```sh
lake env lean --run tools/ExportProofGraph.lean \
  D02Weil tools/proof-graph-roots.json .build/d02-proof-dependencies.json
```

The exporter traverses constants appearing in declaration types and bodies. It sorts both dependency lists and node names for byte-level comparison of repeated exports. Each node records its source module and whether the declaration is an axiom. See the [audit target map](AUDIT_TARGETS.md) for the corresponding mathematical claims.

## Restore pinned dependency sources

The dependency bundle contains Git packs for the exact revisions in the Lake lock and a manifest of their digests. It is produced from verified local dependency checkouts:

```sh
python -B tools/offline_dependencies.py pack . path-to-new-bundle
```

To restore it, start from a fresh source checkout with its original lock. Use the pinned Lean distribution and run the following commands. The [Windows archive pin](verification/toolchain-windows.json) lists the upstream download, byte count and SHA-256 for an offline installation.

```sh
python -B /path/to/companion/tools/offline_dependencies.py restore . /path/to/dependency-bundle
lake --no-cache --fail-fast build D02Weil
lake env lean --trust=0 -DwarningAsError=true examples/AnyRank.lean
```

Restoration verifies the lock, archive and member digests, materializes each exact Git commit with transports disabled, and checks its object store. The restored dependencies contain source checkouts and Git objects. Lake's subsequent build compiles the modules with the selected Lean toolchain.
