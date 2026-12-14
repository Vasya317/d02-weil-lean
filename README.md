# Exact Bilinear Rank of the Weil Form

**Choose a finite rank bound $r$.** The exact Weil form has a nonsingular cross-Gram minor of order $r+1$, so its bilinear rank exceeds that bound. The [Lean example](examples/AnyRank.lean) specializes the construction to order 101 and derives the rank bound for arbitrary $r$.

Lean companion to Vasily Stodolsky's *Exact Bilinear Rank of the Weil Form*, [Zenodo v0.2.0](https://doi.org/10.5281/zenodo.22075464). This package pins Lean 4.37.0-rc1, Mathlib and TauCeti in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

| To do this | Start here |
| --- | --- |
| Read the mathematical claims | [What the package proves](#what-the-package-proves) and [the exact Weil normalization](docs/EXACT_WEIL_NORMALIZATION.md) |
| Inspect how the claims were checked | [Paper-to-Lean map](SCOPE.md), [verification guide](docs/REPRODUCE.md), and [42 successful proof replay checks](docs/verification/INDEPENDENT_REPLAY.md) |
| Apply a theorem | [`import D02Weil`](D02Weil.lean) and [the example](examples/AnyRank.lean) |

## What the package proves

- The [explicit formula](D02Weil/WeilContour.lean#L230) uses zeros counted with multiplicity, the prime contribution and the Gamma factor in the paper's normalization. The [archimedean identity](D02Weil/Archimedean.lean#L253) evaluates the Gamma contribution for the tests used in the minor argument.
- The [minor theorem](D02Weil/EffectiveMinors.lean#L118) supplies a nonsingular matrix in every finite order. Its rows and columns come from two families of test functions. [The rank theorem](D02Weil/EffectiveMinors.lean#L157) follows by linear independence of the corresponding left functionals.
- For a symmetric finite-rank correction, [the maximal-domain results](D02Weil/WeilConsequences.lean#L51) classify uniqueness and preserve infinite rank on every maximal self-domain. The [target obstruction](D02Weil/WeilConsequences.lean#L90) forces the target form to have infinite rank in any realization on a subspace of finite codimension.

The graph follows the [minor proof](D02Weil/EffectiveMinors.lean#L87) and its applications.

```mermaid
flowchart LR
  E["Exact explicit formula"] --> D["Prime term on the diagonal"]
  A["Archimedean kernel"] --> R["Bounds for the remainder"]
  D --> M["Nonsingular minors of all sizes"]
  R --> M
  M --> I["Infinite bilinear rank"]
  I --> C["Rank on maximal self-domains"]
  I --> O["Finite-codimension obstruction"]
```

## Run the example

From a checkout with the toolchain selected by Elan:

```sh
lake build D02Weil
lake env lean -DwarningAsError=true examples/AnyRank.lean
```

The public import exposes the mathematical library. `Challenge.lean` holds statement-only comparison targets. `Solution.lean` connects those targets to the proved declarations. The [verification guide](docs/REPRODUCE.md) explains the distinction between matching the paper, comparing Lean statements, checking the axiom allowlist and replaying proofs.
