# D02 Lean 4 coverage map

This map uses the published D02 v0.2.0, Zenodo DOI `10.5281/zenodo.22075464`.
The TeX source is `exact_weil_rank.tex` in `output/releases/exact_weil_rank_v0.2.0_public.zip`.

- The TeX SHA-256 is `4907F330F3FC2374E719AE2518959E858B4A01AA4498B246FEAD7AA0B03C7260`.
- The ZIP SHA-256 is `EE8AF9714544FFB6E2F289D68D50AC969D695C6CDB5456579090445218997DC9`.

**All 40 blocks (100%) verified.** All 23 D02 modules were built with pinned Lean 4.37.0-rc1 and replayed by the Lean kernel.

At the initial handoff, blocks 12, 13, 15, and 20 were complete (4 of 40, or 10%). The numbers identify mathematical blocks in the manuscript. The declarations in the table are in namespace `D02Weil`.

| Block | Manuscript reference | Lean modules and declarations |
| --- | --- | --- |
| 01 | §3.1. Rank of the form and quotient by its left kernel | `D02Weil/BilinearRank.lean` - `bilinRank_eq_rank_quotient_leftKernel` |
| 02 | §3.2. Laplace transform and uniform decay in a strip | `D02Weil/WeilZeros.lean` - `weilLaplaceComplex`, `mellinLift_transform`, `weilLaplace_uniform_strip_decay` |
| 03 | §3.2. Nontrivial zeros with multiplicities, zero counting, and absolute convergence | `D02Weil/ZeroCounting.lean` - `zetaZeroCount`, `zetaZeroCount_growth`. `D02Weil/WeilZeros.lean` - `weilSummand_summable`, `zetaZeroMult_weilLaplace_summable` |
| 04 | §3.2. Complex bilinearity and symmetry by reindexing the zeros | `D02Weil/WeilZeros.lean` - `exactWeilForm`, `exactWeilValue_add_left`, `exactWeilValue_smul_left`, `exactWeilForm_symmetric` |
| 05 | §3.3, `eq:explicit`. Weil's explicit formula for a real-valued even smooth test function of compact support | `D02Weil/WeilContour.lean` - `weil_explicit_formula`. `D02Weil/WeilPrimeLine.lean` - `weil_prime_line`. `D02Weil/WeilGammaLine.lean` - `weil_gamma_line` |
| 06 | §3.3, `eq:fourier-convention` and `eq:arch-exact`. Fourier transform and both forms of the archimedean identity | `D02Weil/Archimedean.lean` - `weilFourier_inversion`, `archFrequency_eq_halfline_even`, `archFrequency_eq_archSpace`. `D02Weil/WeilNormalization.lean` - `mellinTest_transform`, `digamma_sub_at_quarter` |
| 07 | §3.3, `eq:arch-bound`. Archimedean estimate on an annulus | `D02Weil/Archimedean.lean` - `archFrequency_le_annulus`. `D02Weil/WeilEstimates.lean` - `annulus_kernel_max`, `archSpace_le_annulus` |
| 08 | §3.5. Infinite rank under restriction to a subspace of finite codimension | `D02Weil/BilinearRank.lean` - `finiteCodim_restriction_rank_bound`, `finiteCodim_restriction_finrank`, `finiteCodim_restriction_infinite_rank` |
| 09 | §3.5. Rank bound for the pullback along an arbitrary linear map | `D02Weil/BilinearRank.lean` - `pullback_rank_le` |
| 10 | §4, step 1. Scaling, convolution profile, value at zero, and support | `D02Weil/ConvolutionBumps.lean` - `scaledBump_l1`, `bumpProfile_scaling`, `bumpProfile_zero`, `bumpProfile_support` |
| 11 | §4, step 2. Convolution of test functions, product of transforms, and application of the explicit formula | `D02Weil/ConvolutionTransform.lean` - `realConvolution_compact`, `realConvolution_smooth`, `realConvolution_even`, `weilLaplace_realConvolution`, `exactWeil_realConvolution_zero_sum`. `D02Weil/EffectiveMinors.lean` - `minor_entry_decomposition` |
| 12 | §4, step 3. Four centers and separation of the indices | `D02Weil/PrimeAtom.lean` - `four_centers_bounds`, `offset_spacing`. `D02Weil/ConvolutionTransform.lean` - `doubleBump_convolution_eq_pairBump` |
| 13 | §4, step 4. Gap at zero, atoms at ±log 2, and the exact diagonal contribution | `D02Weil/PrimeAtom.lean` - `pairBump_zero_on_gap`, `pairBump_at_logTwo`, `pairBump_prime_sum` |
| 14 | §4, step 4. Decomposition of a minor entry into the prime contribution and a remainder | `D02Weil/EffectiveMinors.lean` - `minor_entry_decomposition` |
| 15 | §4, step 5. A single annulus containing all supports | `D02Weil/PrimeAtom.lean` - `pairBump_fixed_annulus`. `D02Weil/MinorRemainder.lean` - `minorAnnulus_pos`, `minorAnnulus_ordered` |
| 16 | §4, step 5. Norm estimates for the four shifts and bounds at the two endpoint transform values | `D02Weil/ConvolutionBumps.lean` - `pairBump_profile_l1`. `D02Weil/WeilEstimates.lean` - `weilLaplace_endpoints_bound` |
| 17 | §4, step 5. The remainder is at most `A * ε²`, with a size-independent constant | `D02Weil/MinorRemainder.lean` - `remainderCoefficient`, `minor_remainder_bound` |
| 18 | §4, step 6. Strict row diagonal dominance with `n - 1` off-diagonal entries | `D02Weil/RowDominance.lean` - `rowDominance_of_remainder` |
| 19 | §4, step 6. Nonsingularity of the complex matrix | `D02Weil/RowDominance.lean` - `det_ne_zero_of_remainder`. `D02Weil/EffectiveMinors.lean` - `effective_minor_det_ne_zero` |
| 20 | §4, step 7. Taking the minimum with fixed thresholds and the two-sided bound `ε₀(n) = Θ(1/n)` | `D02Weil/PrimeAtom.lean` - `epsilonThreshold_exact`, `epsilonThreshold_two_sided` |
| 21 | §4. The case `n = 1`, offsets, and sufficient thresholds for `n = 2, 3` | `D02Weil/WorkedInstances.lean` - `offsets_two`, `offsets_three`, `worked_instance_row_dominance`, `singleton_entry_ne_zero` |
| 22 | §4, `cor:infinite-rank`. Linear independence of the rows, a rank lower bound, and infinite rank | `D02Weil/CrossGram.lean` - `crossGram_left_independent`, `crossGram_rank_lower_bound`, `infiniteRank_of_crossGram_minors`. `D02Weil/EffectiveMinors.lean` - `exactWeil_has_crossGram_minor`, `exactWeil_infinite_rank`. [Example for an arbitrary finite rank bound](examples/AnyRank.lean) |
| 23 | §5. Descent of the symmetric correction to the radical quotient and nondegeneracy | `D02Weil/CorrectionDomain.lean` - `descendCorrection_mk`, `descendCorrection_symmetric`, `descendCorrection_nondegenerate` |
| 24 | §5. Dimension of the orthogonal complement | `D02Weil/CorrectionDomain.lean` - `orthogonal_finrank` |
| 25 | §5. Upper bound on the dimension of an isotropic subspace | `D02Weil/CorrectionDomain.lean` - `isotropic_finrank_le_half` |
| 26 | §5. Normalized orthogonal basis over ℂ | `D02Weil/IsotropicBasis.lean` - `exists_normalized_orthogonal_basis` |
| 27 | §5. Pairwise isotropic vectors, independence, and attainment of the bound | `D02Weil/IsotropicBasis.lean` - `isotropicPairs_pair_zero`, `isotropicPairs_independent`, `exists_isotropic_finrank_half` |
| 28 | §5. Kernel and dimension of `Tᗮ/T`, and strict extension of an isotropic subspace | `D02Weil/IsotropicExtension.lean` - `isotropic_orthogonal_restrict_kernel`, `isotropic_orthogonal_quotient_finrank`, `isotropic_exists_strict_extension` |
| 29 | §5. Uniqueness of the maximal isotropic subspace and maximal self-domain | `D02Weil/MaximalIsotropic.lean` - `maximal_isotropic_unique_iff`. `D02Weil/WeilConsequences.lean` - `maximal_selfDomain_unique_iff` |
| 30 | §5, `thm:self-domains` (a). Equivalence between being a self-domain and having isotropic image | `D02Weil/CorrectionDomain.lean` - `selfDomain_iff_quotient_isotropic` |
| 31 | §5, `thm:self-domains` (b). Saturation by the radical and maximal preimages | `D02Weil/CorrectionDomain.lean` - `maximal_selfDomain_iff_preimage` |
| 32 | §5, `thm:self-domains` (c). Codimension of a maximal self-domain | `D02Weil/IsotropicExtension.lean` - `maximal_isotropic_finrank`, `maximal_selfDomain_codim` |
| 33 | §5. Radical of a rank-one correction and the unique maximal self-domain | `D02Weil/CorrectionDomain.lean` - `rankOne_leftKernel`, `rankOne_maximal_selfDomain_iff` |
| 34 | §5, `thm:self-domains` (e). Infinite rank on maximal self-domains, including for the exact Weil form | `D02Weil/WeilConsequences.lean` - `maximal_selfDomain_finiteCodim`, `maximal_selfDomain_infinite_rank`, `exactWeil_maximal_selfDomain_infinite_rank` |
| 35 | §5. Rank-two witness, radical, two distinct maximal hyperplanes, and their intersection | `D02Weil/RankTwoWitness.lean` - `pair_surjective_of_independent`, `rankTwo_leftKernel`, `rankTwo_correction_rank`, `witnessPlane_maximal`, `witnessPlane_codim`, `witnessPlanes_intersection`, `witnessPlanes_distinct` |
| 36 | §6. Equality of the left kernels of the original and twisted forms | `D02Weil/BilinearRank.lean` - `twist_leftKernel` |
| 37 | §6, `thm:target-rank`. Inequality for target ranks under identification with a pullback | `D02Weil/BilinearRank.lean` - `realization_rank_le` |
| 38 | §6, `cor:target-nogo`. Obstruction to finite target rank on a subspace of finite codimension | `D02Weil/WeilConsequences.lean` - `exactWeil_finiteCodim_no_go`. `D02Weil/BilinearRank.lean` - `finiteCodim_realization_infinite_target` |
| 39 | §7, items 1-6. The case `n = 1`, positivity of the coefficient, the test class, the gap at zero, and boundary ranks of the correction | `D02Weil/WorkedInstances.lean` - `singleton_entry_ne_zero`. `D02Weil/EffectiveMinors.lean` - `bump_square_integral_pos`, `minor_entry_decomposition`. `D02Weil/PrimeAtom.lean` - `pairBump_fixed_annulus`. `D02Weil/WeilConsequences.lean` - `maximal_selfDomain_eq_radical_of_rank_le_one`. `D02Weil/RankTwoWitness.lean` - `witnessPlanes_distinct`. `D02Weil/IsotropicBasis.lean` - `exists_normalized_orthogonal_basis`, `isotropicPairs_pair_zero` |
| 40 | §7, item 7. Arbitrary dimension and degeneracy of the target, with no injectivity assumption on the linear realization | `D02Weil/BilinearRank.lean` - `realization_rank_le`. `D02Weil/WeilConsequences.lean` - `target_rank_zero_requires_zero_restriction`, `zero_subspace_realizes_any` |

## Analytic normalization

`weil_explicit_formula` uses `weilLaplace F s = ∫ F(x) exp((s - 1/2)x) dx`. The multiplicities are those of `TauCeti.LFunctions.zetaZeroMult`. The contour uses the vertical lines `Re s = -1` and `Re s = 2` and horizontal lines at heights where ζ has no zeros on the contour. The completed zeta function has order -1 at each of its poles, 0 and 1. The functional equation and evenness give a factor of 2 on the right vertical line. `weil_prime_line` uses the exact Dirichlet series for `-ζ′/ζ` and Fourier inversion. `weil_gamma_line` shifts the gamma contribution to `Re s = 1/2` and isolates `-F(0) log π`. The hypothesis `F 0 = 0` suffices for `archFrequency_eq_archSpace`. In the application, the support gap in the manuscript supplies this hypothesis.

## Reproducing the build and kernel replay

Run the following from the D02 package directory with Python 3, Git, and the pinned Lean toolchain on `PATH`.

```text
lake build D02Weil
python -B verify.py --jobs 6
```

The package uses its own `lean-toolchain`, `lake-manifest.json`, and `.lake/packages`. The script checks the Lean version and each local dependency's `HEAD` against the manifest. For a separate installation, pass its `bin` directory with `--lean-bin` and the Git executable with `--git`. Replay artifacts are written to `.build/d02`. [Verification guide](docs/REPRODUCE.md).

Each D02 module is built with `--trust=0 -DwarningAsError=true`. The script then checks the axiom dependencies of all its declarations and runs `LeanChecker.replayFromImports`. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.
