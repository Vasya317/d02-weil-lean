# The exact Weil form in D02

This guide follows the equations `weil-form`, `fourier-convention`, `explicit`, and `arch-exact` in *Exact Bilinear Rank of the Weil Form*, v0.2.0. The [coverage map](../SCOPE.md) records the hashes of the published archive and TeX. [Published version](https://doi.org/10.5281/zenodo.22075464).

## The form and its test space

| In the paper | In Lean |
| --- | --- |
| $V=C_c^\infty(\mathbb R,\mathbb C)$ | [`WeilTest`](../D02Weil/WeilZeros.lean#L13), a complex submodule of functions on the real line with smoothness and compact support |
| $\Phi_f(s)=\int_{\mathbb R} f(x)\exp((s-1/2)x)\,dx$ | [`weilLaplaceComplex`](../D02Weil/WeilZeros.lean#L19), with the same shift $1/2$ and real integration variable |
| $\sum_{\rho} \Phi_f(\rho)\Phi_h(1-\rho)$, over the multiset of nontrivial zeta zeros | [`weilSummand` and `exactWeilValue`](../D02Weil/WeilZeros.lean#L118) sum over complex points with the multiplicity factor `TauCeti.LFunctions.zetaZeroMult ρ` |
| The exact complex-bilinear form | [`exactWeilForm`](../D02Weil/WeilZeros.lean#L190), of type `LinearMap.BilinForm ℂ WeilTest` |

The second factor uses $1-\rho$ and the ordinary complex product. [`weilSummand_summable`](../D02Weil/WeilZeros.lean#L123) justifies absolute convergence. The symmetry proof reindexes by the involution $\rho\mapsto1-\rho$, which preserves multiplicity. [Lean proof](../D02Weil/WeilZeros.lean#L143).

## The sign and scale of the analytic terms

For a real test $F$, the Fourier transform on the critical line is $\widehat F(t)=\Phi_F(1/2+it)$. Thus the kernel in the forward direction is $e^{itx}$. The inverse uses $e^{-itx}$ and the factor $1/(2\pi)$. [`weilFourier`](../D02Weil/WeilNormalization.lean#L33) and [`weilFourier_inversion`](../D02Weil/Archimedean.lean#L43) implement these conventions.

[`weil_explicit_formula`](../D02Weil/WeilContour.lean#L230) takes a real, even, smooth, compactly supported $F$. Its conclusion has the following terms, with every term on the right in the displayed order.

| Term | Paper and Lean normalization |
| --- | --- |
| Left side | $\sum_{\rho}\Phi_F(\rho)$, counting each zero with its multiplicity |
| Poles | $+\Phi_F(0)+\Phi_F(1)$ |
| Prime powers | $-\sum_{m\ge 2}\Lambda(m)m^{-1/2}(F(\log m)+F(-\log m))$, with the individual weights in [`primeTerm`](../D02Weil/PrimeAtom.lean#L240) |
| Constant | $-F(0)\log\pi$ |
| Gamma factor | $+(2\pi)^{-1}\int_{\mathbb R}\widehat F(t)\,\psi(1/4+it/2)\,dt$, with $\psi=\Gamma'/\Gamma$, encoded by [`archFrequency`](../D02Weil/WeilNormalization.lean#L50) |

When $F(0)=0$, [`archFrequency_eq_halfline_even`](../D02Weil/Archimedean.lean#L238) gives the negative half-line integral with numerator $e^{x/2}(F(x)+F(-x))$ and denominator $e^x-e^{-x}$. [`archFrequency_eq_archSpace`](../D02Weil/Archimedean.lean#L253) gives the equivalent full-line integral with kernel $-e^{|x|/2}/(2\sinh|x|)$. The paper's stronger support condition supplies $F(0)=0$. For the tests used in the minor proof, [`minor_entry_decomposition`](../D02Weil/EffectiveMinors.lean#L51) establishes the support gap and the hypotheses of the explicit formula before substituting the test.

## From the form to rank

Reading [`exactWeil_has_crossGram_minor`](../D02Weil/EffectiveMinors.lean#L118) back into mathematical language gives the following statement. For every natural number $n$ there are two families of $n$ vectors in $V$ whose cross-Gram matrix for this exact form has nonzero determinant. The two families supply the rows and columns. [`crossGram_rank_lower_bound`](../D02Weil/CrossGram.lean#L29) gives rank at least $n$. The resulting statement of infinite rank is [`exactWeil_infinite_rank`](../D02Weil/EffectiveMinors.lean#L157), with formal conclusion `Cardinal.aleph0 ≤ bilinRank exactWeilForm`.

The [Lean example](../examples/AnyRank.lean) specializes the minor statement to order 101 and proves the rank bound for an arbitrary natural number. Its proof uses the exported minor theorem and rank inequality.
