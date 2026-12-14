import D02Weil.CrossGram
import D02Weil.MinorRemainder
import D02Weil.WeilContour
import D02Weil.WorkedInstances
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option warningAsError true

open MeasureTheory Set TauCeti.LFunctions
open scoped ContDiff

namespace D02Weil

noncomputable def minorCoefficient (η : ℝ → ℝ) : ℝ :=
  Real.sqrt 2 * lambda * ∫ x, η x ^ 2

theorem bump_square_integral_pos {η : ℝ → ℝ} (hc : HasCompactSupport η)
    (hη : Continuous η) (hn : η ≠ 0) : 0 < ∫ x, η x ^ 2 := by
  have hpow : HasCompactSupport (fun x => η x ^ 2) := by
    rw [show (fun x => η x ^ 2) = (fun x => η x * η x) by funext x; ring]
    exact hc.mul_right
  have hi : Integrable (fun x => η x ^ 2) := (hη.pow 2).integrable_of_hasCompactSupport hpow
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (η x)) hi]
  have hx : ∃ x, η x ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨x, hx⟩ := hx
  exact (hη.pow 2).isOpen_support.measure_pos volume ⟨x, pow_ne_zero 2 hx⟩

theorem remainderCoefficient_pos {η : ℝ → ℝ} (hc : HasCompactSupport η)
    (hη : Continuous η) (hn : η ≠ 0) : 0 < remainderCoefficient η := by
  have hx : ∃ x, η x ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨x, hx⟩ := hx
  have hL : 0 < testL1 η := by
    unfold testL1
    rw [integral_pos_iff_support_of_nonneg (fun x => norm_nonneg (η x))
      (hη.integrable_of_hasCompactSupport hc).norm]
    exact hη.norm.isOpen_support.measure_pos volume ⟨x, norm_ne_zero_iff.mpr hx⟩
  obtain ⟨_, _, hK, _, _⟩ := minorKernelSup_attained
  unfold remainderCoefficient
  positivity

noncomputable def minorBumpTest (η : ℝ → ℝ) (hc : HasCompactSupport η) (hs : ContDiff ℝ ∞ η)
    {e : ℝ} (he : 0 < e) (a : ℝ) : WeilTest :=
  realWeilTest (doubleBump (scaledBump η e) a)
    (doubleBump_compact (scaledBump_compact hc he) a)
    (doubleBump_smooth (scaledBump_smooth hs e) a)

theorem minor_entry_decomposition {η : ℝ → ℝ}
    (hc : HasCompactSupport η) (hs : ContDiff ℝ ∞ η) (hEven : η.Even)
    (hSupport : tsupport η ⊆ Ioo (-1 : ℝ) 1) {e : ℝ} (he : 0 < e)
    {n i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hsmall : e < epsilonThreshold n (minorCoefficient η) (remainderCoefficient η)) :
    exactWeilForm (minorBumpTest η hc hs he (minorCenterLeft n i))
        (minorBumpTest η hc hs he (minorCenterRight n j)) =
      (if i = j then -((minorCoefficient η * e : ℝ) : ℂ) else 0) +
        explicitRemainder (pairBump (bumpProfile η e) n i j) := by
  have hwidth := epsilonThreshold_support_conditions (hi.trans hin) hsmall
  have hP (x : ℝ) : 2 * e ≤ |x| → bumpProfile η e x = 0 :=
    bumpProfile_zero_outside hSupport hc he
  have hp := pairBump_prime_sum hi hin hj hjn hP (bumpProfile_even hEven e)
    (bumpProfile_zero η hEven he) hwidth.1 hwidth.2.1 hwidth.2.2.1
  let F := pairBump (bumpProfile η e) n i j
  have hF0 : F 0 = 0 := by
    apply pairBump_zero_on_gap hi hin hj hjn hP
    simpa only [abs_zero, zero_add] using hwidth.1
  have hsum : exactWeilForm (minorBumpTest η hc hs he (minorCenterLeft n i))
        (minorBumpTest η hc hs he (minorCenterRight n j)) =
      ∑' ρ : ℂ, (zetaZeroMult ρ : ℂ) * weilLaplace F ρ := by
    rw [minorBumpTest, minorBumpTest, exactWeil_realConvolution_zero_sum,
      doubleBump_convolution_eq_pairBump hc hs he]
    exact doubleBump_even (fun x => by simpa [scaledBump, neg_div] using hEven (x / e)) _
  rw [hsum, weil_explicit_formula (F := F) (pairBump_compact (bumpProfile_compact hc he) n i j)
    (pairBump_smooth (bumpProfile_smooth hc hs he) n i j) (pairBump_even (bumpProfile_even hEven e) n i j)]
  change _ - ((∑' m, primeTerm F m : ℝ) : ℂ) - ((F 0 * Real.log Real.pi : ℝ) : ℂ) + _ =
    (if i = j then -((minorCoefficient η * e : ℝ) : ℂ) else 0) + explicitRemainder F
  change (∑' m, primeTerm F m) = _ at hp
  rw [hF0, zero_mul, Complex.ofReal_zero, sub_zero, hp, explicitRemainder]
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    unfold minorCoefficient
    ring
  · simp [hij]

theorem effective_minor_det_ne_zero {η : ℝ → ℝ}
    (hc : HasCompactSupport η) (hs : ContDiff ℝ ∞ η) (hEven : η.Even) (hne : η ≠ 0)
    (hSupport : tsupport η ⊆ Ioo (-1 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {e : ℝ} (he : 0 < e)
    (hsmall : e < epsilonThreshold n (minorCoefficient η) (remainderCoefficient η)) :
    (crossGram exactWeilForm
      (fun i : Fin n => minorBumpTest η hc hs he (minorCenterLeft n (i.val + 1)))
      (fun j : Fin n => minorBumpTest η hc hs he (minorCenterRight n (j.val + 1)))).det ≠ 0 := by
  have hcoef : 0 < minorCoefficient η := by
    unfold minorCoefficient
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) lambda_pos)
      (bump_square_integral_pos hc hs.continuous hne)
  have hA := remainderCoefficient_pos hc hs.continuous hne
  apply det_ne_zero_of_remainder hcoef he (epsilonThreshold_row_budget hn hA he hsmall)
    (E := fun i j => explicitRemainder (pairBump (bumpProfile η e) n (i.val + 1) (j.val + 1)))
  · intro i j
    have h := minor_entry_decomposition hc hs hEven hSupport he (i := i.val + 1) (j := j.val + 1)
      (by omega) (by omega) (by omega) (by omega) hsmall
    have hij : i.val + 1 = j.val + 1 ↔ i = j := ⟨fun h => Fin.ext (by omega), fun h => h ▸ rfl⟩
    simpa only [crossGram, hij] using h
  · intro i j
    exact minor_remainder_bound hc hs hEven hSupport
      (by omega) (by omega) (by omega) (by omega) he
      (epsilonThreshold_support_conditions hn hsmall).2.2.2

#print axioms minor_entry_decomposition
#print axioms effective_minor_det_ne_zero

private noncomputable def standardBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The exact Weil form admits a nonsingular cross-Gram minor of every order. -/
theorem exactWeil_has_crossGram_minor (n : ℕ) :
    ∃ f h : Fin n → WeilTest, (crossGram exactWeilForm f h).det ≠ 0 := by
  let η : ℝ → ℝ := standardBump
  have hc : HasCompactSupport η := standardBump.hasCompactSupport
  have hs : ContDiff ℝ ∞ η := standardBump.contDiff
  have hEven : η.Even := standardBump.neg
  have hη : η ≠ 0 := by
    intro hz
    have h1 := standardBump.one_of_mem_closedBall (Metric.mem_closedBall_self standardBump.rIn_pos.le)
    have h0 := congrFun hz 0
    change (standardBump : ℝ → ℝ) 0 = 0 at h0
    exact one_ne_zero (h1.symm.trans h0)
  have hSupport : tsupport η ⊆ Ioo (-1 : ℝ) 1 := by
    change tsupport (standardBump : ℝ → ℝ) ⊆ _
    rw [standardBump.tsupport_eq]
    intro x hx
    have h := Metric.mem_closedBall.mp hx
    rw [Real.dist_eq, sub_zero] at h
    change |x| ≤ 1 / 2 at h
    exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  by_cases h0 : n = 0
  · subst n
    exact ⟨Fin.elim0, Fin.elim0, by simp⟩
  · have hn : 1 ≤ n := by omega
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let c := minorCoefficient η
    let A := remainderCoefficient η
    have hc' : 0 < c := mul_pos
      (mul_pos (Real.sqrt_pos.mpr (by norm_num)) lambda_pos)
      (bump_square_integral_pos hc hs.continuous hη)
    have hA := remainderCoefficient_pos hc hs.continuous hη
    have ht : 0 < epsilonThreshold n c A := by
      rw [epsilonThreshold_exact hn]
      exact lt_min (div_pos radius_pos (by positivity)) (div_pos hc' (mul_pos hn' hA))
    let e := epsilonThreshold n c A / 2
    have he : 0 < e := by dsimp [e]; positivity
    have hsmall : e < epsilonThreshold n c A := by dsimp [e]; linarith
    exact ⟨_, _, effective_minor_det_ne_zero hc hs hEven hη hSupport hn he hsmall⟩

theorem exactWeil_infinite_rank : Cardinal.aleph0 ≤ bilinRank exactWeilForm :=
  infiniteRank_of_crossGram_minors exactWeilForm exactWeil_has_crossGram_minor

#print axioms exactWeil_infinite_rank

end D02Weil
