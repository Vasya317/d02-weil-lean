import D02Weil.PrimeAtom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact

set_option warningAsError true

open MeasureTheory

namespace D02Weil

noncomputable def archKernel (r : ℝ) : ℝ := Real.exp (r / 2) / Real.sinh r

noncomputable def archSpace (F : ℝ → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ x, archKernel |x| * F x

noncomputable def testL1 (F : ℝ → ℝ) : ℝ := ∫ x, ‖F x‖

noncomputable def weilLaplace (F : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, (F x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ))

theorem annulus_kernel_max {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ r ∈ Set.Icc δ M, 0 ≤ archKernel r ∧
      ∀ x ∈ Set.Icc δ M, archKernel x ≤ archKernel r := by
  have hc : ContinuousOn archKernel (Set.Icc δ M) :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.div
      Real.continuous_sinh.continuousOn
      (fun x hx => (Real.sinh_pos_iff.mpr (hδ.trans_le hx.1)).ne')
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hδM) hc
  exact ⟨r, hr, div_nonneg (Real.exp_pos _).le (Real.sinh_pos_iff.mpr (hδ.trans_le hr.1)).le,
    fun x hx => hmax hx⟩

theorem archSpace_le_annulus {F : ℝ → ℝ} (hF : Integrable F) {δ M r : ℝ}
    (hδ : 0 < δ) (hr : r ∈ Set.Icc δ M)
    (hmax : ∀ t ∈ Set.Icc δ M, archKernel t ≤ archKernel r)
    (hs : ∀ x, F x ≠ 0 → |x| ∈ Set.Icc δ M) :
    |archSpace F| ≤ (1 / 2 : ℝ) * archKernel r * testL1 F := by
  have hr0 : 0 ≤ archKernel r :=
    div_nonneg (Real.exp_pos _).le (Real.sinh_pos_iff.mpr (hδ.trans_le hr.1)).le
  have hpoint : ∀ x, ‖archKernel |x| * F x‖ ≤ archKernel r * ‖F x‖ := by
    intro x
    by_cases hz : F x = 0
    · simp [hz]
    · have hpos : 0 ≤ archKernel |x| :=
        div_nonneg (Real.exp_pos _).le (Real.sinh_pos_iff.mpr (hδ.trans_le (hs x hz).1)).le
      rw [norm_mul, Real.norm_eq_abs (archKernel |x|), abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_right (hmax _ (hs x hz)) (norm_nonneg _)
  have hbound := norm_integral_le_of_norm_le
    (f := fun x => archKernel |x| * F x) (hF.norm.const_mul (archKernel r))
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul, Real.norm_eq_abs] at hbound
  unfold archSpace testL1
  rw [abs_mul, abs_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0), neg_neg, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by norm_num)

theorem weilLaplace_endpoint_bound {F : ℝ → ℝ} (hF : Integrable F) {M s : ℝ}
    (hs : |s - 1 / 2| ≤ 1 / 2) (hSupport : ∀ x, F x ≠ 0 → |x| ≤ M) :
    ‖weilLaplace F (s : ℂ)‖ ≤ Real.exp (M / 2) * testL1 F := by
  have hpoint : ∀ x : ℝ, ‖(F x : ℂ) * Complex.exp (((s : ℂ) - 1 / 2) * (x : ℂ))‖ ≤
      Real.exp (M / 2) * ‖F x‖ := by
    intro x
    by_cases hz : F x = 0
    · simp [hz]
    · have hRe : ((((s : ℂ) - 1 / 2) * (x : ℂ)) : ℂ).re = (s - 1 / 2) * x := by
        simp [Complex.mul_re, Complex.sub_re]
      have hEx : (s - 1 / 2) * x ≤ M / 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        calc
          |s - 1 / 2| * |x| ≤ (1 / 2 : ℝ) * M :=
            mul_le_mul hs (hSupport x hz) (abs_nonneg _) (by norm_num)
          _ = M / 2 := by ring
      rw [norm_mul, Complex.norm_real, Complex.norm_exp, hRe, mul_comm (‖F x‖)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hEx) (norm_nonneg _)
  have hbound := norm_integral_le_of_norm_le (hF.norm.const_mul (Real.exp (M / 2)))
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hbound
  exact hbound

theorem weilLaplace_endpoints_bound {F : ℝ → ℝ} (hF : Integrable F) {M : ℝ}
    (hSupport : ∀ x, F x ≠ 0 → |x| ≤ M) :
    ‖weilLaplace F 0‖ + ‖weilLaplace F 1‖ ≤ 2 * Real.exp (M / 2) * testL1 F := by
  have h0 := weilLaplace_endpoint_bound hF (s := 0) (by norm_num) hSupport
  have h1 := weilLaplace_endpoint_bound hF (s := 1) (by norm_num) hSupport
  push_cast at h0 h1
  linarith

#print axioms annulus_kernel_max
#print axioms archSpace_le_annulus
#print axioms weilLaplace_endpoints_bound

end D02Weil
