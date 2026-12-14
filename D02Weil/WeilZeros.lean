import D02Weil.WeilNormalization
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.MellinTransform.Decay
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.WeilForm

set_option warningAsError true

open MeasureTheory Set TauCeti TauCeti.LFunctions
open scoped ContDiff

namespace D02Weil

def WeilTest : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.smul_left⟩

noncomputable def weilLaplaceComplex (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp ((s - 1 / 2) * (x : ℂ))

noncomputable def mellinLift (f : ℝ → ℂ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun y => f (Real.log y) * Complex.exp (-(Real.log y : ℂ) / 2))

theorem mellinLift_transform (f : ℝ → ℂ) (s : ℂ) :
    mellin (mellinLift f) s = weilLaplaceComplex f s := by
  rw [mellin, ← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards with x
  rw [mellinLift, indicator_of_mem (Real.exp_pos _), Real.log_exp,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_exp]
  calc
    _ = f x * (Complex.exp (x : ℂ) * Complex.exp ((x : ℂ) * (s - 1)) *
        Complex.exp (-(x : ℂ) / 2)) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      ring

theorem mellinLift_positive_support_isCompact {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    IsCompact (tsupport (mellinLift f) ∩ Ioi (0 : ℝ)) := by
  have htarget := hf.image Real.continuous_exp
  have hsup : tsupport (mellinLift f) ⊆ Real.exp '' tsupport f := by
    apply closure_minimal _ htarget.isClosed
    intro y hy
    have hne := Function.mem_support.mp hy
    have hy0 : 0 < y := by
      by_contra hn
      exact hne (indicator_of_notMem hn _)
    rw [mellinLift, indicator_of_mem hy0] at hne
    exact ⟨Real.log y, subset_closure (Function.mem_support.mpr (left_ne_zero_of_mul hne)),
      Real.exp_log hy0⟩
  have hpos : tsupport (mellinLift f) ⊆ Ioi (0 : ℝ) :=
    hsup.trans (by rintro _ ⟨x, _, rfl⟩; exact Real.exp_pos x)
  rw [Set.inter_eq_left.mpr hpos]
  exact htarget.of_isClosed_subset isClosed_closure hsup

theorem mellinLift_contDiffOn {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (N : ℕ) :
    ContDiffOn ℝ N (mellinLift f) (Ioi 0) := by
  have hl : ContDiffOn ℝ N Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono (fun _ hx => ne_of_gt hx)
  have hFc : ContDiffOn ℝ N (fun y => f (Real.log y)) (Ioi 0) :=
    (hf.of_le (by exact_mod_cast le_top)).comp_contDiffOn hl
  have hlogComplex : ContDiffOn ℝ N (fun y => (Real.log y : ℂ)) (Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hl
  have hex : ContDiffOn ℝ N (fun y => Complex.exp (-(Real.log y : ℂ) / 2)) (Ioi 0) :=
    Complex.contDiff_exp.comp_contDiffOn (hlogComplex.neg.div_const 2)
  exact (hFc.mul hex).congr (fun _ hx => indicator_of_mem hx _)

theorem weilLaplaceComplex_strip_decay {f : ℝ → ℂ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (a b : ℝ) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ∈ Icc a b →
      (1 + |s.im|) ^ N * ‖weilLaplaceComplex f s‖ ≤ C := by
  simpa only [mellinLift_transform] using exists_one_add_abs_im_pow_mul_norm_mellin_le
    (mellinLift_contDiffOn hs N) (mellinLift_positive_support_isCompact hc) isCompact_Icc

theorem weilLaplace_uniform_strip_decay (f : WeilTest) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ∈ Icc 0 1 →
      (1 + |s.im|) ^ N * ‖weilLaplaceComplex f s‖ ≤ C :=
  weilLaplaceComplex_strip_decay f.property.1 f.property.2 0 1 N

theorem weilLaplace_differentiable {F : ℝ → ℝ} (hc : HasCompactSupport F) :
    Differentiable ℂ (weilLaplace F) := by
  have hc' : HasCompactSupport (fun x => (F x : ℂ)) := hc.comp_left Complex.ofReal_zero
  have h : mellin (mellinLift (fun x => (F x : ℂ))) = weilLaplace F :=
    funext (mellinLift_transform _)
  rw [← h]
  exact (mellinLift_positive_support_isCompact hc').differentiable_mellin_of_tsupport_inter_Ioi

theorem weilLaplace_strip_decay {F : ℝ → ℝ} (hs : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (a b : ℝ) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ∈ Icc a b → (1 + |s.im|) ^ N * ‖weilLaplace F s‖ ≤ C := by
  have hc' : HasCompactSupport (fun x => (F x : ℂ)) := hc.comp_left Complex.ofReal_zero
  exact weilLaplaceComplex_strip_decay (Complex.ofRealCLM.contDiff.comp hs) hc' a b N

theorem zetaZeroMult_weilLaplace_summable {F : ℝ → ℝ} (hs : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) : Summable (fun z : ℂ => (zetaZeroMult z : ℂ) * weilLaplace F z) := by
  obtain ⟨C, hC, hbound⟩ := weilLaplace_strip_decay hs hc 0 1 2
  have hsum : Summable (fun z : ℂ => (zetaZeroMult z : ℝ) / (1 + z.im ^ 2)) := by
    simpa only [← zetaZeroMult_def] using riemannZeta_zeros_summable_ordinate
  apply (hsum.mul_left C).of_norm_bounded
  intro z
  by_cases hz : zetaZeroMult z = 0
  · simp [hz]
  have hstrip := re_mem_Ioo_of_zetaZeroMult_ne_zero hz
  have hdecay := hbound z ⟨hstrip.1.le, hstrip.2.le⟩
  have hsq : 1 + z.im ^ 2 ≤ (1 + |z.im|) ^ 2 := by
    nlinarith [abs_nonneg z.im, sq_abs z.im]
  have hmain : ‖weilLaplace F z‖ ≤ C / (1 + z.im ^ 2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans hdecay
  rw [norm_mul, Complex.norm_natCast, mul_comm C, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)

noncomputable def weilSummand (f h : WeilTest) (ρ : ℂ) : ℂ :=
  (zetaZeroMult ρ : ℂ) * (weilLaplaceComplex f ρ * weilLaplaceComplex h (1 - ρ))

noncomputable def exactWeilValue (f h : WeilTest) : ℂ := ∑' ρ : ℂ, weilSummand f h ρ

theorem weilSummand_summable (f h : WeilTest) : Summable (weilSummand f h) := by
  let g (y : ℝ) := starRingEnd ℂ (mellinLift h y)
  have hg : ContDiffOn ℝ 1 g (Ioi 0) := by
    exact (Complex.conjCLE.contDiff).comp_contDiffOn (mellinLift_contDiffOn h.property.1 1)
  have hgc : IsCompact (tsupport g ∩ Ioi 0) := by
    have he : Function.support g = Function.support (mellinLift h) := by
      ext y
      simp [g, Function.mem_support]
    rw [tsupport, he, ← tsupport]
    exact mellinLift_positive_support_isCompact h.property.2
  have hs := summable_weilForm (N := 1) (M := 1) (by decide)
    (mellinLift_contDiffOn f.property.1 1) (mellinLift_positive_support_isCompact f.property.2) hg hgc
  convert hs using 1
  ext ρ
  unfold weilSummand
  rw [mellinLift_transform]
  congr 2
  unfold g
  rw [mellin_conj, map_sub, map_one, Complex.conj_conj, Complex.conj_conj, mellinLift_transform]

theorem exactWeilValue_symm (f h : WeilTest) : exactWeilValue f h = exactWeilValue h f := by
  let e : ℂ ≃ ℂ := ⟨fun ρ => 1 - ρ, fun ρ => 1 - ρ, fun _ => sub_sub_cancel _ _,
    fun _ => sub_sub_cancel _ _⟩
  unfold exactWeilValue
  rw [← e.tsum_eq (weilSummand f h)]
  apply tsum_congr
  intro ρ
  simp only [weilSummand, e, Equiv.coe_fn_mk, zetaZeroMult_one_sub, sub_sub_cancel]
  ring

theorem weilLaplaceComplex_integrable (f : WeilTest) (s : ℂ) :
    Integrable (fun x : ℝ => f.val x * Complex.exp ((s - 1 / 2) * (x : ℂ))) := by
  have hf : Continuous (f : ℝ → ℂ) := f.property.1.continuous
  apply Continuous.integrable_of_hasCompactSupport (hf.mul (by fun_prop))
  exact f.property.2.mul_right

theorem weilLaplaceComplex_add (f g : WeilTest) (s : ℂ) :
    weilLaplaceComplex (↑(f + g)) s = weilLaplaceComplex f s + weilLaplaceComplex g s := by
  unfold weilLaplaceComplex
  change (∫ x : ℝ, (f.val x + g.val x) * Complex.exp ((s - 1 / 2) * (x : ℂ))) = _
  simp_rw [add_mul]
  exact integral_add (weilLaplaceComplex_integrable f s) (weilLaplaceComplex_integrable g s)

theorem weilLaplaceComplex_smul (c : ℂ) (f : WeilTest) (s : ℂ) :
    weilLaplaceComplex (↑(c • f)) s = c * weilLaplaceComplex f s := by
  unfold weilLaplaceComplex
  change (∫ x : ℝ, (c * f.val x) * Complex.exp ((s - 1 / 2) * (x : ℂ))) = _
  simp_rw [mul_assoc, integral_const_mul]

theorem exactWeilValue_add_left (f g h : WeilTest) :
    exactWeilValue (f + g) h = exactWeilValue f h + exactWeilValue g h := by
  unfold exactWeilValue
  have he : weilSummand (f + g) h = fun ρ => weilSummand f h ρ + weilSummand g h ρ := by
    ext ρ
    simp only [weilSummand, weilLaplaceComplex_add]
    ring
  rw [he, (weilSummand_summable f h).tsum_add (weilSummand_summable g h)]

theorem exactWeilValue_smul_left (c : ℂ) (f h : WeilTest) :
    exactWeilValue (c • f) h = c * exactWeilValue f h := by
  unfold exactWeilValue
  have he : weilSummand (c • f) h = fun ρ => c * weilSummand f h ρ := by
    ext ρ
    simp only [weilSummand, weilLaplaceComplex_smul]
    ring
  rw [he, tsum_mul_left]

noncomputable def exactWeilForm : LinearMap.BilinForm ℂ WeilTest :=
  LinearMap.mk₂ ℂ exactWeilValue exactWeilValue_add_left exactWeilValue_smul_left
    (fun f g h => by rw [exactWeilValue_symm f (g + h), exactWeilValue_add_left,
      exactWeilValue_symm g f, exactWeilValue_symm h f])
    (fun c f h => by rw [exactWeilValue_symm f (c • h), exactWeilValue_smul_left,
      exactWeilValue_symm h f]; rfl)

@[simp]
theorem exactWeilForm_apply (f h : WeilTest) : exactWeilForm f h = exactWeilValue f h := rfl

theorem exactWeilForm_symmetric : exactWeilForm.IsSymm := ⟨exactWeilValue_symm⟩

#print axioms weilLaplace_uniform_strip_decay
#print axioms weilSummand_summable
#print axioms exactWeilValue_symm
#print axioms exactWeilForm_symmetric

end D02Weil
