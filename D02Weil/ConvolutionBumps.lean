import D02Weil.Archimedean
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution

set_option warningAsError true

open MeasureTheory Set
open scoped ContDiff Convolution Pointwise

namespace D02Weil

noncomputable def realConvolution (f g : ℝ → ℝ) : ℝ → ℝ :=
  f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g

@[simp]
theorem realConvolution_apply (f g : ℝ → ℝ) (x : ℝ) :
    realConvolution f g x = ∫ y, f y * g (x - y) := rfl

theorem realConvolution_integrable {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (realConvolution f g) :=
  hf.integrable_convolution _ hg

theorem realConvolution_l1 {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    testL1 (realConvolution f g) ≤ testL1 f * testL1 g := by
  have hprod : Integrable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2)) (volume.prod volume) :=
    hf.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg
  unfold testL1
  calc
    _ ≤ ∫ x : ℝ, ∫ y : ℝ, ‖f y * g (x - y)‖ := by
      apply integral_mono (realConvolution_integrable hf hg).norm hprod.norm.integral_prod_left
      intro x
      dsimp only
      rw [realConvolution_apply]
      exact norm_integral_le_integral_norm _
    _ = ∫ y : ℝ, ∫ x : ℝ, ‖f y * g (x - y)‖ := integral_integral_swap hprod.norm
    _ = _ := by
      simp_rw [norm_mul, integral_const_mul, integral_sub_right_eq_self (fun x => ‖g x‖)]
      exact integral_mul_const _ _

noncomputable def scaledBump (η : ℝ → ℝ) (e x : ℝ) : ℝ := η (x / e)

noncomputable def bumpProfile (η : ℝ → ℝ) (e : ℝ) : ℝ → ℝ :=
  realConvolution (scaledBump η e) (scaledBump η e)

theorem scaledBump_integrable {η : ℝ → ℝ} (hη : Integrable η) {e : ℝ} (he : 0 < e) :
    Integrable (scaledBump η e) :=
  (integrable_comp_div_iff η he.ne').mpr hη

theorem scaledBump_compact {η : ℝ → ℝ} (hη : HasCompactSupport η) {e : ℝ} (he : 0 < e) :
    HasCompactSupport (scaledBump η e) := by
  have h := hη.comp_homeomorph (Homeomorph.mulLeft₀ e⁻¹ (inv_ne_zero he.ne'))
  convert h using 1
  funext x
  change η (x / e) = η (e⁻¹ * x)
  rw [div_eq_mul_inv, mul_comm]

theorem scaledBump_smooth {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (e : ℝ) :
    ContDiff ℝ ∞ (scaledBump η e) :=
  hη.comp (contDiff_id.div_const e)

theorem bumpProfile_compact {η : ℝ → ℝ} (hη : HasCompactSupport η) {e : ℝ} (he : 0 < e) :
    HasCompactSupport (bumpProfile η e) :=
  (scaledBump_compact hη he).convolution _ (scaledBump_compact hη he)

theorem bumpProfile_smooth {η : ℝ → ℝ} (hc : HasCompactSupport η) (hs : ContDiff ℝ ∞ η)
    {e : ℝ} (he : 0 < e) : ContDiff ℝ ∞ (bumpProfile η e) := by
  have hsc := scaledBump_compact hc he
  have hss := scaledBump_smooth hs e
  exact hsc.contDiff_convolution_right _
    (hss.continuous.integrable_of_hasCompactSupport hsc).locallyIntegrable hss

theorem bumpProfile_even {η : ℝ → ℝ} (hη : η.Even) (e : ℝ) : (bumpProfile η e).Even := by
  have h : (scaledBump η e).Even := by intro x; simpa only [scaledBump, neg_div] using hη (x / e)
  intro x
  exact convolution_neg_of_neg_eq (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ) (Filter.Eventually.of_forall h)
    (Filter.Eventually.of_forall h)

theorem scaledBump_l1 (η : ℝ → ℝ) {e : ℝ} (he : 0 < e) :
    testL1 (scaledBump η e) = e * testL1 η := by
  unfold testL1 scaledBump
  rw [Measure.integral_comp_div (fun x => ‖η x‖), abs_of_pos he, smul_eq_mul]

theorem bumpProfile_l1 {η : ℝ → ℝ} (hη : Integrable η) {e : ℝ} (he : 0 < e) :
    testL1 (bumpProfile η e) ≤ e ^ 2 * testL1 η ^ 2 := by
  calc
    _ ≤ testL1 (scaledBump η e) * testL1 (scaledBump η e) :=
      realConvolution_l1 (scaledBump_integrable hη he) (scaledBump_integrable hη he)
    _ = _ := by rw [scaledBump_l1 η he]; ring

theorem bumpProfile_scaling (η : ℝ → ℝ) {e : ℝ} (he : 0 < e) (x : ℝ) :
    bumpProfile η e x = e * realConvolution η η (x / e) := by
  simp only [bumpProfile, realConvolution_apply, scaledBump]
  simp_rw [sub_div]
  rw [Measure.integral_comp_div (fun y => η y * η (x / e - y)), abs_of_pos he, smul_eq_mul]

theorem bumpProfile_zero (η : ℝ → ℝ) (hEven : η.Even) {e : ℝ} (he : 0 < e) :
    bumpProfile η e 0 = e * ∫ x, η x ^ 2 := by
  rw [bumpProfile_scaling η he, zero_div, realConvolution_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [zero_sub, hEven x, pow_two]

theorem bumpProfile_support {η : ℝ → ℝ} (hη : tsupport η ⊆ Ioo (-1 : ℝ) 1)
    (hc : HasCompactSupport η) {e : ℝ} (he : 0 < e) :
    tsupport (bumpProfile η e) ⊆ Ioo (-(2 * e)) (2 * e) := by
  have hc' : HasCompactSupport (scaledBump η e) := scaledBump_compact hc he
  have hsub : tsupport (scaledBump η e) ⊆ Ioo (-e) e := by
    have hcpre : tsupport (scaledBump η e) ⊆ (fun x : ℝ => x / e) ⁻¹' tsupport η :=
      closure_minimal (fun x hx => subset_closure hx) (isClosed_closure.preimage (continuous_id.div_const e))
    intro x hx
    have h := hη (hcpre hx)
    exact ⟨by linarith [(lt_div_iff₀ he).mp h.1], by linarith [(div_lt_iff₀ he).mp h.2]⟩
  have hs : IsCompact (tsupport (scaledBump η e) + tsupport (scaledBump η e)) :=
    IsCompact.add hc' hc'
  apply (closure_minimal (support_convolution_subset_swap _ |>.trans
    (add_subset_add subset_closure subset_closure)) hs.isClosed).trans
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
  exact ⟨by linarith [(hsub ha).1, (hsub hb).1], by linarith [(hsub ha).2, (hsub hb).2]⟩

theorem testL1_add_le {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    testL1 (fun x => f x + g x) ≤ testL1 f + testL1 g := by
  unfold testL1
  rw [← integral_add hf.norm hg.norm]
  exact integral_mono (hf.add hg).norm (hf.norm.add hg.norm) (fun x => norm_add_le (f x) (g x))

theorem pairBump_l1 {P : ℝ → ℝ} (hP : Integrable P) (n i j : ℕ) :
    Integrable (pairBump P n i j) ∧ testL1 (pairBump P n i j) ≤ 4 * testL1 P := by
  let a := fun x => P (x - centerPlus n i j)
  let b := fun x => P (x + centerMinus n i j)
  let c := fun x => P (x - centerMinus n i j)
  let d := fun x => P (x + centerPlus n i j)
  have ha : Integrable a := hP.comp_sub_right _
  have hb : Integrable b := hP.comp_add_right _
  have hc : Integrable c := hP.comp_sub_right _
  have hd : Integrable d := hP.comp_add_right _
  refine ⟨((ha.add hb).add hc).add hd, ?_⟩
  have h₁ := testL1_add_le (f := fun x => a x + b x + c x) ((ha.add hb).add hc) hd
  have h₂ := testL1_add_le (f := fun x => a x + b x) (ha.add hb) hc
  have h₃ := testL1_add_le ha hb
  have ha' : testL1 a = testL1 P := integral_sub_right_eq_self (fun x => ‖P x‖) _
  have hb' : testL1 b = testL1 P := integral_add_right_eq_self (fun x => ‖P x‖) _
  have hc' : testL1 c = testL1 P := integral_sub_right_eq_self (fun x => ‖P x‖) _
  have hd' : testL1 d = testL1 P := integral_add_right_eq_self (fun x => ‖P x‖) _
  rw [hd'] at h₁
  rw [hc'] at h₂
  rw [ha', hb'] at h₃
  change testL1 (fun x => a x + b x + c x + d x) ≤ _
  linarith

theorem pairBump_profile_l1 {η : ℝ → ℝ} (hη : Integrable η) {e : ℝ} (he : 0 < e)
    (n i j : ℕ) :
    testL1 (pairBump (bumpProfile η e) n i j) ≤ 4 * e ^ 2 * testL1 η ^ 2 := by
  have hP : Integrable (bumpProfile η e) :=
    realConvolution_integrable (scaledBump_integrable hη he) (scaledBump_integrable hη he)
  have h := (pairBump_l1 hP n i j).2
  exact h.trans ((mul_le_mul_of_nonneg_left (bumpProfile_l1 hη he) (by norm_num)).trans_eq (by ring))

theorem pairBump_smooth {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (n i j : ℕ) :
    ContDiff ℝ ∞ (pairBump P n i j) :=
  (((hP.comp (contDiff_id.sub contDiff_const)).add (hP.comp (contDiff_id.add contDiff_const))).add
    (hP.comp (contDiff_id.sub contDiff_const))).add (hP.comp (contDiff_id.add contDiff_const))

theorem pairBump_compact {P : ℝ → ℝ} (hP : HasCompactSupport P) (n i j : ℕ) :
    HasCompactSupport (pairBump P n i j) := by
  have htranslate (a : ℝ) : HasCompactSupport (fun x => P (x + a)) :=
    hP.comp_homeomorph (Homeomorph.addRight a)
  unfold pairBump
  simp_rw [sub_eq_add_neg]
  exact (((htranslate _).add (htranslate _)).add (htranslate _)).add (htranslate _)

#print axioms realConvolution_l1
#print axioms scaledBump_l1
#print axioms bumpProfile_l1
#print axioms bumpProfile_scaling
#print axioms bumpProfile_zero
#print axioms bumpProfile_support
#print axioms pairBump_profile_l1

end D02Weil
