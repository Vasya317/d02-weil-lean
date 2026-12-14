import D02Weil.WeilNormalization
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option warningAsError true

open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace D02Weil

private noncomputable def toComplexSchwartz {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) : 𝓢(ℝ, ℂ) :=
  (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs)

theorem weilFourier_integrable {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) : Integrable (weilFourier F) := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have h := (𝓕 (toComplexSchwartz hc hs)).integrable.comp_mul_left'
    (show -(2 * Real.pi)⁻¹ ≠ 0 by exact neg_ne_zero.mpr (inv_ne_zero hpi))
  convert h using 1
  ext t
  rw [weilFourier_eq_mathlib, show -(2 * Real.pi)⁻¹ * t = -t / (2 * Real.pi) by ring]
  rfl

theorem weilFourier_integrable_first_moment {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) : Integrable (fun t => ‖t‖ * ‖weilFourier F t‖) := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  set a := -(2 * Real.pi)⁻¹
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hpi)
  have h := (((𝓕 (toComplexSchwartz hc hs)).integrable_pow_mul volume 1).comp_mul_left' ha).const_mul
    (‖a‖⁻¹)
  convert h using 1
  ext t
  have harg : a * t = -t / (2 * Real.pi) := by dsimp [a]; ring
  simp only [pow_one, norm_mul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul,
    harg, weilFourier_eq_mathlib]
  rfl

set_option maxHeartbeats 800000 in
theorem weilFourier_inversion {F : ℝ → ℝ} (hc : HasCompactSupport F) (hs : ContDiff ℝ ∞ F)
    (x : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ t : ℝ, weilFourier F t * Complex.exp (Complex.I * ((-t * x : ℝ) : ℂ))) =
      (F x : ℂ) := by
  let f := toComplexSchwartz hc hs
  let g (w : ℝ) := Complex.exp ((2 * Real.pi * x * w : ℝ) * Complex.I) * 𝓕 (f : ℝ → ℂ) w
  have hinv : (∫ w : ℝ, g w) = (F x : ℂ) := by
    have h' : (𝓕⁻ (𝓕 f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = f :=
      FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) f
    have h := congrFun (congrArg (fun k : 𝓢(ℝ, ℂ) => (k : ℝ → ℂ))
      h') x
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
      Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
    convert h using 1
    · apply integral_congr_ae
      filter_upwards with w
      simp only [g, smul_eq_mul]
      congr 2
      push_cast
      ring
    · rfl
  set a := -(2 * Real.pi)⁻¹
  have hpi : 0 < 2 * Real.pi := by positivity
  have ha : |a⁻¹| = 2 * Real.pi := by
    simp [a, abs_of_pos hpi]
  have hchange : (∫ t : ℝ, weilFourier F t * Complex.exp (Complex.I * ((-t * x : ℝ) : ℂ))) =
      ∫ t : ℝ, g (a * t) := by
    apply integral_congr_ae
    filter_upwards with t
    have harg : a * t = -t / (2 * Real.pi) := by dsimp [a]; ring
    have he : (2 * Real.pi * x * (a * t) : ℝ) = -t * x := by
      rw [harg]
      field_simp [hpi.ne']
    change _ = Complex.exp ((2 * Real.pi * x * (a * t) : ℝ) * Complex.I) *
      𝓕 (f : ℝ → ℂ) (a * t)
    rw [he, harg, weilFourier_eq_mathlib, mul_comm Complex.I, mul_comm (Complex.exp _)]
    rfl
  rw [hchange, Measure.integral_comp_mul_left, ha, hinv, Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem archKernel_moment_integrable :
    IntegrableOn (fun x => x * archKernel x) (Ioi (0 : ℝ)) := by
  have hm : Measurable (fun x => x * archKernel x) := by unfold archKernel; fun_prop
  have hnear : IntegrableOn (fun x => x * archKernel x) (Ioc (0 : ℝ) 1) := by
    have hc : IntegrableOn (fun _ : ℝ => Real.exp (1 / 2)) (Ioc (0 : ℝ) 1) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hc.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hpos := Real.sinh_pos_iff.mpr hx.1
    have hnon : 0 ≤ x * archKernel x := mul_nonneg hx.1.le
      (div_nonneg (Real.exp_pos _).le hpos.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hnon, archKernel, ← mul_div_assoc]
    apply (div_le_iff₀ hpos).mpr
    exact mul_le_mul (Real.self_le_sinh_iff.mpr hx.1.le)
      (Real.exp_le_exp.mpr (by linarith [hx.2])) (Real.exp_pos _).le hpos.le
      |>.trans_eq (mul_comm _ _)
  have hfar : IntegrableOn (fun x => x * archKernel x) (Ioi (1 : ℝ)) := by
    have hdecay : IntegrableOn (fun x : ℝ => 4 * (x * Real.exp (-(1 / 2 : ℝ) * x))) (Ioi 1) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
      change Integrable _ (volume.restrict (Ioi (1 : ℝ)))
      simpa only [Real.rpow_one] using (h.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul 4
    refine hdecay.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hpos := Real.sinh_pos_iff.mpr hx0
    have hnon : 0 ≤ x * archKernel x := mul_nonneg hx0.le
      (div_nonneg (Real.exp_pos _).le hpos.le)
    have hlarge : 2 ≤ Real.exp (2 * x) :=
      (show 2 ≤ 2 * x + 1 by linarith).trans (Real.add_one_le_exp _)
    have hsinh : Real.exp x / 4 ≤ Real.sinh x := by
      rw [Real.sinh_eq, Real.exp_neg]
      rw [two_mul x, Real.exp_add] at hlarge
      have h := (div_le_iff₀ (Real.exp_pos x)).mpr (by linarith : 1 ≤ Real.exp x / 2 * Real.exp x)
      rw [one_div] at h
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnon, archKernel, ← mul_div_assoc]
    calc
      _ ≤ x * Real.exp (x / 2) / (Real.exp x / 4) :=
        div_le_div_of_nonneg_left (mul_nonneg hx0.le (Real.exp_pos _).le) (by positivity) hsinh
      _ = _ := by
        have he : Real.exp (x / 2) = Real.exp x * Real.exp (-(1 / 2 : ℝ) * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [he]
        field_simp [Real.exp_ne_zero]
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact hnear.union hfar

private theorem archGauss_le (t x : ℝ) (hx : 0 < x) :
    ‖archGauss t x‖ ≤ ‖t‖ * (x * archKernel x) := by
  have hkernel : 0 ≤ archKernel x :=
    div_nonneg (Real.exp_pos _).le (Real.sinh_pos_iff.mpr hx).le
  have hphase : ‖1 - Complex.exp (Complex.I * ((-t * x : ℝ) : ℂ))‖ ≤ ‖t‖ * x := by
    rw [norm_sub_rev]
    simpa only [norm_mul, norm_neg, Real.norm_of_nonneg hx.le] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -t * x))
  rw [archGauss, norm_mul, Complex.norm_real, Real.norm_of_nonneg hkernel]
  calc
    _ ≤ archKernel x * (‖t‖ * x) := mul_le_mul_of_nonneg_left hphase hkernel
    _ = _ := by ring

private theorem archGauss_product_integrable {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) :
    Integrable (fun p : ℝ × ℝ => weilFourier F p.1 * archGauss p.1 p.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
  have hF : Continuous (weilFourier F) := by
    rw [show weilFourier F = fun t => 𝓕 (fun x => (F x : ℂ)) (-t / (2 * Real.pi)) from
      funext (weilFourier_eq_mathlib F)]
    have h := (𝓕 (toComplexSchwartz hc hs)).continuous.comp
      (show Continuous (fun t : ℝ => -t / (2 * Real.pi)) by fun_prop)
    exact h
  have hm : Measurable (fun p : ℝ × ℝ => weilFourier F p.1 * archGauss p.1 p.2) := by
    unfold archGauss archKernel
    fun_prop
  refine ((weilFourier_integrable_first_moment hc hs).mul_prod archKernel_moment_integrable).mono'
    hm.aestronglyMeasurable ?_
  have hpos : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Ioi 0)), p.2 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with p hp
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (archGauss_le p.1 p.2 hp) (norm_nonneg _)).trans_eq (by ring)

theorem weilFourier_phase_integral {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) (x : ℝ) :
    (∫ t : ℝ, weilFourier F t * Complex.exp (Complex.I * ((-t * x : ℝ) : ℂ))) =
      (2 * (Real.pi : ℂ)) * (F x : ℂ) := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h := weilFourier_inversion hc hs x
  rw [one_div, inv_mul_eq_iff_eq_mul₀ hpi] at h
  simpa only [mul_comm] using h

private theorem weilFourier_zero_integral {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) (h0 : F 0 = 0) : (∫ t, weilFourier F t) = 0 := by
  simpa only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, h0] using
    weilFourier_phase_integral hc hs 0

theorem weilFourier_mul_phase_integrable {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) (x : ℝ) :
    Integrable (fun t => weilFourier F t * Complex.exp (Complex.I * ((-t * x : ℝ) : ℂ))) := by
  apply (weilFourier_integrable hc hs).norm.mono'
  · apply AEStronglyMeasurable.mul (weilFourier_integrable hc hs).aestronglyMeasurable
    exact (show Measurable (fun t : ℝ => Complex.exp (Complex.I * ((-t * x : ℝ) : ℂ))) by
      fun_prop).aestronglyMeasurable
  · filter_upwards with t
    simp [Complex.norm_exp, Complex.mul_re]

private theorem archGauss_inner {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) (h0 : F 0 = 0) (x : ℝ) :
    (∫ t : ℝ, weilFourier F t * archGauss t x) =
      -(2 * (Real.pi : ℂ)) * ((archKernel x * F x : ℝ) : ℂ) := by
  calc
    _ = (archKernel x : ℂ) * (∫ t : ℝ, weilFourier F t -
          weilFourier F t * Complex.exp (Complex.I * ((-t * x : ℝ) : ℂ))) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      unfold archGauss
      ring
    _ = _ := by
      rw [integral_sub (weilFourier_integrable hc hs) (weilFourier_mul_phase_integrable hc hs x),
        weilFourier_zero_integral hc hs h0, weilFourier_phase_integral hc hs x]
      push_cast
      ring

theorem archFrequency_eq_halfline {F : ℝ → ℝ} (hc : HasCompactSupport F) (hs : ContDiff ℝ ∞ F)
    (h0 : F 0 = 0) :
    archFrequency F = -((∫ x in Ioi (0 : ℝ), archKernel x * F x : ℝ) : ℂ) := by
  have hpair := archGauss_product_integrable hc hs
  have hdiff : (fun t => weilFourier F t * (Complex.digamma (archLine t) -
        Complex.digamma (archLine 0))) =
      fun t => ∫ x in Ioi (0 : ℝ), weilFourier F t * archGauss t x := by
    ext t
    rw [digamma_sub_at_quarter, integral_const_mul]
  have hInt : Integrable (fun t => weilFourier F t *
      (Complex.digamma (archLine t) - Complex.digamma (archLine 0))) := hdiff ▸ hpair.integral_prod_left
  have hsplit :
      (fun t => weilFourier F t * Complex.digamma (archLine t)) =
      fun t => weilFourier F t * (Complex.digamma (archLine t) - Complex.digamma (archLine 0)) +
        weilFourier F t * Complex.digamma (archLine 0) := by
    ext t
    ring
  rw [archFrequency, hsplit,
    integral_add hInt ((weilFourier_integrable hc hs).mul_const (Complex.digamma (archLine 0))),
    integral_mul_const, weilFourier_zero_integral hc hs h0, zero_mul, add_zero, hdiff,
    integral_integral_swap hpair]
  simp_rw [archGauss_inner hc hs h0]
  rw [integral_const_mul, integral_complex_ofReal]
  field_simp [Real.pi_ne_zero]

theorem archFrequency_eq_halfline_even {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) (he : F.Even) (h0 : F 0 = 0) :
    archFrequency F = -((∫ x in Ioi (0 : ℝ),
      Real.exp (x / 2) * (F x + F (-x)) / (Real.exp x - Real.exp (-x)) : ℝ) : ℂ) := by
  rw [archFrequency_eq_halfline hc hs h0]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  have hpos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  rw [he x, archKernel, ← show 2 * Real.sinh x = Real.exp x - Real.exp (-x) by
    rw [Real.sinh_eq]; ring]
  field_simp [hpos.ne']
  ring

theorem archFrequency_eq_archSpace {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) (he : F.Even) (h0 : F 0 = 0) :
    archFrequency F = (archSpace F : ℂ) := by
  rw [archFrequency_eq_halfline hc hs h0, archSpace]
  have hF (x : ℝ) : F |x| = F x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, he x]
  have hsplit : (∫ x : ℝ, archKernel |x| * F x) =
      2 * ∫ x in Ioi (0 : ℝ), archKernel x * F x := by
    simpa only [hF] using (integral_comp_abs (f := fun x => archKernel x * F x))
  rw [hsplit]
  push_cast
  ring

theorem archFrequency_le_annulus {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) (he : F.Even) {δ M r : ℝ} (hδ : 0 < δ)
    (hr : r ∈ Icc δ M) (hmax : ∀ x ∈ Icc δ M, archKernel x ≤ archKernel r)
    (hSupport : ∀ x, F x ≠ 0 → |x| ∈ Icc δ M) :
    ‖archFrequency F‖ ≤ (1 / 2 : ℝ) * archKernel r * testL1 F := by
  have h0 : F 0 = 0 := by
    by_contra hn
    have h := (hSupport 0 hn).1
    simp at h
    exact hδ.not_ge h
  rw [archFrequency_eq_archSpace hc hs he h0, Complex.norm_real, Real.norm_eq_abs]
  exact archSpace_le_annulus (hs.continuous.integrable_of_hasCompactSupport hc) hδ hr hmax hSupport

#print axioms weilFourier_integrable_first_moment
#print axioms weilFourier_inversion
#print axioms archKernel_moment_integrable
#print axioms archGauss_product_integrable
#print axioms archFrequency_eq_halfline
#print axioms archFrequency_eq_halfline_even
#print axioms archFrequency_eq_archSpace
#print axioms archFrequency_le_annulus

end D02Weil
