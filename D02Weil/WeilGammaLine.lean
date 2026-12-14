import D02Weil.WeilPrimeLine
import D02Weil.WeilZeros
import TauCeti.Analysis.Contour.Residue.VerticalLineShift
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

set_option warningAsError true

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace D02Weil

@[simp] theorem verticalPoint_re (c t : ℝ) : (verticalPoint c t).re = c := by
  simp [verticalPoint, Complex.mul_re]

@[simp] theorem verticalPoint_im (c t : ℝ) : (verticalPoint c t).im = t := by
  simp [verticalPoint, Complex.mul_im]

private theorem digamma_half_linear_bound {a b : ℝ} (ha : 0 < a) :
    ∃ B > (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a b →
      ‖digamma (z / 2)‖ ≤ B * (1 + |z.im|) := by
  obtain ⟨B, hB, h⟩ := Complex.exists_norm_digamma_le_log (b := b / 2) (half_pos ha)
  have hr (z : ℂ) : (z / 2).re = z.re / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
  have hi (z : ℂ) : (z / 2).im = z.im / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
  refine ⟨2 * B, by positivity, fun z hz => ?_⟩
  have hdiv : (z / 2).re ∈ Icc (a / 2) (b / 2) := by
    rw [hr]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hlog := Real.log_le_sub_one_of_pos (show 0 < |(z / 2).im| + 2 by positivity)
  apply (h (z / 2) hdiv).trans
  apply (mul_le_mul_of_nonneg_left hlog hB.le).trans
  rw [hi, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [abs_nonneg z.im]

private theorem gamma_logDeriv_eq_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    logDeriv Gammaℝ z = digamma (z / 2) / 2 - (Real.log Real.pi : ℂ) / 2 := by
  apply Complex.logDeriv_Gammaℝ
  intro n hn
  have h := congrArg Complex.re hn
  norm_num [Complex.mul_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem gamma_logDeriv_horizontal_bound :
    ∃ B > (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc (-1) 2 → 1 ≤ |z.im| →
      ‖logDeriv Gammaℝ z‖ ≤ B * (1 + |z.im|) := by
  obtain ⟨B, hB, hbound⟩ := digamma_half_linear_bound (b := 4) (by norm_num : 0 < (1 : ℝ))
  refine ⟨B + |Real.log Real.pi| + 1, by positivity, fun z hz him => ?_⟩
  have him0 : z.im ≠ 0 := by intro h; rw [h, abs_zero] at him; norm_num at him
  have hshift : (z + 2).re ∈ Icc (1 : ℝ) 4 := by
    constructor <;> norm_num <;> linarith [hz.1, hz.2]
  have hnorm1 : 1 ≤ ‖z‖ := him.trans (Complex.abs_im_le_norm z)
  have hinv : ‖z⁻¹‖ ≤ 1 := by simpa [norm_inv] using inv_le_one_of_one_le₀ hnorm1
  have hre : 0 < (z + 2).re := lt_of_lt_of_le zero_lt_one hshift.1
  have hψ := hbound (z + 2) hshift
  norm_num at hψ
  have hrec : logDeriv Gammaℝ z = logDeriv Gammaℝ (z + 2) - z⁻¹ := by
    rw [Complex.logDeriv_Gammaℝ_add_two (Complex.Gammaℝ_ne_zero_of_im_ne_zero him0), add_sub_cancel_right]
  rw [hrec, gamma_logDeriv_eq_of_re_pos hre]
  refine (norm_sub_le _ _).trans ?_
  have hg := norm_sub_le (digamma ((z + 2) / 2) / 2) ((Real.log Real.pi : ℂ) / 2)
  norm_num [norm_div, Complex.norm_real, Real.norm_eq_abs] at hg
  nlinarith [abs_nonneg (Real.log Real.pi), abs_nonneg z.im]

private theorem analyticAt_digamma_half {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (fun w : ℂ => digamma (w / 2)) z := by
  apply AnalyticAt.comp (f := fun w : ℂ => w / 2)
  · apply Complex.analyticOnNhd_digamma_re_pos
    change 0 < (z / 2).re
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    positivity
  · exact analyticAt_id.div_const

private theorem weilLaplace_digamma_half_integrable {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) {c : ℝ} (hline : c ∈ Icc (1 / 2) 2) :
    Integrable (fun t => weilLaplace F (verticalPoint c t) * digamma (verticalPoint c t / 2)) := by
  obtain ⟨B, hB, hbound⟩ := digamma_half_linear_bound (b := 2) (by norm_num : 0 < (1/2 : ℝ))
  have hGc := verticalWeight_compact hc c
  have hGs := verticalWeight_smooth hs c
  have hnorm := (weilFourier_integrable hGc hGs).norm
  have hmoment := weilFourier_integrable_first_moment hGc hGs
  apply ((hnorm.add hmoment).const_mul B).mono'
  · have hcont : Continuous (fun t => digamma (verticalPoint c t / 2)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (analyticAt_digamma_half (show 0 < (verticalPoint c t).re by
        rw [verticalPoint_re]; linarith [hline.1])).continuousAt.comp (by unfold verticalPoint; fun_prop)
    simp_rw [weilLaplace_vertical]
    exact (weilFourier_integrable hGc hGs).aestronglyMeasurable.mul hcont.aestronglyMeasurable
  · filter_upwards with t
    rw [norm_mul, weilLaplace_vertical]
    have h := hbound (verticalPoint c t) (by simpa only [verticalPoint_re] using hline)
    rw [verticalPoint_im] at h
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [Real.norm_eq_abs]
    ring

private theorem weilLaplace_digamma_shift {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) :
    (∫ t, weilLaplace F (verticalPoint 2 t) * digamma (verticalPoint 2 t / 2)) =
      ∫ t, weilFourier F t * digamma (archLine t) := by
  let g (s : ℂ) := weilLaplace F s * digamma (s / 2)
  have han (s : ℂ) (hs : 0 < s.re) : AnalyticAt ℂ g s :=
    ((weilLaplace_differentiable hc).analyticAt s).mul (analyticAt_digamma_half hs)
  obtain ⟨B, hB, hψ⟩ := digamma_half_linear_bound (b := 2) (by norm_num : 0 < (1/2 : ℝ))
  obtain ⟨C, hC, hΦ⟩ := weilLaplace_strip_decay hs hc (1 / 2) 2 2
  have hnorm (c t : ℝ) (hc : c ∈ Icc (1 / 2) 2) :
      ‖g (verticalPoint c t)‖ ≤ C * B / (1 + |t|) := by
    have h₁ := hΦ (verticalPoint c t) (by rwa [verticalPoint_re])
    have h₂ := hψ (verticalPoint c t) (by rwa [verticalPoint_re])
    rw [verticalPoint_im] at h₁ h₂
    rw [show ‖g (verticalPoint c t)‖ = ‖weilLaplace F (verticalPoint c t)‖ *
      ‖digamma (verticalPoint c t / 2)‖ from norm_mul _ _]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ ‖weilLaplace F (verticalPoint c t)‖ * (B * (1 + |t|)) * (1 + |t|) := by gcongr
      _ = ((1 + |t|) ^ 2 * ‖weilLaplace F (verticalPoint c t)‖) * B := by ring
      _ ≤ C * B := mul_le_mul_of_nonneg_right h₁ hB.le
  have hlimit : Tendsto (fun T : ℝ => C * B / (1 + |T|)) atTop (𝓝 0) := by
    have htop : Tendsto (fun T : ℝ => 1 + |T|) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp htop).const_mul (C * B)
  have hshift := TauCeti.Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue_of_norm_le g
    (by norm_num : (1 / 2 : ℝ) ≤ 2) ∅ (by simp)
    (fun s hs => (han s (by linarith [hs.1.1])).continuousAt.continuousWithinAt)
    (fun s hs => (han s (by linarith [hs.1.1])).differentiableAt.differentiableWithinAt)
    (weilLaplace_digamma_half_integrable hc hs (show (2 : ℝ) ∈ Icc (1 / 2) 2 by norm_num))
    (weilLaplace_digamma_half_integrable hc hs (show (1 / 2 : ℝ) ∈ Icc (1 / 2) 2 by norm_num))
    hlimit (Eventually.of_forall fun T x hx =>
      ⟨hnorm x T hx, by
        simpa only [verticalPoint, Complex.ofReal_neg, neg_mul, sub_eq_add_neg, abs_neg] using
          hnorm x (-T) hx⟩)
  simp only [Finset.sum_empty, mul_zero, sub_eq_zero] at hshift
  change (∫ t : ℝ, g (verticalPoint 2 t)) = ∫ t : ℝ, g (verticalPoint (1 / 2) t) at hshift
  change (∫ t : ℝ, g (verticalPoint 2 t)) = _
  rw [hshift]
  apply integral_congr_ae
  filter_upwards with t
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  change weilLaplace F (verticalPoint (1 / 2) t) * digamma (verticalPoint (1 / 2) t / 2) = _
  unfold verticalPoint weilFourier archLine
  rw [hhalf]
  congr 2
  ring

theorem weil_gamma_line_with_integrability {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) :
    Integrable (fun t => weilLaplace F (verticalPoint 2 t) * logDeriv Gammaℝ (verticalPoint 2 t)) ∧
    (2 / (2 * (Real.pi : ℂ))) *
      (∫ t, weilLaplace F (verticalPoint 2 t) * logDeriv Gammaℝ (verticalPoint 2 t)) =
        archFrequency F - ((F 0 * Real.log Real.pi : ℝ) : ℂ) := by
  have hGamma (t : ℝ) : logDeriv Gammaℝ (verticalPoint 2 t) =
      digamma (verticalPoint 2 t / 2) / 2 - (Real.log Real.pi : ℂ) / 2 := by
    exact gamma_logDeriv_eq_of_re_pos (by simp)
  have hInt : Integrable (fun t => weilLaplace F (verticalPoint 2 t)) := by
    simp_rw [weilLaplace_vertical]
    exact weilFourier_integrable (verticalWeight_compact hc 2) (verticalWeight_smooth hs 2)
  have hψ := weilLaplace_digamma_half_integrable hc hs (show (2 : ℝ) ∈ Icc (1 / 2) 2 by norm_num)
  have h0 : (∫ t, weilLaplace F (verticalPoint 2 t)) = (2 * (Real.pi : ℂ)) * (F 0 : ℂ) := by
    simp_rw [weilLaplace_vertical]
    simpa [verticalWeight] using
      weilFourier_phase_integral (verticalWeight_compact hc 2) (verticalWeight_smooth hs 2) 0
  have hsplit (t : ℝ) :
      weilLaplace F (verticalPoint 2 t) * logDeriv Gammaℝ (verticalPoint 2 t) =
        (weilLaplace F (verticalPoint 2 t) * digamma (verticalPoint 2 t / 2)) * (2 : ℂ)⁻¹ -
          (weilLaplace F (verticalPoint 2 t) * (Real.log Real.pi : ℂ)) * (2 : ℂ)⁻¹ := by
    rw [hGamma]
    ring
  have hψ' := hψ.mul_const (2 : ℂ)⁻¹
  have hInt' := (hInt.mul_const (Real.log Real.pi : ℂ)).mul_const (2 : ℂ)⁻¹
  constructor
  · simp_rw [hsplit]
    exact hψ'.sub hInt'
  simp_rw [hsplit]
  rw [integral_sub hψ' hInt']
  simp_rw [integral_mul_const]
  rw [weilLaplace_digamma_shift hc hs, h0, archFrequency]
  push_cast
  field_simp [Real.pi_ne_zero]

theorem weil_gamma_line {F : ℝ → ℝ} (hc : HasCompactSupport F) (hs : ContDiff ℝ ∞ F) :
    (2 / (2 * (Real.pi : ℂ))) *
      (∫ t, weilLaplace F (verticalPoint 2 t) * logDeriv Gammaℝ (verticalPoint 2 t)) =
        archFrequency F - ((F 0 * Real.log Real.pi : ℝ) : ℂ) :=
  (weil_gamma_line_with_integrability hc hs).2

#print axioms weil_gamma_line

end D02Weil
