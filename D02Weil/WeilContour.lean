import D02Weil.ConvolutionTransform
import D02Weil.WeilGammaLine
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.Rectangle
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Window

set_option warningAsError true

open Complex Filter MeasureTheory Set TauCeti TauCeti.LFunctions
open scoped ContDiff Interval Topology

namespace D02Weil

private noncomputable def contourIntegrand (F : ℝ → ℝ) (s : ℂ) : ℂ :=
  logDeriv completedRiemannZeta s * weilLaplace F s

private theorem contourIntegrand_reflect {F : ℝ → ℝ} (he : F.Even) (s : ℂ) :
    contourIntegrand F (1 - s) = -contourIntegrand F s := by
  rw [contourIntegrand, logDeriv_completedRiemannZeta_one_sub, weilLaplace_even_reflect he, neg_mul]
  rfl

private theorem contourIntegrand_residue {F : ℝ → ℝ} (hc : HasCompactSupport F)
    {z : ℂ} {n : ℤ} (h : meromorphicOrderAt completedRiemannZeta z = n) :
    Contour.residue (contourIntegrand F) z = (n : ℂ) * weilLaplace F z := by
  have hm := meromorphic_completedRiemannZeta z
  unfold contourIntegrand
  rw [Contour.residue_mul_of_neg_one_le hm.logDeriv
    (Contour.neg_one_le_meromorphicOrderAt_logDeriv hm) ((weilLaplace_differentiable hc).analyticAt z),
    Contour.residue_logDeriv_eq_meromorphicOrderAt hm h]

private noncomputable def contourPoles (T : ℝ) : Finset ℂ :=
  insert 0 (insert 1 (zetaZerosWithinHeight T))

private theorem contour_residue_sum {F : ℝ → ℝ} (hc : HasCompactSupport F) (T : ℝ) :
    ∑ z ∈ contourPoles T, Contour.residue (contourIntegrand F) z =
      (∑ z ∈ zetaZerosWithinHeight T, (zetaZeroMult z : ℂ) * weilLaplace F z) -
        weilLaplace F 0 - weilLaplace F 1 := by
  classical
  have hz : (0 : ℂ) ∉ insert 1 (zetaZerosWithinHeight T) := by simp [zetaZeroMult_zero]
  have ho : (1 : ℂ) ∉ zetaZerosWithinHeight T := by simp [zetaZeroMult_one]
  rw [contourPoles, Finset.sum_insert hz, Finset.sum_insert ho,
    contourIntegrand_residue hc meromorphicOrderAt_completedRiemannZeta_zero,
    contourIntegrand_residue hc meromorphicOrderAt_completedRiemannZeta_one]
  have hsum : ∑ z ∈ zetaZerosWithinHeight T, Contour.residue (contourIntegrand F) z =
      ∑ z ∈ zetaZerosWithinHeight T, (zetaZeroMult z : ℂ) * weilLaplace F z := by
    apply Finset.sum_congr rfl
    intro z hz
    have hm := (mem_zetaZerosWithinHeight.mp hz).1
    have h0 : z ≠ 0 := by rintro rfl; exact hm zetaZeroMult_zero
    have h1 : z ≠ 1 := by rintro rfl; exact hm zetaZeroMult_one
    simpa only [Int.cast_natCast] using contourIntegrand_residue hc
      (meromorphicOrderAt_completedRiemannZeta_eq_zetaZeroMult h0 h1)
  rw [hsum]
  push_cast
  ring

private theorem analyticAt_contourIntegrand_of_not_mem {F : ℝ → ℝ} (hc : HasCompactSupport F)
    {T : ℝ} {z : ℂ} (ht : |z.im| ≤ T) (hz : z ∉ contourPoles T) :
    AnalyticAt ℂ (contourIntegrand F) z := by
  classical
  simp only [contourPoles, Finset.mem_insert, not_or] at hz
  have hΛ : completedRiemannZeta z ≠ 0 := by
    intro hΛ
    have hm : zetaZeroMult z ≠ 0 :=
      zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr (by
        rw [zetaEntireCompletion_eq_mul hz.1 hz.2.1, hΛ, mul_zero])
    exact hz.2.2 (mem_zetaZerosWithinHeight.mpr ⟨hm, ht⟩)
  exact ((analyticAt_completedRiemannZeta hz.1 hz.2.1).logDeriv hΛ).mul
    ((weilLaplace_differentiable hc).analyticAt z)

private theorem contourPoles_mem_open_rectangle {T : ℝ} (hT : 0 < T)
    (hζ : ∀ c ∈ Icc (-1 : ℝ) 2, riemannZeta (verticalPoint c T) ≠ 0 ∧
        riemannZeta (verticalPoint c (-T)) ≠ 0) :
    ∀ z ∈ contourPoles T, z ∈ Ioo (-1 : ℝ) 2 ×ℂ Ioo (-T) T := by
  classical
  intro z hz
  simp only [contourPoles, Finset.mem_insert] at hz
  rcases hz with rfl | rfl | hz
  · simp [mem_reProdIm, hT]
  · simp [mem_reProdIm, hT]
  obtain ⟨hm, ht⟩ := mem_zetaZerosWithinHeight.mp hz
  have hr := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
  have hrect : z.re ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hne := hζ z.re hrect
  have hroot := (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp hm).1
  have hnot (t : ℝ) (hnt : riemannZeta (verticalPoint z.re t) ≠ 0) : z.im ≠ t := by
    intro he
    apply hnt
    rwa [show verticalPoint z.re t = z from Complex.ext (by simp) (by simp [he])]
  exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
    ⟨lt_of_le_of_ne (abs_le.mp ht).1 (Ne.symm (hnot (-T) hne.2)),
      lt_of_le_of_ne (abs_le.mp ht).2 (hnot T hne.1)⟩⟩

open scoped Interval in
private theorem contour_at_height {F : ℝ → ℝ} (hc : HasCompactSupport F) (he : F.Even)
    {T : ℝ} (hT : 0 < T)
    (hζ : ∀ c ∈ Icc (-1 : ℝ) 2, riemannZeta (verticalPoint c T) ≠ 0 ∧
        riemannZeta (verticalPoint c (-T)) ≠ 0) :
    2 * (∫ t in (-T)..T, contourIntegrand F (verticalPoint 2 t)) =
      ((∫ c in (-1 : ℝ)..2, contourIntegrand F (verticalPoint c T)) -
        (∫ c in (-1 : ℝ)..2, contourIntegrand F (verticalPoint c (-T)))) / Complex.I +
      2 * (Real.pi : ℂ) *
        ((∑ z ∈ zetaZerosWithinHeight T, (zetaZeroMult z : ℂ) * weilLaplace F z) -
          weilLaplace F 0 - weilLaplace F 1) := by
  have hrect := Contour.intervalIntegral_vertical_eq_uShaped_add_two_pi_mul_sum_residue
    (by norm_num : (-1 : ℝ) ≤ 2) (by linarith : -T ≤ T) (f := contourIntegrand F)
    (contourPoles_mem_open_rectangle hT hζ)
    (fun z hz => (analyticAt_contourIntegrand_of_not_mem hc (abs_le.mpr hz.1.2) hz.2).continuousAt.continuousWithinAt)
    (fun z hz => (analyticAt_contourIntegrand_of_not_mem hc (abs_le.mpr ⟨hz.1.2.1.le, hz.1.2.2.le⟩)
      hz.2).differentiableAt.differentiableWithinAt)
  have hreflect (t : ℝ) : contourIntegrand F (verticalPoint (-1) t) =
      -contourIntegrand F (verticalPoint 2 (-t)) := by
    rw [← contourIntegrand_reflect he]
    congr 1
    unfold verticalPoint
    push_cast
    ring
  change (∫ t in (-T)..T, contourIntegrand F (verticalPoint 2 t)) =
    (∫ t in (-T)..T, contourIntegrand F (verticalPoint (-1) t)) +
      ((∫ c in (-1 : ℝ)..2, contourIntegrand F (verticalPoint c T)) -
        (∫ c in (-1 : ℝ)..2, contourIntegrand F (verticalPoint c (-T)))) / Complex.I +
      2 * (Real.pi : ℂ) * ∑ z ∈ contourPoles T, Contour.residue (contourIntegrand F) z at hrect
  simp_rw [hreflect] at hrect
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg (f := fun t => contourIntegrand F (verticalPoint 2 t)), neg_neg,
    contour_residue_sum hc] at hrect
  linear_combination hrect

private theorem contour_zero_window_limit {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) :
    Tendsto (fun T : ℝ => ∑ z ∈ zetaZerosWithinHeight T,
      (zetaZeroMult z : ℂ) * weilLaplace F z) atTop
      (𝓝 (∑' z : ℂ, (zetaZeroMult z : ℂ) * weilLaplace F z)) := by
  let g (z : ℂ) := (zetaZeroMult z : ℂ) * weilLaplace F z
  let W (T : ℝ) : Set ℂ := ↑(zetaZerosWithinHeight T)
  have hg : Summable g := zetaZeroMult_weilLaplace_summable hs hc
  have hlim := hg.hasSum.tendsto_finsum_mem (s := W)
    (fun T T' h z hz => mem_zetaZerosWithinHeight.mpr
      ⟨(mem_zetaZerosWithinHeight.mp hz).1, (mem_zetaZerosWithinHeight.mp hz).2.trans h⟩)
    (fun T => (zetaZerosWithinHeight T).finite_toSet.inter_of_left _)
    (fun z hz => by
      have hzm : zetaZeroMult z ≠ 0 := fun h => hz (by simp [g, h])
      exact mem_iUnion.mpr ⟨|z.im|, mem_zetaZerosWithinHeight.mpr ⟨hzm, le_rfl⟩⟩)
  refine hlim.congr fun T => ?_
  exact finsum_mem_coe_finset g (zetaZerosWithinHeight T)

private theorem contour_right_line_split (F : ℝ → ℝ) (t : ℝ) :
    contourIntegrand F (verticalPoint 2 t) =
      weilLaplace F (verticalPoint 2 t) * logDeriv Gammaℝ (verticalPoint 2 t) -
      weilLaplace F (verticalPoint 2 t) * (-logDeriv riemannZeta (verticalPoint 2 t)) := by
  let s := verticalPoint 2 t
  have hre : s.re = 2 := verticalPoint_re _ _
  have h0 : s ≠ 0 := by intro h; rw [h] at hre; norm_num at hre
  have h1 : s ≠ 1 := by intro h; rw [h] at hre; norm_num at hre
  have hζ := riemannZeta_ne_zero_of_one_le_re (show 1 ≤ s.re by rw [hre]; norm_num)
  change contourIntegrand F s = _
  rw [contourIntegrand]
  change logDeriv completedRiemannZeta s * weilLaplace F s =
    weilLaplace F s * logDeriv Gammaℝ s - weilLaplace F s * (-logDeriv riemannZeta s)
  rw [logDeriv_riemannZeta_eq_completedRiemannZeta_sub_Gammaℝ h0 h1 hζ]
  ring

private theorem contour_horizontal_integral_bound {F : ℝ → ℝ} (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) :
    ∃ B > (0 : ℝ), ∀ N ≥ (2 : ℝ), ∃ T ∈ Icc N (N + 1),
      (∀ c ∈ Icc (-1 : ℝ) 2, riemannZeta (verticalPoint c T) ≠ 0 ∧
        riemannZeta (verticalPoint c (-T)) ≠ 0) ∧
      ∀ t : ℝ, |t| = T → ‖∫ c in (-1 : ℝ)..2, contourIntegrand F (verticalPoint c t)‖ ≤ B / (1 + T) := by
  obtain ⟨B, hB⟩ := riemannZeta_safe_height
  obtain ⟨G, hG, hΓ⟩ := gamma_logDeriv_horizontal_bound
  obtain ⟨C, hC, hΦ⟩ := weilLaplace_strip_decay hs hc (-1) 2 3
  refine ⟨3 * ((|B| + G) * C), by positivity, fun N hN => ?_⟩
  obtain ⟨T, hT, hsafe⟩ := hB N hN
  have hT2 : 2 ≤ T := hN.trans hT.1
  have hpt (c t : ℝ) (hc : c ∈ Icc (-1 : ℝ) 2) (ht : |t| = T) :
      riemannZeta (verticalPoint c t) ≠ 0 ∧
        ‖logDeriv riemannZeta (verticalPoint c t)‖ ≤ |B| * (1 + T) ^ 2 := by
    have hmem : verticalPoint c t ∈ ({(c : ℂ) + (T : ℂ) * I, (c : ℂ) - (T : ℂ) * I} : Set ℂ) := by
      rcases eq_or_ne t T with rfl | hne
      · simp [verticalPoint]
      · have : t = -T := by
          by_cases h : 0 ≤ t
          · exact (hne (by simpa [abs_of_nonneg h] using ht)).elim
          · rwa [abs_of_neg (lt_of_not_ge h), neg_eq_iff_eq_neg] at ht
        simp [verticalPoint, this, sub_eq_add_neg]
    obtain ⟨hz, hζ⟩ := hsafe c hc.1 hc.2 _ hmem
    refine ⟨hz, hζ.trans ?_⟩
    have hlog0 := Real.log_nonneg (show 1 ≤ N + 2 by linarith)
    have hlog := Real.log_le_sub_one_of_pos (show 0 < N + 2 by linarith)
    exact (mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 (by linarith [hT.1]) 2) (abs_nonneg _))
  refine ⟨T, hT, fun c hc => ⟨(hpt c T hc (abs_of_nonneg (by linarith))).1,
    (hpt c (-T) hc (by rw [abs_neg, abs_of_nonneg (by linarith)])).1⟩, fun t ht => ?_⟩
  have hnorm (c : ℝ) (hc : c ∈ Icc (-1 : ℝ) 2) :
      ‖contourIntegrand F (verticalPoint c t)‖ ≤ (|B| + G) * C / (1 + T) := by
    let z := verticalPoint c t
    have him : |z.im| = T := by simpa [z] using ht
    have h0 : z ≠ 0 := by intro h; rw [h] at him; simp at him; linarith
    have h1 : z ≠ 1 := by intro h; rw [h] at him; simp at him; linarith
    obtain ⟨hζ0, hζ⟩ := hpt c t hc ht
    have hg := hΓ z (by simpa [z] using hc) (by rw [him]; linarith)
    have hf := hΦ z (by simpa [z] using hc)
    rw [him] at hg hf
    have hsplit : logDeriv completedRiemannZeta z = logDeriv riemannZeta z + logDeriv Gammaℝ z := by
      rw [logDeriv_riemannZeta_eq_completedRiemannZeta_sub_Gammaℝ h0 h1 hζ0, sub_add_cancel]
    have hcomp : ‖logDeriv completedRiemannZeta z‖ ≤ (|B| + G) * (1 + T) ^ 2 := by
      rw [hsplit]
      apply (norm_add_le _ _).trans
      have hlin : 1 + T ≤ (1 + T) ^ 2 := by nlinarith [sq_nonneg T]
      calc
        _ ≤ |B| * (1 + T) ^ 2 + G * (1 + T) := add_le_add hζ hg
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hlin hG.le]
    apply (le_div_iff₀ (by linarith)).mpr
    change ‖logDeriv completedRiemannZeta z * weilLaplace F z‖ * (1 + T) ≤ _
    rw [norm_mul]
    calc
      _ ≤ ((|B| + G) * (1 + T) ^ 2) * ‖weilLaplace F z‖ * (1 + T) := by gcongr
      _ = (|B| + G) * ((1 + T) ^ 3 * ‖weilLaplace F z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
  have hseg := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun c => contourIntegrand F (verticalPoint c t)) (a := -1) (b := 2)
      (fun c hc => hnorm c (Ioc_subset_Icc_self (by
        simpa only [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] using hc)))
  refine hseg.trans_eq ?_
  rw [show |(2 : ℝ) - -1| = 3 by norm_num]
  ring

/-- The explicit formula in the normalization of D02, with zeros counted with multiplicity. -/
theorem weil_explicit_formula {F : ℝ → ℝ} (hc : HasCompactSupport F) (hs : ContDiff ℝ ∞ F)
    (he : F.Even) :
    (∑' z : ℂ, (zetaZeroMult z : ℂ) * weilLaplace F z) =
      weilLaplace F 0 + weilLaplace F 1 - ((∑' m, primeTerm F m : ℝ) : ℂ) -
        ((F 0 * Real.log Real.pi : ℝ) : ℂ) + archFrequency F := by
  have hΓ := weil_gamma_line_with_integrability hc hs
  have hζ := weil_prime_line_with_integrability hc hs he (show (1 : ℝ) < 2 by norm_num)
  have hright : Integrable (fun t => contourIntegrand F (verticalPoint 2 t)) := by
    simp_rw [contour_right_line_split]
    exact hΓ.1.sub hζ.1
  obtain ⟨B, hB, hheights⟩ := contour_horizontal_integral_bound hc hs
  have hn (n : ℕ) : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  choose T hT hsafe hbound using fun n : ℕ => hheights ((n : ℝ) + 2) (hn n)
  have htop : Tendsto T atTop atTop := by
    apply tendsto_atTop_mono (fun n => (hT n).1)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlimitBound : Tendsto (fun n => B / (1 + T n)) atTop (𝓝 0) := by
    have htop' := tendsto_atTop_add_const_left _ 1 htop
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp htop').const_mul B
  have hhor (sgn : ℝ) (hsgn : |sgn| = 1) :
      Tendsto (fun n => ∫ c in (-1 : ℝ)..2, contourIntegrand F (verticalPoint c (sgn * T n)))
        atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlimitBound
    filter_upwards with n
    refine hbound n _ ?_
    rw [abs_mul, hsgn, one_mul, abs_of_nonneg (by linarith [(hT n).1, Nat.cast_nonneg (α := ℝ) n])]
  have htopEdge := hhor 1 (by norm_num)
  have hbottomEdge := hhor (-1) (by norm_num)
  simp only [one_mul] at htopEdge
  simp only [neg_mul, one_mul] at hbottomEdge
  have hhorLimit := (htopEdge.sub hbottomEdge).div_const Complex.I
  have hvert := (intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).comp htop
  have hzlim := (contour_zero_window_limit hc hs).comp htop
  have hsumLimit := ((hzlim.sub_const (weilLaplace F 0)).sub_const (weilLaplace F 1)).const_mul
    (2 * (Real.pi : ℂ))
  have hcompare := tendsto_nhds_unique ((hvert.const_mul (2 : ℂ)).congr (fun n =>
    contour_at_height hc he (by linarith [(hT n).1, Nat.cast_nonneg (α := ℝ) n]) (hsafe n)))
    (hhorLimit.add hsumLimit)
  simp only [sub_zero, zero_div, zero_add] at hcompare
  have hnormalize := congrArg (fun z : ℂ => z / (2 * (Real.pi : ℂ))) hcompare
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  change 2 * (∫ t, contourIntegrand F (verticalPoint 2 t)) / (2 * (Real.pi : ℂ)) = _ at hnormalize
  rw [mul_div_cancel_left₀ _ hpi, mul_div_right_comm] at hnormalize
  simp_rw [contour_right_line_split] at hnormalize
  rw [integral_sub hΓ.1 hζ.1, mul_sub, hΓ.2, hζ.2] at hnormalize
  linear_combination -hnormalize

#print axioms weil_explicit_formula

end D02Weil
