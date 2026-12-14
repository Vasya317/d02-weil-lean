import D02Weil.WeilEstimates
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

set_option warningAsError true

open MeasureTheory Set
open scoped FourierTransform

namespace D02Weil

noncomputable def mellinTest (F : ℝ → ℝ) (y : ℝ) : ℂ :=
  (F (Real.log y) : ℂ) * Complex.exp (-(Real.log y : ℂ) / 2)

theorem mellinTest_transform (F : ℝ → ℝ) (s : ℂ) :
    mellin (mellinTest F) s = weilLaplace F s := by
  rw [mellin, ← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards with x
  rw [mellinTest, Real.log_exp,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_exp]
  calc
    _ = (F x : ℂ) * (Complex.exp (x : ℂ) * Complex.exp ((x : ℂ) * (s - 1)) *
        Complex.exp (-(x : ℂ) / 2)) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      ring

noncomputable def weilFourier (F : ℝ → ℝ) (t : ℝ) : ℂ :=
  weilLaplace F (1 / 2 + (t : ℂ) * Complex.I)

theorem weilFourier_eq_mathlib (F : ℝ → ℝ) (t : ℝ) :
    weilFourier F t = 𝓕 (fun x => (F x : ℂ)) (-t / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold weilFourier weilLaplace
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, mul_comm (Complex.exp _)]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

noncomputable def archLine (t : ℝ) : ℂ := 1 / 4 + (t : ℂ) * Complex.I / 2

noncomputable def archFrequency (F : ℝ → ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, weilFourier F t * Complex.digamma (archLine t)

noncomputable def archGauss (t x : ℝ) : ℂ :=
  (archKernel x : ℂ) * (1 - Complex.exp (Complex.I * ((-t * x : ℝ) : ℂ)))

theorem archLine_re_pos (t : ℝ) : 0 < (archLine t).re := by
  norm_num [archLine, Complex.div_re, Complex.mul_re]

private noncomputable def gaussDensity (s : ℂ) (y : ℝ) : ℂ :=
  ((y : ℂ)⁻¹ - (y : ℂ) ^ (-s)) / ((y : ℂ) - 1)

private theorem gaussDensity_difference (t x : ℝ) (hx : 0 < x) :
    (2 : ℝ) • (Real.exp (2 * x) •
      (gaussDensity (archLine t) (Real.exp (2 * x)) -
        gaussDensity (archLine 0) (Real.exp (2 * x)))) = archGauss t x := by
  have hlog : Complex.log (Real.exp (2 * x) : ℂ) = ((2 * x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  have hex : (Real.exp (2 * x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hden : (Real.exp (2 * x) : ℂ) - 1 =
      2 * (Real.exp x : ℂ) * (Real.sinh x : ℂ) := by
    have h : Real.exp (2 * x) - 1 = 2 * Real.exp x * Real.sinh x := by
      rw [Real.sinh_eq, Real.exp_neg, two_mul x, Real.exp_add]
      field_simp [Real.exp_ne_zero]
    exact_mod_cast h
  have hExp (y : ℝ) : (Real.exp (2 * x) : ℂ) ^ (-archLine y) =
      Complex.exp (-(x : ℂ) / 2) *
        Complex.exp (Complex.I * ((-y * x : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hex, hlog, ← Complex.exp_add]
    congr 1
    simp only [archLine, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
    ring
  have hExp0 : (Real.exp (2 * x) : ℂ) ^ (-archLine 0) =
      Complex.exp (-(x : ℂ) / 2) := by
    simpa only [neg_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      using hExp 0
  have hprod : (Real.exp (2 * x) : ℂ) * Complex.exp (-(x : ℂ) / 2) =
      (Real.exp x : ℂ) * Complex.exp ((x : ℂ) / 2) := by
    simp only [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    ring
  unfold gaussDensity archGauss archKernel
  simp only [Complex.real_smul, Complex.ofReal_ofNat, Complex.ofReal_div]
  rw [hExp t, hExp0, hden]
  rw [Complex.ofReal_exp (x / 2), Complex.ofReal_div, Complex.ofReal_ofNat]
  have hS : (Real.sinh x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hx).ne'
  calc
    _ = (2 * ((Real.exp (2 * x) : ℂ) * Complex.exp (-(x : ℂ) / 2))) *
        (1 - Complex.exp (Complex.I * ((-t * x : ℝ) : ℂ))) /
        (2 * (Real.exp x : ℂ) * (Real.sinh x : ℂ)) := by ring
    _ = _ := by
      rw [hprod]
      field_simp [hS, Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne']

theorem digamma_sub_at_quarter (t : ℝ) :
    Complex.digamma (archLine t) - Complex.digamma (archLine 0) =
      ∫ x in Ioi (0 : ℝ), archGauss t x := by
  have ht := Complex.digamma_add_eulerMascheroniConstant_eq_integral (archLine_re_pos t)
  have h0 := Complex.digamma_add_eulerMascheroniConstant_eq_integral (archLine_re_pos 0)
  have hst := Complex.integrableOn_inv_sub_cpow_neg_div_sub_one (archLine_re_pos t)
  have hs0 := Complex.integrableOn_inv_sub_cpow_neg_div_sub_one (archLine_re_pos 0)
  have hsplit : Complex.digamma (archLine t) - Complex.digamma (archLine 0) =
      ∫ y in Ioi (1 : ℝ), gaussDensity (archLine t) y - gaussDensity (archLine 0) y := by
    unfold gaussDensity
    rw [integral_sub hst hs0, ← ht, ← h0]
    ring
  rw [hsplit, ← Real.exp_zero, ← integral_comp_exp_Ioi]
  let hg (u : ℝ) := Real.exp u •
    (gaussDensity (archLine t) (Real.exp u) - gaussDensity (archLine 0) (Real.exp u))
  have hscale := integral_comp_mul_left_Ioi' hg 0 (by norm_num : 0 < (2 : ℝ))
  simp only [mul_zero] at hscale
  change (∫ x in Ioi (0 : ℝ), hg x) = (∫ x in Ioi (0 : ℝ), archGauss t x)
  rw [← hscale, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => gaussDensity_difference t x hx)

#print axioms mellinTest_transform
#print axioms weilFourier_eq_mathlib
#print axioms digamma_sub_at_quarter

end D02Weil
