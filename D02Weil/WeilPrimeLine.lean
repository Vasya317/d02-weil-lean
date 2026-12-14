import D02Weil.Archimedean
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Dirichlet

set_option warningAsError true

open MeasureTheory ArithmeticFunction
open scoped ContDiff

namespace D02Weil

noncomputable def verticalPoint (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * Complex.I

noncomputable def verticalWeight (F : ℝ → ℝ) (c x : ℝ) : ℝ :=
  F x * Real.exp ((c - 1 / 2) * x)

theorem verticalWeight_compact {F : ℝ → ℝ} (hc : HasCompactSupport F) (c : ℝ) :
    HasCompactSupport (verticalWeight F c) := hc.mul_right

theorem verticalWeight_smooth {F : ℝ → ℝ} (hs : ContDiff ℝ ∞ F) (c : ℝ) :
    ContDiff ℝ ∞ (verticalWeight F c) := hs.mul (by fun_prop)

theorem weilLaplace_vertical (F : ℝ → ℝ) (c t : ℝ) :
    weilLaplace F (verticalPoint c t) = weilFourier (verticalWeight F c) t := by
  unfold weilLaplace weilFourier verticalPoint verticalWeight
  apply integral_congr_ae
  filter_upwards with x
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private noncomputable def mangoldtC (m : ℕ) : ℂ := (vonMangoldt m : ℂ)

private theorem mangoldt_term_vertical (c t : ℝ) (m : ℕ) :
    LSeries.term mangoldtC (verticalPoint c t) m =
      LSeries.term mangoldtC (c : ℂ) m * Complex.exp (Complex.I * ((-t * Real.log m : ℝ) : ℂ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [LSeries.term_def₀ (by simp [mangoldtC]), LSeries.term_def₀ (by simp [mangoldtC]),
    Complex.cpow_def_of_ne_zero hmC, Complex.cpow_def_of_ne_zero hmC, mul_assoc, ← Complex.exp_add,
    ← Complex.natCast_log]
  push_cast
  congr 2
  unfold verticalPoint
  ring

private theorem mangoldt_term_real_eval (F : ℝ → ℝ) (c : ℝ) (m : ℕ) :
    LSeries.term mangoldtC (c : ℂ) m * (verticalWeight F c (Real.log m) : ℂ) =
      ((if 2 ≤ m then vonMangoldt m / Real.sqrt (m : ℝ) * F (Real.log m) else 0 : ℝ) : ℂ) := by
  by_cases hm : 2 ≤ m
  · have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [ite_eq_left hm, LSeries.term_def₀ (by simp [mangoldtC]),
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ← Complex.natCast_log]
    have hroot : Real.sqrt (m : ℝ) = Real.exp (Real.log m / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hmR, div_eq_mul_inv]
      congr 1
      ring
    unfold verticalWeight mangoldtC
    rw [hroot]
    push_cast
    have hexp : Complex.exp (Complex.log (m : ℂ) * -(c : ℂ)) *
        Complex.exp (((c : ℂ) - 1 / 2) * Complex.log (m : ℂ)) =
          (Complex.exp (Complex.log (m : ℂ) / 2))⁻¹ := by
      rw [← Complex.exp_add, ← Complex.exp_neg]
      congr 1
      ring
    calc
      _ = (vonMangoldt m : ℂ) * (Complex.exp (Complex.log (m : ℂ) * -(c : ℂ)) *
          Complex.exp (((c : ℂ) - 1 / 2) * Complex.log (m : ℂ))) * (F (Real.log m) : ℂ) := by ring
      _ = _ := by rw [hexp]; simp only [div_eq_mul_inv]
  · have hsmall : m = 0 ∨ m = 1 := by omega
    rcases hsmall with rfl | rfl <;> simp [mangoldtC]

theorem weil_prime_line_with_integrability {F : ℝ → ℝ} (hc : HasCompactSupport F) (hs : ContDiff ℝ ∞ F)
    (he : F.Even) {c : ℝ} (hline : 1 < c) :
    Integrable (fun t => weilLaplace F (verticalPoint c t) *
        (-logDeriv riemannZeta (verticalPoint c t))) ∧ (2 / (2 * (Real.pi : ℂ))) *
      (∫ t : ℝ, weilLaplace F (verticalPoint c t) *
        (-logDeriv riemannZeta (verticalPoint c t))) = ((∑' m, primeTerm F m : ℝ) : ℂ) := by
  let G := verticalWeight F c
  have hGc := verticalWeight_compact hc c
  have hGs := verticalWeight_smooth hs c
  let term (m : ℕ) (t : ℝ) :=
    weilLaplace F (verticalPoint c t) * LSeries.term mangoldtC (verticalPoint c t) m
  have ht (m : ℕ) (t : ℝ) : term m t =
      LSeries.term mangoldtC (c : ℂ) m *
        (weilFourier G t * Complex.exp (Complex.I * ((-t * Real.log m : ℝ) : ℂ))) := by
    dsimp only [term, G]
    rw [weilLaplace_vertical, mangoldt_term_vertical]
    ring
  have hInt (m : ℕ) : Integrable (term m) := by
    change Integrable (fun t => term m t)
    simp_rw [ht]
    exact (weilFourier_mul_phase_integrable hGc hGs (Real.log m)).const_mul _
  have hSum : Summable (fun m => ∫ t : ℝ, ‖term m t‖) := by
    have hsNorm : Summable (fun m => ‖LSeries.term mangoldtC (c : ℂ) m‖) :=
      (LSeriesSummable_vonMangoldt (show 1 < (c : ℂ).re from hline)).norm
    simp_rw [ht, Complex.norm_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one,
      integral_const_mul]
    exact hsNorm.mul_right _
  have hseries (t : ℝ) : -logDeriv riemannZeta (verticalPoint c t) =
      ∑' m, LSeries.term mangoldtC (verticalPoint c t) m := by
    have h : 1 < (verticalPoint c t).re := by simpa [verticalPoint, Complex.mul_re] using hline
    rw [logDeriv_apply, ← neg_div, ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div h]
    rfl
  have hfactor (t : ℝ) : weilLaplace F (verticalPoint c t) *
      (-logDeriv riemannZeta (verticalPoint c t)) = ∑' m, term m t := by
    rw [hseries, ← tsum_mul_left]
  constructor
  · have hnorm (m : ℕ) (t : ℝ) :
        ‖term m t‖ = ‖LSeries.term mangoldtC (c : ℂ) m‖ * ‖weilFourier G t‖ := by
      simp only [ht, Complex.norm_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
        Real.exp_zero, mul_one]
    have hsNorm : Summable (fun m => ‖LSeries.term mangoldtC (c : ℂ) m‖) :=
      (LSeriesSummable_vonMangoldt (show 1 < (c : ℂ).re from hline)).norm
    simp_rw [hfactor]
    apply ((weilFourier_integrable hGc hGs).norm.const_mul
      (∑' m, ‖LSeries.term mangoldtC (c : ℂ) m‖)).mono'
    · exact AEStronglyMeasurable.tsum (fun m => (hInt m).aestronglyMeasurable)
    · filter_upwards with t
      have hsum : Summable (fun m => ‖term m t‖) := by simpa only [hnorm] using hsNorm.mul_right _
      simpa only [hnorm, tsum_mul_right] using norm_tsum_le_tsum_norm hsum
  simp_rw [hfactor, ← integral_tsum_of_summable_integral_norm hInt hSum, ← tsum_mul_left]
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro m
  simp_rw [ht, integral_const_mul]
  rw [weilFourier_phase_integral (F := G) hGc hGs (Real.log m)]
  have heval := mangoldt_term_real_eval F c m
  calc
    _ = 2 * (LSeries.term mangoldtC (c : ℂ) m * (G (Real.log m) : ℂ)) := by
      field_simp [Real.pi_ne_zero]
    _ = _ := by
      rw [heval]
      by_cases hm : 2 ≤ m
      · simp only [primeTerm, ite_eq_left hm, he (Real.log m)]
        push_cast
        ring
      · simp [primeTerm, hm]

theorem weil_prime_line {F : ℝ → ℝ} (hc : HasCompactSupport F) (hs : ContDiff ℝ ∞ F)
    (he : F.Even) {c : ℝ} (hline : 1 < c) :
    (2 / (2 * (Real.pi : ℂ))) *
      (∫ t : ℝ, weilLaplace F (verticalPoint c t) *
        (-logDeriv riemannZeta (verticalPoint c t))) = ((∑' m, primeTerm F m : ℝ) : ℂ) :=
  (weil_prime_line_with_integrability hc hs he hline).2

#print axioms weilLaplace_vertical
#print axioms weil_prime_line

end D02Weil
