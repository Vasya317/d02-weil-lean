import D02Weil.WeilZeros
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.NumberTheory.LSeries.HurwitzZeta.Growth

set_option warningAsError true

open Complex Metric Set TauCeti.LFunctions

namespace D02Weil

noncomputable def zetaZeroCount (T : ℝ) : ℕ :=
  ∑ z ∈ zetaZerosWithinHeight T, zetaZeroMult z

private theorem zeroCount_le_disc (T : ℝ) :
    (zetaZeroCount T : ℤ) ≤ ∑ᶠ z, MeromorphicOn.divisor zetaEntireCompletion (closedBall 0 (T + 1)) z := by
  let D := MeromorphicOn.divisor zetaEntireCompletion (closedBall 0 (T + 1))
  have hf : AnalyticOnNhd ℂ zetaEntireCompletion (closedBall 0 (T + 1)) :=
    fun z _ => differentiable_zetaEntireCompletion.analyticAt z
  have hD := D.finiteSupport (isCompact_closedBall _ _)
  have hlocal (z : ℂ) (hz : z ∈ zetaZerosWithinHeight T) : D z = (zetaZeroMult z : ℤ) := by
    obtain ⟨hm, hT⟩ := mem_zetaZerosWithinHeight.mp hz
    have hstrip := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
    have hzball : z ∈ closedBall (0 : ℂ) (T + 1) := by
      rw [mem_closedBall, dist_zero_right]
      have hre : |z.re| ≤ 1 := by rw [abs_of_pos hstrip.1]; exact hstrip.2.le
      exact (norm_le_abs_re_add_abs_im z).trans (by linarith)
    rw [zetaZeroMult_eq_analyticOrderNatAt]
    exact hf.meromorphicOn.divisor_eq_analyticOrderNatAt (hf z hzball) hzball
  have hsub : zetaZerosWithinHeight T ⊆ hD.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset]
    exact Function.mem_support.mpr (by
      rw [hlocal z hz]
      exact_mod_cast (mem_zetaZerosWithinHeight.mp hz).1)
  change (zetaZeroCount T : ℤ) ≤ ∑ᶠ z, D z
  rw [finsum_eq_sum_of_support_subset D (s := hD.toFinset)
    (fun z hz => by simpa only [Finset.mem_coe, Set.Finite.mem_toFinset] using hz)]
  unfold zetaZeroCount
  push_cast
  calc
    _ = ∑ z ∈ zetaZerosWithinHeight T, D z :=
      Finset.sum_congr rfl fun z hz => (hlocal z hz).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z)

theorem zetaZeroCount_growth :
    ∃ C > (0 : ℝ), ∀ T ≥ 1, (zetaZeroCount T : ℝ) ≤ C * T * Real.log (T + 2) := by
  obtain ⟨C, hC, hΛ⟩ := HurwitzZeta.exists_norm_completedHurwitzZetaEven₀_le_exp_mul_log 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(5 + 10 * C) / Real.log 2, by positivity, ?_⟩
  intro T hT
  let q := T * Real.log (T + 2)
  let R := 2 * (T + 1)
  have hl0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hlT : Real.log (T + 2) ≤ q := by
    simpa only [one_mul, q] using mul_le_mul_of_nonneg_right hT hl0
  have hq : 0 ≤ q := hl0.trans hlT
  have hqlog : Real.log 2 ≤ q := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ T + 2 by linarith)
    exact hl.trans hlT
  have hball : AnalyticOnNhd ℂ zetaEntireCompletion (closedBall 0 R) :=
    fun z _ => differentiable_zetaEntireCompletion.analyticAt z
  have hnorm (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) :
      ‖zetaEntireCompletion z‖ ≤ Real.exp ((5 + 10 * C) * q) * ‖zetaEntireCompletion 0‖ := by
    have hzR : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
    have hR : R ≤ 4 * T := by dsimp [R]; linarith
    have hsmall : 1 + ‖z‖ ≤ (T + 2) ^ 2 := by rw [hzR]; nlinarith
    have hsmall' : 2 + ‖z‖ ≤ (T + 2) ^ 2 := by rw [hzR]; nlinarith
    have hplog : Real.log (1 + ‖z‖) ≤ 2 * Real.log (T + 2) := by
      have h := Real.log_le_log (by positivity : 0 < 1 + ‖z‖) hsmall
      rwa [Real.log_pow] at h
    have hzlog : Real.log (2 + ‖z‖) ≤ 2 * Real.log (T + 2) := by
      have h := Real.log_le_log (by positivity : 0 < 2 + ‖z‖) hsmall'
      rwa [Real.log_pow] at h
    have hpoly : ‖z * (z - 1)‖ ≤ Real.exp (4 * q) := by
      rw [norm_mul]
      have h1 : ‖z - 1‖ ≤ 1 + ‖z‖ := (norm_sub_le _ _).trans_eq (by simp [add_comm])
      calc
        _ ≤ (1 + ‖z‖) ^ 2 := by
          rw [pow_two]
          exact mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
        _ = Real.exp (2 * Real.log (1 + ‖z‖)) := by
          rw [two_mul, Real.exp_add, Real.exp_log (by positivity), pow_two]
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have hcomp : ‖completedRiemannZeta₀ z‖ ≤ Real.exp (10 * C * q) := by
      apply (hΛ z).trans
      apply Real.exp_le_exp.mpr
      dsimp [q]
      have hz1 : 1 + ‖z‖ ≤ 5 * T := by rw [hzR]; linarith
      have h := mul_le_mul hz1 hzlog (Real.log_nonneg (by linarith [norm_nonneg z]))
        (by positivity : 0 ≤ 5 * T)
      calc
        _ = C * ((1 + ‖z‖) * Real.log (2 + ‖z‖)) := by ring
        _ ≤ C * (5 * T * (2 * Real.log (T + 2))) := mul_le_mul_of_nonneg_left h hC.le
        _ = _ := by ring
    have hprod : ‖z * (z - 1) * completedRiemannZeta₀ z‖ ≤ Real.exp ((4 + 10 * C) * q) := by
      rw [norm_mul, add_mul, Real.exp_add]
      exact mul_le_mul hpoly hcomp (norm_nonneg _) (Real.exp_pos _).le
    rw [zetaEntireCompletion_zero, norm_one, mul_one, zetaEntireCompletion_def]
    calc
      _ ≤ Real.exp ((4 + 10 * C) * q) + 1 := (norm_add_le _ _).trans (by simpa using hprod)
      _ ≤ 2 * Real.exp ((4 + 10 * C) * q) := by
        have he := Real.one_le_exp (show 0 ≤ (4 + 10 * C) * q by positivity)
        linarith
      _ = Real.exp (Real.log 2 + (4 + 10 * C) * q) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hJ := hball.sum_divisor_le_log_div_log (r := T + 1) (by linarith)
    (by dsimp [R]; linarith) (by simp) hnorm
  have hRatio : R / (T + 1) = 2 := by dsimp [R]; field_simp
  rw [Real.log_exp, hRatio] at hJ
  have hcount := zeroCount_le_disc T
  have hcount' : (zetaZeroCount T : ℝ) ≤
      ((∑ᶠ z, MeromorphicOn.divisor zetaEntireCompletion (closedBall 0 (T + 1)) z : ℤ) : ℝ) := by
    exact_mod_cast hcount
  exact (hcount'.trans hJ).trans_eq (by dsimp [q]; ring)

#print axioms zetaZeroCount_growth

end D02Weil
