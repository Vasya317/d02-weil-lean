import D02Weil.ConvolutionBumps

set_option warningAsError true

open MeasureTheory Set
open scoped ContDiff

namespace D02Weil

noncomputable def minorAnnulusLeft : ℝ := lambda / 2 - 3 * radius / 2
noncomputable def minorAnnulusRight : ℝ := lambda + 3 * radius / 2

theorem minorAnnulus_pos : 0 < minorAnnulusLeft := by
  unfold minorAnnulusLeft radius
  linarith [lambda_pos]

theorem minorAnnulus_ordered : minorAnnulusLeft ≤ minorAnnulusRight := by
  unfold minorAnnulusLeft minorAnnulusRight radius
  linarith [lambda_pos]

noncomputable def minorKernelSup : ℝ :=
  sSup (archKernel '' Icc minorAnnulusLeft minorAnnulusRight)

theorem minorKernelSup_attained :
    ∃ r ∈ Icc minorAnnulusLeft minorAnnulusRight, 0 ≤ minorKernelSup ∧
      archKernel r = minorKernelSup ∧
      ∀ x ∈ Icc minorAnnulusLeft minorAnnulusRight, archKernel x ≤ minorKernelSup := by
  obtain ⟨r, hr, h0, hmax⟩ := annulus_kernel_max minorAnnulus_pos minorAnnulus_ordered
  have hg : IsGreatest (archKernel '' Icc minorAnnulusLeft minorAnnulusRight) (archKernel r) := by
    refine ⟨⟨r, hr, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmax x hx
  have heq : minorKernelSup = archKernel r := hg.csSup_eq
  exact ⟨r, hr, heq ▸ h0, heq.symm, fun x hx => heq ▸ hmax x hx⟩

noncomputable def remainderCoefficient (η : ℝ → ℝ) : ℝ :=
  4 * testL1 η ^ 2 * (2 * Real.exp (minorAnnulusRight / 2) + minorKernelSup)

noncomputable def explicitRemainder (F : ℝ → ℝ) : ℂ :=
  weilLaplace F 0 + weilLaplace F 1 + archFrequency F

theorem bumpProfile_zero_outside {η : ℝ → ℝ} (hη : tsupport η ⊆ Ioo (-1 : ℝ) 1)
    (hc : HasCompactSupport η) {e x : ℝ} (he : 0 < e) (hx : 2 * e ≤ |x|) :
    bumpProfile η e x = 0 := by
  by_contra h
  have hi := bumpProfile_support hη hc he (subset_closure (Function.mem_support.mpr h))
  exact hx.not_gt (abs_lt.mpr hi)

theorem minor_remainder_bound {η : ℝ → ℝ} (hc : HasCompactSupport η) (hs : ContDiff ℝ ∞ η)
    (hEven : η.Even) (hSupport : tsupport η ⊆ Ioo (-1 : ℝ) 1)
    {n i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n)
    {e : ℝ} (he : 0 < e) (hwidth : 2 * e < radius / 2) :
    ‖explicitRemainder (pairBump (bumpProfile η e) n i j)‖ ≤ remainderCoefficient η * e ^ 2 := by
  let F := pairBump (bumpProfile η e) n i j
  have hcF : HasCompactSupport F := pairBump_compact (bumpProfile_compact hc he) n i j
  have hsF : ContDiff ℝ ∞ F := pairBump_smooth (bumpProfile_smooth hc hs he) n i j
  have heF : F.Even := pairBump_even (bumpProfile_even hEven e) n i j
  have hAnn (x : ℝ) (hx : F x ≠ 0) : |x| ∈ Icc minorAnnulusLeft minorAnnulusRight := by
    obtain ⟨hl, hr⟩ := pairBump_fixed_annulus hi hin hj hjn
      (fun _ hx => bumpProfile_zero_outside hSupport hc he hx) hwidth hx
    exact ⟨hl.le, hr.le⟩
  have hI : Integrable F := hsF.continuous.integrable_of_hasCompactSupport hcF
  obtain ⟨r, hr, hK0, hrK, hmax⟩ := minorKernelSup_attained
  have harch := archFrequency_le_annulus hcF hsF heF minorAnnulus_pos hr
    (fun x hx => (hmax x hx).trans_eq hrK.symm) hAnn
  rw [hrK] at harch
  have hF0 : 0 ≤ testL1 F := integral_nonneg (fun _ => norm_nonneg _)
  have harch' : ‖archFrequency F‖ ≤ minorKernelSup * testL1 F :=
    harch.trans (by nlinarith [mul_nonneg hK0 hF0])
  have hends := weilLaplace_endpoints_bound hI (M := minorAnnulusRight) (fun x hx => (hAnn x hx).2)
  have hL1 := pairBump_profile_l1 (hs.continuous.integrable_of_hasCompactSupport hc) he n i j
  change testL1 F ≤ _ at hL1
  calc
    _ ≤ ‖weilLaplace F 0‖ + ‖weilLaplace F 1‖ + ‖archFrequency F‖ := norm_add₃_le
    _ ≤ (2 * Real.exp (minorAnnulusRight / 2) + minorKernelSup) * testL1 F := by
      rw [add_mul]
      exact add_le_add hends harch'
    _ ≤ _ := by
      have hcoef : 0 ≤ 2 * Real.exp (minorAnnulusRight / 2) + minorKernelSup :=
        add_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hK0
      have hA := mul_le_mul_of_nonneg_left hL1 hcoef
      exact hA.trans_eq (by unfold remainderCoefficient; ring)

#print axioms minorKernelSup_attained
#print axioms minor_remainder_bound

end D02Weil
