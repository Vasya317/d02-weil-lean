import D02Weil.ConvolutionBumps
import D02Weil.WeilZeros

set_option warningAsError true

open MeasureTheory Set
open scoped ContDiff Convolution

namespace D02Weil

noncomputable def realWeilTest (f : ℝ → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) : WeilTest :=
  ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.comp hs, hc.comp_left Complex.ofReal_zero⟩

theorem realConvolution_compact {f g : ℝ → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (realConvolution f g) := hf.convolution _ hg

theorem realConvolution_smooth {f g : ℝ → ℝ} (hf : Integrable f) (hc : HasCompactSupport g)
    (hs : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (realConvolution f g) :=
  hc.contDiff_convolution_right _ hf.locallyIntegrable hs

theorem realConvolution_even {f g : ℝ → ℝ} (hf : f.Even) (hg : g.Even) :
    (realConvolution f g).Even := by
  intro x
  exact convolution_neg_of_neg_eq (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
    (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall hg)

theorem weilLaplace_even_reflect {f : ℝ → ℝ} (hf : f.Even) (s : ℂ) :
    weilLaplace f (1 - s) = weilLaplace f s := by
  let k (x : ℝ) := (f x : ℂ) * Complex.exp ((1 - s - 1 / 2) * (x : ℂ))
  have h := integral_neg_eq_self (f := k) (μ := volume)
  change (∫ x, k x) = _
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  change (f (-x) : ℂ) * Complex.exp ((1 - s - 1 / 2) * (-x : ℝ)) = _
  rw [hf x]
  push_cast
  congr 2
  ring

theorem weilLaplace_realConvolution {f g : ℝ → ℝ}
    (hfc : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hgc : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g) (s : ℂ) :
    weilLaplace (realConvolution f g) s = weilLaplace f s * weilLaplace g s := by
  let W (x : ℝ) := Complex.exp ((s - 1 / 2) * (x : ℂ))
  let F (x : ℝ) := (f x : ℂ) * W x
  let G (x : ℝ) := (g x : ℂ) * W x
  have hF : Integrable F := weilLaplaceComplex_integrable (realWeilTest f hfc hfs) s
  have hG : Integrable G := weilLaplaceComplex_integrable (realWeilTest g hgc hgs) s
  have hprod : Integrable (fun p : ℝ × ℝ => F p.2 * G (p.1 - p.2)) (volume.prod volume) :=
    hF.convolution_integrand (ContinuousLinearMap.lsmul ℂ ℂ) hG
  have hw (x y : ℝ) : W x = W y * W (x - y) := by
    change Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    weilLaplace (realConvolution f g) s = ∫ x : ℝ, ∫ y : ℝ, F y * G (x - y) := by
      apply integral_congr_ae
      filter_upwards with x
      change (realConvolution f g x : ℂ) * W x = _
      rw [realConvolution_apply, ← integral_complex_ofReal, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      simp only [Complex.ofReal_mul, F, G]
      rw [hw x y]
      ring
    _ = ∫ y : ℝ, ∫ x : ℝ, F y * G (x - y) := integral_integral_swap hprod
    _ = weilLaplace f s * weilLaplace g s := by
      simp_rw [integral_const_mul, integral_sub_right_eq_self G]
      exact integral_mul_const _ _

theorem exactWeil_realConvolution_zero_sum {f g : ℝ → ℝ}
    (hfc : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hgc : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g) (hg : g.Even) :
    exactWeilForm (realWeilTest f hfc hfs) (realWeilTest g hgc hgs) =
      ∑' ρ : ℂ, (TauCeti.LFunctions.zetaZeroMult ρ : ℂ) * weilLaplace (realConvolution f g) ρ := by
  rw [exactWeilForm_apply]
  apply tsum_congr
  intro ρ
  change _ * (weilLaplace f ρ * weilLaplace g (1 - ρ)) = _
  rw [weilLaplace_even_reflect hg, weilLaplace_realConvolution hfc hfs hgc hgs]

private theorem integrable_convolution_term {f g : ℝ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    Integrable (fun y => f y * g (x - y)) :=
  (hf.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hc.mul_right

theorem realConvolution_add_left {f f' g : ℝ → ℝ} (hc : HasCompactSupport f)
    (hc' : HasCompactSupport f') (hf : Continuous f) (hf' : Continuous f') (hg : Continuous g) :
    realConvolution (f + f') g = realConvolution f g + realConvolution f' g := by
  funext x
  simp only [realConvolution_apply, Pi.add_apply, add_mul]
  exact integral_add (integrable_convolution_term hc hf hg x)
    (integrable_convolution_term hc' hf' hg x)

theorem realConvolution_add_right {f g g' : ℝ → ℝ} (hc : HasCompactSupport f)
    (hf : Continuous f) (hg : Continuous g) (hg' : Continuous g') :
    realConvolution f (g + g') = realConvolution f g + realConvolution f g' := by
  funext x
  simp only [realConvolution_apply, Pi.add_apply, mul_add]
  exact integral_add (integrable_convolution_term hc hf hg x)
    (integrable_convolution_term hc hf hg' x)

theorem realConvolution_translate (f g : ℝ → ℝ) (a b x : ℝ) :
    realConvolution (fun y => f (y - a)) (fun y => g (y - b)) x =
      realConvolution f g (x - (a + b)) := by
  rw [realConvolution_apply, realConvolution_apply]
  calc
    _ = ∫ y : ℝ, f (y - a) * g ((x - (a + b)) - (y - a)) := by
      apply integral_congr_ae
      filter_upwards with y
      congr 2
      ring
    _ = _ := integral_sub_right_eq_self (fun y => f y * g ((x - (a + b)) - y)) a

noncomputable def doubleBump (P : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  (fun x => P (x - a)) + (fun x => P (x - (-a)))

theorem doubleBump_compact {P : ℝ → ℝ} (hP : HasCompactSupport P) (a : ℝ) :
    HasCompactSupport (doubleBump P a) := by
  have h (b : ℝ) : HasCompactSupport (fun x => P (x - b)) := by
    simp_rw [sub_eq_add_neg]
    exact hP.comp_homeomorph (Homeomorph.addRight (-b))
  exact (h a).add (h (-a))

theorem doubleBump_smooth {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (a : ℝ) :
    ContDiff ℝ ∞ (doubleBump P a) :=
  (hP.comp (contDiff_id.sub contDiff_const)).add (hP.comp (contDiff_id.sub contDiff_const))

theorem doubleBump_even {P : ℝ → ℝ} (hP : P.Even) (a : ℝ) : (doubleBump P a).Even := by
  intro x
  simp only [doubleBump, Pi.add_apply]
  rw [show -x - a = -(x - (-a)) by ring, show -x - (-a) = -(x - a) by ring, hP, hP, add_comm]

noncomputable def minorCenterLeft (n i : ℕ) : ℝ := lambda / 4 + offset n i
noncomputable def minorCenterRight (n j : ℕ) : ℝ := 3 * lambda / 4 - offset n j

theorem doubleBump_convolution_eq_pairBump {η : ℝ → ℝ} (hc : HasCompactSupport η)
    (hs : ContDiff ℝ ∞ η) {e : ℝ} (he : 0 < e) (n i j : ℕ) :
    realConvolution (doubleBump (scaledBump η e) (minorCenterLeft n i))
        (doubleBump (scaledBump η e) (minorCenterRight n j)) =
      pairBump (bumpProfile η e) n i j := by
  let P := scaledBump η e
  let a := minorCenterLeft n i
  let b := minorCenterRight n j
  let t (c : ℝ) := fun x => P (x - c)
  have ht (c : ℝ) : Continuous (t c) :=
    (scaledBump_smooth hs e).continuous.comp (continuous_id.sub continuous_const)
  have hct (c : ℝ) : HasCompactSupport (t c) := by
    change HasCompactSupport (fun x => P (x - c))
    simp_rw [sub_eq_add_neg]
    exact (scaledBump_compact hc he).comp_homeomorph (Homeomorph.addRight (-c))
  change realConvolution (t a + t (-a)) (t b + t (-b)) = _
  rw [realConvolution_add_left (hct a) (hct (-a)) (ht a) (ht (-a)) ((ht b).add (ht (-b))),
    realConvolution_add_right (hct a) (ht a) (ht b) (ht (-b)),
    realConvolution_add_right (hct (-a)) (ht (-a)) (ht b) (ht (-b))]
  funext x
  change (realConvolution (fun y => P (y - a)) (fun y => P (y - b)) x +
    realConvolution (fun y => P (y - a)) (fun y => P (y - (-b))) x) +
    (realConvolution (fun y => P (y - (-a))) (fun y => P (y - b)) x +
    realConvolution (fun y => P (y - (-a))) (fun y => P (y - (-b))) x) = _
  rw [realConvolution_translate, realConvolution_translate, realConvolution_translate,
    realConvolution_translate]
  have h1 : a + b = centerPlus n i j := by dsimp [a, b, minorCenterLeft, minorCenterRight, centerPlus]; ring
  have h2 : a + -b = -centerMinus n i j := by dsimp [a, b, minorCenterLeft, minorCenterRight, centerMinus]; ring
  have h3 : -a + b = centerMinus n i j := by dsimp [a, b, minorCenterLeft, minorCenterRight, centerMinus]; ring
  have h4 : -a + -b = -centerPlus n i j := by rw [← h1]; ring
  rw [h1, h2, h3, h4, sub_neg_eq_add, sub_neg_eq_add]
  exact (add_assoc _ _ _).symm

#print axioms weilLaplace_even_reflect
#print axioms weilLaplace_realConvolution
#print axioms exactWeil_realConvolution_zero_sum
#print axioms doubleBump_convolution_eq_pairBump

end D02Weil
