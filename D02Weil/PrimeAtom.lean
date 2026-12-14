import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option warningAsError true

open scoped ArithmeticFunction

namespace D02Weil

noncomputable def lambda : ℝ := Real.log 2
noncomputable def radius : ℝ := lambda / 16
noncomputable def offset (n i : ℕ) : ℝ := radius * ((i : ℝ) / (n + 1 : ℝ) - 1 / 2)

theorem lambda_pos : 0 < lambda := Real.log_pos (by norm_num)
theorem radius_pos : 0 < radius := by unfold radius; positivity [lambda_pos]

theorem offset_abs_lt {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    |offset n i| < radius / 2 := by
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have ha : 0 < (i : ℝ) / ((n : ℝ) + 1) := div_pos (by exact_mod_cast (by omega : 0 < i)) hden
  have hb : (i : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one hden).mpr (by
    have h : (i : ℝ) ≤ n := by exact_mod_cast hin
    linarith)
  rw [offset, abs_mul, abs_of_pos radius_pos]
  have h := abs_lt.mpr (show -(1/2 : ℝ) < (i : ℝ) / ((n : ℝ) + 1) - 1/2 ∧
      (i : ℝ) / ((n : ℝ) + 1) - 1/2 < 1/2 by constructor <;> linarith)
  nlinarith [mul_lt_mul_of_pos_left h radius_pos]

theorem offset_spacing {n i j : ℕ} (hij : i ≠ j) :
    radius / ((n : ℝ) + 1) ≤ |offset n i - offset n j| := by
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hsep : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [offset, offset, ← mul_sub]
  have he : (i : ℝ) / ((n : ℝ) + 1) - 1 / 2 -
      ((j : ℝ) / ((n : ℝ) + 1) - 1 / 2) = ((i : ℝ) - j) / ((n : ℝ) + 1) := by
    rw [sub_div]; ring
  rw [he, abs_mul, abs_of_pos radius_pos, abs_div, abs_of_pos hden, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by simpa using
    (mul_le_mul_of_nonneg_left hsep radius_pos.le)) hden.le

noncomputable def centerPlus (n i j : ℕ) : ℝ := lambda + offset n i - offset n j
noncomputable def centerMinus (n i j : ℕ) : ℝ := lambda / 2 - offset n i - offset n j

/-- The four translated convolution bumps in the published minor argument. -/
noncomputable def pairBump (P : ℝ → ℝ) (n i j : ℕ) (x : ℝ) : ℝ :=
  P (x - centerPlus n i j) + P (x + centerMinus n i j) +
    P (x - centerMinus n i j) + P (x + centerPlus n i j)

theorem four_centers_bounds {n i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) :
    (lambda / 2 - radius < centerPlus n i j ∧ centerPlus n i j < lambda + radius) ∧
    (lambda / 2 - radius < centerMinus n i j ∧ centerMinus n i j < lambda + radius) := by
  have h₁ := abs_lt.mp (offset_abs_lt hi hin)
  have h₂ := abs_lt.mp (offset_abs_lt hj hjn)
  have hlambda := lambda_pos
  have hr := radius_pos
  unfold centerPlus centerMinus
  exact ⟨⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩,
    ⟨by linarith [h₁.2, h₂.2], by linarith [h₁.1, h₂.1]⟩⟩

theorem pairBump_even {P : ℝ → ℝ} (hP : P.Even) (n i j : ℕ) :
    (pairBump P n i j).Even := by
  intro x
  unfold pairBump
  rw [show -x - centerPlus n i j = -(x + centerPlus n i j) by ring,
    show -x + centerMinus n i j = -(x - centerMinus n i j) by ring,
    show -x - centerMinus n i j = -(x + centerMinus n i j) by ring,
    show -x + centerPlus n i j = -(x - centerPlus n i j) by ring]
  rw [hP (x + centerPlus n i j), hP (x - centerMinus n i j),
    hP (x + centerMinus n i j), hP (x - centerPlus n i j)]
  ring

theorem pairBump_zero_on_gap {P : ℝ → ℝ} {e : ℝ} {n i j : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hP : ∀ t, 2 * e ≤ |t| → P t = 0)
    (he : 2 * e < lambda / 2 - radius) :
    pairBump P n i j 0 = 0 := by
  obtain ⟨⟨hp, _⟩, hm, _⟩ := four_centers_bounds hi hin hj hjn
  have hgap : 0 < lambda / 2 - radius := by unfold radius; linarith [lambda_pos]
  have hx : 0 ≤ centerPlus n i j := (hgap.trans hp).le
  have hy : 0 ≤ centerMinus n i j := (hgap.trans hm).le
  simp only [pairBump, zero_sub, zero_add]
  rw [hP _ (by rw [abs_neg, abs_of_nonneg hx]; linarith),
    hP _ (by rw [abs_of_nonneg hy]; linarith),
    hP _ (by rw [abs_neg, abs_of_nonneg hy]; linarith),
    hP _ (by rw [abs_of_nonneg hx]; linarith)]
  norm_num

theorem pairBump_zero_beyond {P : ℝ → ℝ} {e x : ℝ} {n i j : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hP : ∀ t, 2 * e ≤ |t| → P t = 0)
    (he : lambda + radius + 2 * e ≤ x) :
    pairBump P n i j x = 0 := by
  obtain ⟨⟨hp, hpu⟩, hm, hmu⟩ := four_centers_bounds hi hin hj hjn
  have hgap : 0 < lambda / 2 - radius := by unfold radius; linarith [lambda_pos]
  unfold pairBump
  rw [hP _ ((by linarith : 2 * e ≤ x - centerPlus n i j).trans (le_abs_self _)),
    hP _ ((by linarith : 2 * e ≤ x + centerMinus n i j).trans (le_abs_self _)),
    hP _ ((by linarith : 2 * e ≤ x - centerMinus n i j).trans (le_abs_self _)),
    hP _ ((by linarith : 2 * e ≤ x + centerPlus n i j).trans (le_abs_self _))]
  norm_num

theorem pairBump_at_logTwo {P : ℝ → ℝ} {e : ℝ} {n i j : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hP : ∀ t, 2 * e ≤ |t| → P t = 0)
    (he₁ : 2 * e < lambda / 2 - radius)
    (he₃ : 2 * e < radius / ((n : ℝ) + 1)) :
    pairBump P n i j lambda = if i = j then P 0 else 0 := by
  obtain ⟨⟨hp, _⟩, hm, _⟩ := four_centers_bounds hi hin hj hjn
  have ha := (abs_lt.mp (offset_abs_lt hi hin)).1
  have hb := (abs_lt.mp (offset_abs_lt hj hjn)).1
  have hlambda := lambda_pos
  have hgap : 0 < lambda / 2 - radius := by unfold radius; linarith
  unfold pairBump
  rw [hP (lambda + centerMinus n i j)
      ((by linarith : 2 * e ≤ lambda + centerMinus n i j).trans (le_abs_self _)),
    hP (lambda - centerMinus n i j) ((by unfold centerMinus; linarith :
      2 * e ≤ lambda - centerMinus n i j).trans (le_abs_self _)),
    hP (lambda + centerPlus n i j)
      ((by linarith : 2 * e ≤ lambda + centerPlus n i j).trans (le_abs_self _))]
  simp only [add_zero]
  split
  · next h => subst j; congr 1; unfold centerPlus; ring
  · next h =>
    apply hP
    have he : lambda - centerPlus n i j = -(offset n i - offset n j) := by unfold centerPlus; ring
    rw [he, abs_neg]
    exact he₃.le.trans (offset_spacing h)

/-- Every nonzero value is in the fixed annulus used for the archimedean estimate. -/
theorem pairBump_fixed_annulus {P : ℝ → ℝ} {e x : ℝ} {n i j : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hP : ∀ t, 2 * e ≤ |t| → P t = 0)
    (he : 2 * e < radius / 2) (hx : pairBump P n i j x ≠ 0) :
    lambda / 2 - 3 * radius / 2 < |x| ∧ |x| < lambda + 3 * radius / 2 := by
  obtain ⟨⟨hp, hpu⟩, hm, hmu⟩ := four_centers_bounds hi hin hj hjn
  have hgap : 0 < lambda / 2 - radius := by unfold radius; linarith [lambda_pos]
  have hpos : 0 ≤ centerPlus n i j := (hgap.trans hp).le
  have hmpos : 0 ≤ centerMinus n i j := (hgap.trans hm).le
  have hb (g : ℝ) (hg₁ : lambda / 2 - radius < |g|) (hg₂ : |g| < lambda + radius)
      (hn : P (x - g) ≠ 0) :
      lambda / 2 - 3 * radius / 2 < |x| ∧ |x| < lambda + 3 * radius / 2 := by
    have hdist : |x - g| < 2 * e := lt_of_not_ge (fun h ↦ hn (hP _ h))
    have hh := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub x g).trans_lt hdist)
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have pbound : lambda / 2 - radius < |centerPlus n i j| ∧
      |centerPlus n i j| < lambda + radius := by simpa [abs_of_nonneg hpos] using And.intro hp hpu
  have mbound : lambda / 2 - radius < |centerMinus n i j| ∧
      |centerMinus n i j| < lambda + radius := by simpa [abs_of_nonneg hmpos] using And.intro hm hmu
  by_cases h₁ : P (x - centerPlus n i j) = 0
  · by_cases h₂ : P (x + centerMinus n i j) = 0
    · by_cases h₃ : P (x - centerMinus n i j) = 0
      · apply hb (-centerPlus n i j) (by simpa only [abs_neg] using pbound.1)
          (by simpa only [abs_neg] using pbound.2)
        intro h₄
        rw [sub_neg_eq_add] at h₄
        exact hx (by simp [pairBump, h₁, h₂, h₃, h₄])
      · exact hb _ mbound.1 mbound.2 h₃
    · exact hb (-centerMinus n i j) (by simpa only [abs_neg] using mbound.1)
        (by simpa only [abs_neg] using mbound.2) (by simpa using h₂)
  · exact hb _ pbound.1 pbound.2 h₁

noncomputable def epsilonThreshold (n : ℕ) (c A : ℝ) : ℝ :=
  min ((lambda / 2 - radius) / 2) (min ((Real.log 3 - lambda - radius) / 2)
    (min (radius / (2 * ((n : ℝ) + 1))) (c / ((n : ℝ) * A))))

theorem epsilonThreshold_exact {n : ℕ} (hn : 1 ≤ n) (c A : ℝ) :
    epsilonThreshold n c A = min (radius / (2 * ((n : ℝ) + 1))) (c / ((n : ℝ) * A)) := by
  have hp : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hp
  norm_num at hp
  change 3 * lambda < 2 * Real.log 3 at hp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD₁ : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hD₂ : (4 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith
  have hb : radius / (2 * ((n : ℝ) + 1)) ≤ radius / 4 :=
    div_le_div_of_nonneg_left radius_pos.le (by norm_num) hD₂
  have hlambda : 0 < lambda := lambda_pos
  have hL : radius / 4 ≤ (lambda / 2 - radius) / 2 := by unfold radius; linarith
  have hR : radius / 4 ≤ (Real.log 3 - lambda - radius) / 2 := by unfold radius; linarith
  have hmin := min_le_left (radius / (2 * ((n : ℝ) + 1))) (c / ((n : ℝ) * A))
  rw [epsilonThreshold, min_eq_right (hmin.trans (hb.trans hR)),
    min_eq_right (hmin.trans (hb.trans hL))]

theorem epsilonThreshold_support_conditions {e c A : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (he : e < epsilonThreshold n c A) :
    2 * e < lambda / 2 - radius ∧ lambda + radius + 2 * e < Real.log 3 ∧
      2 * e < radius / ((n : ℝ) + 1) ∧ 2 * e < radius / 2 := by
  have h₁ := he.trans_le (min_le_left _ _)
  have hrest := he.trans_le (min_le_right _ _)
  have h₂ := hrest.trans_le (min_le_left _ _)
  have h₃ := (hrest.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  change e < (lambda / 2 - radius) / 2 at h₁
  change e < (Real.log 3 - lambda - radius) / 2 at h₂
  change e < radius / (2 * ((n : ℝ) + 1)) at h₃
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hDen : 0 < (n : ℝ) + 1 := by positivity
  have hd : 2 * e < radius / ((n : ℝ) + 1) := by
    rw [mul_comm (2 : ℝ), ← div_div] at h₃
    linarith
  refine ⟨by linarith, by linarith, hd, ?_⟩
  exact hd.trans_le (div_le_div_of_nonneg_left radius_pos.le (by norm_num) (by linarith))

theorem epsilonThreshold_two_sided {n : ℕ} (hn : 1 ≤ n) {c A : ℝ}
    (hc : 0 < c) (hA : 0 < A) :
    0 < min (radius / 4) (c / A) ∧
      min (radius / 4) (c / A) / (n : ℝ) ≤ epsilonThreshold n c A ∧
      epsilonThreshold n c A ≤ radius / 2 / (n : ℝ) := by
  refine ⟨lt_min (div_pos radius_pos (by norm_num)) (div_pos hc hA), ?_⟩
  rw [epsilonThreshold_exact hn]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have heq : c / ((n : ℝ) * A) = c / A / (n : ℝ) := by
    rw [div_div, mul_comm A]
  rw [heq]
  refine ⟨le_min ?_ (div_le_div_of_nonneg_right (min_le_right _ _) hnp.le), ?_⟩
  · refine (div_le_div_of_nonneg_right (min_le_left _ _) hnp.le).trans ?_
    rw [div_div]
    have h₄ : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    exact div_le_div_of_nonneg_left radius_pos.le h₄ (by linarith)
  · refine (min_le_left _ _).trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left radius_pos.le (by positivity) (by linarith)

/-- Exact positive prime term of the explicit formula; the formula subtracts it. -/
noncomputable def primeTerm (F : ℝ → ℝ) (m : ℕ) : ℝ :=
  if 2 ≤ m then ArithmeticFunction.vonMangoldt m / Real.sqrt (m : ℝ) *
    (F (Real.log m) + F (-Real.log m)) else 0

theorem pairBump_prime_sum {P : ℝ → ℝ} {e I : ℝ} {n i j : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hP : ∀ t, 2 * e ≤ |t| → P t = 0) (hEven : P.Even) (hvalue : P 0 = e * I)
    (he₁ : 2 * e < lambda / 2 - radius)
    (he₂ : lambda + radius + 2 * e < Real.log 3)
    (he₃ : 2 * e < radius / ((n : ℝ) + 1)) :
    (∑' m, primeTerm (pairBump P n i j) m) =
      if i = j then Real.sqrt 2 * lambda * I * e else 0 := by
  have hz (m : ℕ) (h : m ≠ 2) : primeTerm (pairBump P n i j) m = 0 := by
    unfold primeTerm
    split
    · next hm =>
      have hm' : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
      have hlog := (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 3)
        (by linarith : (0 : ℝ) < m)).mpr hm'
      rw [pairBump_even hEven n i j,
        pairBump_zero_beyond hi hin hj hjn hP (he₂.le.trans hlog)]
      simp
    · rfl
  rw [tsum_eq_single 2 (fun m h ↦ hz m h)]
  rw [primeTerm, ite_eq_left (by decide : 2 ≤ (2 : ℕ)),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num only [Nat.cast_ofNat]
  rw [pairBump_even hEven n i j]
  change lambda / Real.sqrt 2 * (pairBump P n i j lambda + pairBump P n i j lambda) = _
  rw [pairBump_at_logTwo hi hin hj hjn hP he₁ he₃]
  split
  · rw [hvalue]
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hs]
    nlinarith only [congrArg (fun q : ℝ ↦ q * lambda * I * e) hsq]
  · simp

#print axioms four_centers_bounds
#print axioms pairBump_zero_on_gap
#print axioms pairBump_fixed_annulus
#print axioms pairBump_prime_sum
#print axioms epsilonThreshold_support_conditions
#print axioms epsilonThreshold_two_sided

end D02Weil
