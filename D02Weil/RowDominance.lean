import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option warningAsError true

open scoped BigOperators

namespace D02Weil

/-- Step 6 of the minor proof: the exact diagonal term beats the sum of all errors
in each row, including the case of a one-by-one matrix. -/
theorem rowDominance_of_remainder {n : ℕ} {c e A : ℝ} (hc : 0 < c) (he : 0 < e)
    (hbudget : (n : ℝ) * (A * e ^ 2) < c * e)
    (M E : Fin n → Fin n → ℂ)
    (hM : ∀ i j, M i j = (if i = j then -((c * e : ℝ) : ℂ) else 0) + E i j)
    (hE : ∀ i j, ‖E i j‖ ≤ A * e ^ 2) :
    ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, ‖M i j‖) < ‖M i i‖ := by
  intro i
  have hn : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  have hdiag : c * e - A * e ^ 2 ≤ ‖M i i‖ := by
    have hh : M i i - E i i = -((c * e : ℝ) : ℂ) := by
      rw [hM]
      simp
    have h := norm_sub_le (M i i) (E i i)
    rw [hh, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_pos hc he).le] at h
    linarith [hE i i]
  have hoff : (∑ j ∈ Finset.univ.erase i, ‖M i j‖) ≤ ((n : ℝ) - 1) * (A * e ^ 2) := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, A * e ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        simpa [hM, Ne.symm hji] using hE i j
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
  linarith

set_option maxHeartbeats 800000 in
/-- The strict row inequalities give exactly the determinant condition used in Step 6. -/
theorem det_ne_zero_of_remainder {n : ℕ} {c e A : ℝ} (hc : 0 < c) (he : 0 < e)
    (hbudget : (n : ℝ) * (A * e ^ 2) < c * e)
    (M : Matrix (Fin n) (Fin n) ℂ) (E : Fin n → Fin n → ℂ)
    (hM : ∀ i j, M i j = (if i = j then -((c * e : ℝ) : ℂ) else 0) + E i j)
    (hE : ∀ i j, ‖E i j‖ ≤ A * e ^ 2) :
    M.det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag (A := M)
  exact rowDominance_of_remainder hc he hbudget M E hM hE

#print axioms rowDominance_of_remainder
#print axioms det_ne_zero_of_remainder

end D02Weil
