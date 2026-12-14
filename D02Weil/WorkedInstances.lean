import D02Weil.PrimeAtom
import D02Weil.RowDominance

set_option warningAsError true

namespace D02Weil

open scoped BigOperators

theorem offsets_two :
    offset 2 1 = -radius / 6 ∧ offset 2 2 = radius / 6 := by
  constructor <;> norm_num [offset] <;> ring

theorem offsets_three :
    offset 3 1 = -radius / 4 ∧ offset 3 2 = 0 ∧ offset 3 3 = radius / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [offset] <;> ring

theorem epsilonThreshold_row_budget {n : ℕ} (hn : 1 ≤ n) {c A e : ℝ}
    (hA : 0 < A) (he : 0 < e) (hsmall : e < epsilonThreshold n c A) :
    (n : ℝ) * (A * e ^ 2) < c * e := by
  rw [epsilonThreshold_exact hn] at hsmall
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdiv := (lt_div_iff₀ (mul_pos hn' hA)).mp (lt_min_iff.mp hsmall).2
  calc
    (n : ℝ) * (A * e ^ 2) = (e * ((n : ℝ) * A)) * e := by ring
    _ < c * e := mul_lt_mul_of_pos_right hdiv he

theorem worked_instance_row_dominance {n : ℕ} (hn : 1 ≤ n) {c A e : ℝ}
    (hc : 0 < c) (hA : 0 < A) (he : 0 < e) (hsmall : e < epsilonThreshold n c A)
    (M E : Fin n → Fin n → ℂ)
    (hM : ∀ i j, M i j = (if i = j then -((c * e : ℝ) : ℂ) else 0) + E i j)
    (hE : ∀ i j, ‖E i j‖ ≤ A * e ^ 2) :
    ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, ‖M i j‖) < ‖M i i‖ :=
  rowDominance_of_remainder hc he (epsilonThreshold_row_budget hn hA he hsmall) M E hM hE

theorem singleton_entry_ne_zero {c A e : ℝ} (hc : 0 < c) (hA : 0 < A) (he : 0 < e)
    (hsmall : e < epsilonThreshold 1 c A) (m error : ℂ)
    (hm : m = -((c * e : ℝ) : ℂ) + error) (herror : ‖error‖ ≤ A * e ^ 2) :
    m ≠ 0 := by
  have hd := worked_instance_row_dominance (n := 1) le_rfl hc hA he hsmall
    (fun _ _ => m) (fun _ _ => error) (by intro i j; simp [Subsingleton.elim i j, hm])
    (fun _ _ => herror) (0 : Fin 1)
  have hErase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  exact norm_pos_iff.mp (by simpa only [hErase, Finset.sum_empty] using hd)

#print axioms offsets_two
#print axioms offsets_three
#print axioms worked_instance_row_dominance
#print axioms singleton_entry_ne_zero

end D02Weil
