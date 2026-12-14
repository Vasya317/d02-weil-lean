import D02Weil.IsotropicExtension
import Mathlib.Tactic.Ring

set_option warningAsError true

namespace D02Weil

open LinearMap

universe u

variable {X : Type u} [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X]

theorem isotropic_isMaximal_of_finrank_half (C : LinearMap.BilinForm ℂ X)
    (hn : C.Nondegenerate) (S : Submodule ℂ X) (hS : IsIsotropic C S)
    (hd : Module.finrank ℂ S = Module.finrank ℂ X / 2) :
    IsMaximalSubspace (IsIsotropic C) S := by
  refine ⟨hS, ?_⟩
  intro W hSW hW
  have hw := isotropic_finrank_le_half C hn W hW
  exact (Submodule.eq_of_le_of_finrank_le hSW (hw.trans_eq hd.symm)).ge

theorem exists_maximal_isotropic_above (C : LinearMap.BilinForm ℂ X)
    (hs : C.IsSymm) (hn : C.Nondegenerate) (T : Submodule ℂ X) (hT : IsIsotropic C T) :
    ∃ S, T ≤ S ∧ IsMaximalSubspace (IsIsotropic C) S := by
  let m := Module.finrank ℂ X / 2
  suffices h : ∀ k : ℕ, ∀ T : Submodule ℂ X, m - Module.finrank ℂ T = k →
      IsIsotropic C T → ∃ S, T ≤ S ∧ IsMaximalSubspace (IsIsotropic C) S by
    exact h _ T rfl hT
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hk hT
    by_cases hd : Module.finrank ℂ T < m
    · obtain ⟨W, hTW, hW⟩ := isotropic_exists_strict_extension C hs hn T hT hd
      have hlt := Submodule.finrank_lt_finrank_of_lt hTW
      obtain ⟨S, hWS, hS⟩ := ih (m - Module.finrank ℂ W) (by omega) W rfl hW
      exact ⟨S, hTW.le.trans hWS, hS⟩
    · have hdim := isotropic_finrank_le_half C hn T hT
      exact ⟨T, le_rfl, isotropic_isMaximal_of_finrank_half C hn T hT (by omega)⟩

omit [Module.Finite ℂ X] in
theorem span_isotropic_of_square_zero (C : LinearMap.BilinForm ℂ X) (x : X)
    (hx : C x x = 0) : IsIsotropic C (ℂ ∙ x) := by
  intro u hu v hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp [map_smul, hx]

theorem maximal_isotropic_unique_iff (C : LinearMap.BilinForm ℂ X)
    (hs : C.IsSymm) (hn : C.Nondegenerate) :
    (∃! S, IsMaximalSubspace (IsIsotropic C) S) ↔ Module.finrank ℂ X ≤ 1 := by
  constructor
  · intro ⟨S, _, huniq⟩
    by_contra! hdim
    obtain ⟨b, hb⟩ := exists_normalized_orthogonal_basis C hs hn
    let i : Fin (Module.finrank ℂ X) := ⟨0, by omega⟩
    let j : Fin (Module.finrank ℂ X) := ⟨1, hdim⟩
    have hij : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    let p := b i + Complex.I • b j
    let m := b i - Complex.I • b j
    have hpair (c d : ℂ) : C (b i + c • b j) (b i + d • b j) = 1 + c * d := by
      simp [hb, hij, Ne.symm hij, map_add, map_smul, mul_comm]
    have hp : C p p = 0 := by
      change C (b i + Complex.I • b j) (b i + Complex.I • b j) = 0
      rw [hpair, ← pow_two, Complex.I_sq]
      norm_num
    have hm : C m m = 0 := by
      change C (b i - Complex.I • b j) (b i - Complex.I • b j) = 0
      rw [sub_eq_add_neg, ← neg_smul, hpair, ← pow_two, neg_sq, Complex.I_sq]
      norm_num
    have hpm : C p m ≠ 0 := by
      change C (b i + Complex.I • b j) (b i - Complex.I • b j) ≠ 0
      rw [sub_eq_add_neg, ← neg_smul, hpair, mul_neg, ← pow_two, Complex.I_sq]
      norm_num
    obtain ⟨P, hpP, hP⟩ := exists_maximal_isotropic_above C hs hn _ (span_isotropic_of_square_zero C p hp)
    obtain ⟨M, hmM, hM⟩ := exists_maximal_isotropic_above C hs hn _ (span_isotropic_of_square_zero C m hm)
    have hpS : p ∈ S := huniq P hP ▸ hpP (Submodule.mem_span_singleton_self p)
    have hmS : m ∈ S := huniq M hM ▸ hmM (Submodule.mem_span_singleton_self m)
    exact hpm ((huniq P hP ▸ hP).1 p hpS m hmS)
  · intro hd
    have hzero : Module.finrank ℂ X / 2 = 0 := by omega
    refine ⟨⊥, ?_, ?_⟩
    · apply isotropic_isMaximal_of_finrank_half C hn
      · intro x hx _ _
        have hx0 : x = 0 := by simpa only [Submodule.mem_bot] using hx
        rw [hx0, map_zero, LinearMap.zero_apply]
      · rw [finrank_bot, hzero]
    · intro S hS
      exact Submodule.finrank_eq_zero.mp ((maximal_isotropic_finrank C hs hn S hS).trans hzero)

#print axioms exists_maximal_isotropic_above
#print axioms maximal_isotropic_unique_iff

end D02Weil
