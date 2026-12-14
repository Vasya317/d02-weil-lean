import D02Weil.CorrectionDomain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Ring

set_option warningAsError true

namespace D02Weil

open LinearMap

universe u

variable {X : Type u} [AddCommGroup X] [Module ℂ X]

theorem exists_normalized_orthogonal_basis [Module.Finite ℂ X]
    (C : LinearMap.BilinForm ℂ X) (hS : C.IsSymm) (hN : C.Nondegenerate) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ X)) ℂ X,
      ∀ i j, C (b i) (b j) = if i = j then 1 else 0 := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := C)
    (LinearMap.BilinForm.isSymm_iff.mp hS)
  have hd i : C (b i) (b i) ≠ 0 :=
    LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hb hN i
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq ((C (b i) (b i))⁻¹) (n := 2) (by decide)
  have hu i : IsUnit (s i) := by
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    exact (inv_ne_zero (hd i)) (by simpa [hzero] using (hs i).symm)
  refine ⟨b.isUnitSMul hu, ?_⟩
  intro i j
  simp only [Module.Basis.isUnitSMul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, ← mul_assoc, ← pow_two, hs, inv_mul_cancel₀ (hd _)]
  · rw [ite_eq_right hij, hb hij, mul_zero, mul_zero]

def pairEven {k : ℕ} (i : Fin (k / 2)) : Fin k := ⟨2 * i.val, by omega⟩

def pairOdd {k : ℕ} (i : Fin (k / 2)) : Fin k := ⟨2 * i.val + 1, by omega⟩

theorem pairEven_injective (k : ℕ) : Function.Injective (pairEven (k := k)) := by
  intro x y h
  have hv := congrArg Fin.val h
  change 2 * x.val = 2 * y.val at hv
  exact Fin.ext (by omega)

theorem pairOdd_injective (k : ℕ) : Function.Injective (pairOdd (k := k)) := by
  intro x y h
  have hv := congrArg Fin.val h
  change 2 * x.val + 1 = 2 * y.val + 1 at hv
  exact Fin.ext (by omega)

theorem pairEven_ne_pairOdd {k : ℕ} (i j : Fin (k / 2)) : pairEven i ≠ pairOdd j := by
  intro h
  have hv := congrArg Fin.val h
  change 2 * i.val = 2 * j.val + 1 at hv
  omega

noncomputable def isotropicPair {k : ℕ} (b : Module.Basis (Fin k) ℂ X) (i : Fin (k / 2)) : X :=
  b (pairEven i) + Complex.I • b (pairOdd i)

theorem isotropicPairs_pair_zero {k : ℕ} (b : Module.Basis (Fin k) ℂ X)
    (C : LinearMap.BilinForm ℂ X) (hb : ∀ i j, C (b i) (b j) = if i = j then 1 else 0)
    (i j : Fin (k / 2)) : C (isotropicPair b i) (isotropicPair b j) = 0 := by
  simp only [isotropicPair, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hb, ite_eq_right (pairEven_ne_pairOdd i j),
    ite_eq_right (Ne.symm (pairEven_ne_pairOdd j i))]
  by_cases hij : i = j
  · subst j
    simp [← pow_two, Complex.I_sq]
  · have he : pairEven i ≠ pairEven j := (pairEven_injective k).ne hij
    have ho : pairOdd i ≠ pairOdd j := (pairOdd_injective k).ne hij
    simp [he, ho]

theorem isotropicPairs_independent {k : ℕ} (b : Module.Basis (Fin k) ℂ X) :
    LinearIndependent ℂ (isotropicPair b) := by
  let e : X →ₗ[ℂ] Fin (k / 2) → ℂ := LinearMap.pi (fun i => b.coord (pairEven i))
  apply LinearIndependent.of_comp e
  have h : e ∘ isotropicPair b = Pi.basisFun ℂ (Fin (k / 2)) := by
    funext j i
    change b.coord (pairEven i) (b (pairEven j) + Complex.I • b (pairOdd j)) = _
    rw [map_add, map_smul, Module.Basis.coord_apply, Module.Basis.coord_apply]
    simp only [Module.Basis.repr_self, Finsupp.single_eq_of_ne (pairEven_ne_pairOdd i j),
      smul_zero, add_zero, Pi.basisFun_apply]
    by_cases hij : i = j
    · subst j
      simp
    · have hne := (pairEven_injective k).ne hij
      simp [Finsupp.single_eq_of_ne hne, Pi.single_eq_of_ne hij]
  rw [h]
  exact (Pi.basisFun ℂ (Fin (k / 2))).linearIndependent

theorem exists_isotropic_finrank_half {k : ℕ} (b : Module.Basis (Fin k) ℂ X)
    (C : LinearMap.BilinForm ℂ X) (hb : ∀ i j, C (b i) (b j) = if i = j then 1 else 0) :
    ∃ S : Submodule ℂ X, IsIsotropic C S ∧ Module.finrank ℂ S = k / 2 := by
  let S := Submodule.span ℂ (Set.range (isotropicPair b))
  refine ⟨S, ?_, ?_⟩
  · intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact isotropicPairs_pair_zero b C hb i j
      | zero => simp
      | add _ _ _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | smul a _ _ h => simp [map_smul, h]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | smul a _ _ h => simp [map_smul, h]
  · simpa [S] using finrank_span_eq_card (isotropicPairs_independent b)

#print axioms exists_normalized_orthogonal_basis
#print axioms isotropicPairs_pair_zero
#print axioms isotropicPairs_independent
#print axioms exists_isotropic_finrank_half

end D02Weil
