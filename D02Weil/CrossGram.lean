import D02Weil.BilinearRank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option warningAsError true

namespace D02Weil

open LinearMap

universe u

variable {X : Type u} [AddCommGroup X] [Module ℂ X]

def crossGram {n : ℕ} (B : LinearMap.BilinForm ℂ X) (f h : Fin n → X) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => B (f i) (h j)

theorem crossGram_left_independent {n : ℕ} (B : LinearMap.BilinForm ℂ X) (f h : Fin n → X)
    (hdet : (crossGram B f h).det ≠ 0) : LinearIndependent ℂ (fun i => B (f i)) := by
  have hinj := Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  rw [Fintype.linearIndependent_iff]
  intro v hv i
  have hvec : Matrix.vecMul v (crossGram B f h) = Matrix.vecMul 0 (crossGram B f h) := by
    funext j
    simpa [crossGram, Matrix.vecMul, dotProduct, LinearMap.sum_apply, smul_eq_mul] using
      DFunLike.congr_fun hv (h j)
  exact congrFun (hinj hvec) i

theorem crossGram_rank_lower_bound {n : ℕ} (B : LinearMap.BilinForm ℂ X) (f h : Fin n → X)
    (hdet : (crossGram B f h).det ≠ 0) : (n : Cardinal.{u}) ≤ bilinRank B := by
  let g : Fin n → LinearMap.range B := fun i => ⟨B (f i), LinearMap.mem_range_self B (f i)⟩
  have hg : LinearIndependent ℂ g :=
    LinearIndependent.of_comp (LinearMap.range B).subtype (crossGram_left_independent B f h hdet)
  simpa [bilinRank, LinearMap.rank] using hg.cardinal_lift_le_rank

theorem infiniteRank_of_crossGram_minors (B : LinearMap.BilinForm ℂ X)
    (hminors : ∀ n : ℕ, ∃ f h : Fin n → X, (crossGram B f h).det ≠ 0) :
    Cardinal.aleph0 ≤ bilinRank B := by
  rw [Cardinal.aleph0_le]
  intro n
  obtain ⟨f, h, hdet⟩ := hminors n
  exact crossGram_rank_lower_bound B f h hdet

#print axioms crossGram_rank_lower_bound
#print axioms infiniteRank_of_crossGram_minors

end D02Weil
