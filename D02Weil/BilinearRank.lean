import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection

set_option warningAsError true

namespace D02Weil

open LinearMap

universe u v

variable {X : Type u} {T : Type v}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup T] [Module ℂ T]

/-- The rank of the left-adjoint, including infinite cardinal ranks. -/
noncomputable def bilinRank (B : LinearMap.BilinForm ℂ X) : Cardinal.{u} :=
  LinearMap.rank B

theorem bilinRank_eq_rank_quotient_leftKernel (B : LinearMap.BilinForm ℂ X) :
    bilinRank B = Module.rank ℂ (X ⧸ LinearMap.ker B) :=
  B.quotKerEquivRange.rank_eq.symm

theorem pullback_rank_le (R : LinearMap.BilinForm ℂ T) (ψ : X →ₗ[ℂ] T) :
    Cardinal.lift.{v} (bilinRank (R.compl₁₂ ψ ψ)) ≤
      Cardinal.lift.{u} (Module.rank ℂ (T ⧸ LinearMap.ker R)) := by
  have hcomp : R.compl₁₂ ψ ψ = ψ.dualMap.comp (R.comp ψ) := by
    ext x y
    rfl
  rw [← bilinRank_eq_rank_quotient_leftKernel R, bilinRank, hcomp]
  exact (lift_rank_comp_le_right (R.comp ψ) ψ.dualMap).trans
    (Cardinal.lift_le.mpr (rank_comp_le_left ψ R))

theorem twist_leftKernel (Q : LinearMap.BilinForm ℂ T) (J : T →ₗ[ℂ] T)
    (hJ : Function.Surjective J) :
    LinearMap.ker (Q.compl₂ J) = LinearMap.ker Q := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, LinearMap.compl₂_apply]
  exact ⟨fun h z => by obtain ⟨y, rfl⟩ := hJ z; exact h y, fun h y => h (J y)⟩

theorem realization_rank_le (Q : LinearMap.BilinForm ℂ T) (J : T →ₗ[ℂ] T)
    (hJ : Function.Involutive J) (ι : X →ₗ[ℂ] T) (B : LinearMap.BilinForm ℂ X)
    (W : Submodule ℂ X) (hrealize : ∀ x y : W, Q (ι x) (J (ι y)) = B x y) :
    Cardinal.lift.{v} (bilinRank (B.restrict W)) ≤ Cardinal.lift.{u} (bilinRank Q) := by
  let ψ := ι.comp W.subtype
  have hB : B.restrict W = (Q.compl₂ J).compl₁₂ ψ ψ := by
    ext x y
    exact (hrealize x y).symm
  rw [hB, bilinRank_eq_rank_quotient_leftKernel Q, ← twist_leftKernel Q J hJ.surjective]
  exact pullback_rank_le (Q.compl₂ J) ψ

/-- Splitting off a finite-dimensional complement loses at most its dimension on each side. -/
theorem finiteCodim_restriction_rank_bound (B : LinearMap.BilinForm ℂ X) (W : Submodule ℂ X)
    [Module.Finite ℂ (X ⧸ W)] :
    bilinRank B ≤ bilinRank (B.restrict W) +
      Module.rank ℂ (X ⧸ W) + Module.rank ℂ (X ⧸ W) := by
  obtain ⟨U, hU⟩ := W.exists_isCompl
  let p := W.projectionOnto U hU
  let q := U.projectionOnto W hU.symm
  let e := W.quotientEquivOfIsCompl U hU
  have : Module.Finite ℂ U := Module.Finite.of_surjective e.toLinearMap e.surjective
  let a := p.dualMap.comp ((B.restrict W).comp p)
  let b := ((B.compl₂ W.subtype).comp U.subtype).compl₂ p |>.comp q
  let d := q.dualMap.comp (B.compl₂ U.subtype)
  have hsum (x : X) : (p x : X) + (q x : X) = x :=
    Submodule.projection_add_projection_eq_self hU x
  have hdecomp : B = a + b + d := by
    ext x y
    change B x y = B (p x) (p y) + B (q x) (p y) + B x (q y)
    calc
      B x y = B x ((p y : X) + (q y : X)) := by rw [hsum y]
      _ = B ((p x : X) + (q x : X)) (p y) + B x (q y) := by
        rw [map_add, hsum x]
      _ = _ := by rw [map_add, LinearMap.add_apply]
  have ha : LinearMap.rank a ≤ bilinRank (B.restrict W) :=
    (rank_comp_le_right _ _).trans (rank_comp_le_left _ _)
  have hb : LinearMap.rank b ≤ Module.rank ℂ (X ⧸ W) :=
    (rank_comp_le_left _ _).trans ((rank_le_domain _).trans_eq e.rank_eq.symm)
  have hd : LinearMap.rank d ≤ Module.rank ℂ (X ⧸ W) := by
    have hdual : Module.rank ℂ (Module.Dual ℂ U) = Module.rank ℂ U := by
      rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, Subspace.dual_finrank_eq]
    exact (rank_comp_le_left _ _).trans ((rank_le_domain _).trans_eq (hdual.trans e.rank_eq.symm))
  calc
    bilinRank B = LinearMap.rank (a + b + d) := congrArg LinearMap.rank hdecomp
    _ ≤ _ := (rank_add_le _ _).trans
      (add_le_add ((rank_add_le _ _).trans (add_le_add ha hb)) hd)

theorem finiteCodim_restriction_finrank (B : LinearMap.BilinForm ℂ X) (W : Submodule ℂ X)
    [Module.Finite ℂ (X ⧸ W)] [Module.Finite ℂ (LinearMap.range B)] :
    Module.finrank ℂ (LinearMap.range B) - 2 * Module.finrank ℂ (X ⧸ W) ≤
      Module.finrank ℂ (LinearMap.range (B.restrict W)) := by
  have hrestrict : bilinRank (B.restrict W) ≤ bilinRank B := by
    have hB : B.restrict W = B.compl₁₂ W.subtype W.subtype := by
      ext x y
      rfl
    rw [hB]
    simpa only [Cardinal.lift_id, ← bilinRank_eq_rank_quotient_leftKernel] using
      pullback_rank_le B W.subtype
  have : Module.Finite ℂ (LinearMap.range (B.restrict W)) :=
    Module.rank_lt_aleph0_iff.mp (hrestrict.trans_lt (Module.rank_lt_aleph0 _ _))
  have h := finiteCodim_restriction_rank_bound B W
  unfold bilinRank LinearMap.rank at h
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  have hn : Module.finrank ℂ (LinearMap.range B) ≤
      Module.finrank ℂ (LinearMap.range (B.restrict W)) +
        Module.finrank ℂ (X ⧸ W) + Module.finrank ℂ (X ⧸ W) := by exact_mod_cast h
  omega

theorem finiteCodim_restriction_infinite_rank (B : LinearMap.BilinForm ℂ X) (W : Submodule ℂ X)
    [Module.Finite ℂ (X ⧸ W)] (hB : Cardinal.aleph0 ≤ bilinRank B) :
    Cardinal.aleph0 ≤ bilinRank (B.restrict W) := by
  by_contra! h
  have hfinite : Module.rank ℂ (X ⧸ W) < Cardinal.aleph0 := by
    rw [← Module.finrank_eq_rank]
    exact Cardinal.natCast_lt_aleph0
  exact ((finiteCodim_restriction_rank_bound B W).trans_lt
    (Cardinal.add_lt_aleph0 (Cardinal.add_lt_aleph0 h hfinite) hfinite)).not_ge hB

theorem finiteCodim_realization_infinite_target (Q : LinearMap.BilinForm ℂ T) (J : T →ₗ[ℂ] T)
    (hJ : Function.Involutive J) (ι : X →ₗ[ℂ] T) (B : LinearMap.BilinForm ℂ X)
    (W : Submodule ℂ X) [Module.Finite ℂ (X ⧸ W)]
    (hB : Cardinal.aleph0 ≤ bilinRank B)
    (hrealize : ∀ x y : W, Q (ι x) (J (ι y)) = B x y) :
    Cardinal.aleph0 ≤ bilinRank Q := by
  have h := (Cardinal.lift_le.mpr (finiteCodim_restriction_infinite_rank B W hB)).trans
    (realization_rank_le Q J hJ ι B W hrealize)
  rw [Cardinal.lift_aleph0] at h
  exact Cardinal.lift_le.mp (by simpa only [Cardinal.lift_aleph0] using h)

#print axioms bilinRank_eq_rank_quotient_leftKernel
#print axioms pullback_rank_le
#print axioms twist_leftKernel
#print axioms realization_rank_le
#print axioms finiteCodim_restriction_rank_bound
#print axioms finiteCodim_restriction_finrank
#print axioms finiteCodim_restriction_infinite_rank
#print axioms finiteCodim_realization_infinite_target

end D02Weil
