import D02Weil.EffectiveMinors
import D02Weil.RankTwoWitness

set_option warningAsError true

namespace D02Weil

open LinearMap

universe u v

variable {X : Type u} [AddCommGroup X] [Module ℂ X]

theorem maximal_selfDomain_finiteCodim (B C : LinearMap.BilinForm ℂ X)
    (hC : C.IsSymm) [Module.Finite ℂ (X ⧸ LinearMap.ker C)]
    (W : Submodule ℂ X) (hW : IsMaximalSubspace (IsSelfDomain B C) W) :
    Module.Finite ℂ (X ⧸ W) := by
  obtain ⟨S, _, rfl⟩ := (maximal_selfDomain_iff_preimage B C hC W).mp hW
  let q := (LinearMap.ker C).mkQ
  let f := S.mkQ.comp q
  have hf : Function.Surjective f :=
    S.mkQ_surjective.comp (LinearMap.ker C).mkQ_surjective
  have hk : LinearMap.ker f = S.comap q := by rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  change Module.Finite ℂ (X ⧸ S.comap q)
  rw [← hk]
  exact Module.Finite.of_surjective (f.quotKerEquivOfSurjective hf).symm.toLinearMap
    (f.quotKerEquivOfSurjective hf).symm.surjective

theorem maximal_selfDomain_eq_radical_of_rank_le_one (B C : LinearMap.BilinForm ℂ X)
    (hC : C.IsSymm) [Module.Finite ℂ (X ⧸ LinearMap.ker C)]
    (hsmall : Module.finrank ℂ (X ⧸ LinearMap.ker C) ≤ 1) (W : Submodule ℂ X) :
    IsMaximalSubspace (IsSelfDomain B C) W ↔ W = LinearMap.ker C := by
  have hzero : Module.finrank ℂ (X ⧸ LinearMap.ker C) / 2 = 0 := by omega
  let D := descendCorrection C hC
  have hn := descendCorrection_nondegenerate C hC
  constructor
  · intro hW
    obtain ⟨S, hS, rfl⟩ := (maximal_selfDomain_iff_preimage B C hC W).mp hW
    have hd := maximal_isotropic_finrank D (descendCorrection_symmetric C hC) hn S hS
    rw [Submodule.finrank_eq_zero.mp (hd.trans hzero), Submodule.comap_bot, Submodule.ker_mkQ]
  · rintro rfl
    apply (maximal_selfDomain_iff_preimage B C hC _).mpr
    refine ⟨⊥, ?_, ?_⟩
    · apply isotropic_isMaximal_of_finrank_half D hn
      · intro x hx _ _
        have hx0 : x = 0 := by simpa only [Submodule.mem_bot] using hx
        rw [hx0, map_zero, LinearMap.zero_apply]
      · rw [finrank_bot, hzero]
    · rw [Submodule.comap_bot, Submodule.ker_mkQ]

theorem maximal_selfDomain_unique_iff (B C : LinearMap.BilinForm ℂ X) (hC : C.IsSymm)
    [Module.Finite ℂ (X ⧸ LinearMap.ker C)] :
    (∃! W, IsMaximalSubspace (IsSelfDomain B C) W) ↔
      Module.finrank ℂ (X ⧸ LinearMap.ker C) ≤ 1 := by
  let q := (LinearMap.ker C).mkQ
  let D := descendCorrection C hC
  have hq : Function.Surjective q := (LinearMap.ker C).mkQ_surjective
  constructor
  · intro ⟨W, hW, huniq⟩
    obtain ⟨S, hS, hWS⟩ := (maximal_selfDomain_iff_preimage B C hC W).mp hW
    apply (maximal_isotropic_unique_iff D (descendCorrection_symmetric C hC)
      (descendCorrection_nondegenerate C hC)).mp
    refine ⟨S, hS, fun T hT => ?_⟩
    have hpre : IsMaximalSubspace (IsSelfDomain B C) (T.comap q) :=
      (maximal_selfDomain_iff_preimage B C hC _).mpr ⟨T, hT, rfl⟩
    have hEq : T.comap q = S.comap q := (huniq _ hpre).trans hWS
    have hmap := congrArg (Submodule.map q) hEq
    simpa only [Submodule.map_comap_eq_of_surjective hq] using hmap
  · intro hsmall
    exact ⟨LinearMap.ker C,
      (maximal_selfDomain_eq_radical_of_rank_le_one B C hC hsmall _).mpr rfl,
      fun W hW => (maximal_selfDomain_eq_radical_of_rank_le_one B C hC hsmall W).mp hW⟩

theorem maximal_selfDomain_infinite_rank (B C : LinearMap.BilinForm ℂ X) (hC : C.IsSymm)
    [Module.Finite ℂ (X ⧸ LinearMap.ker C)] (hB : Cardinal.aleph0 ≤ bilinRank B)
    (W : Submodule ℂ X) (hW : IsMaximalSubspace (IsSelfDomain B C) W) :
    Cardinal.aleph0 ≤ bilinRank (X := W) (B.restrict W) := by
  have := maximal_selfDomain_finiteCodim B C hC W hW
  exact finiteCodim_restriction_infinite_rank B W hB

theorem exactWeil_maximal_selfDomain_infinite_rank
    (C : LinearMap.BilinForm ℂ WeilTest) (hC : C.IsSymm)
    [Module.Finite ℂ (WeilTest ⧸ LinearMap.ker C)]
    (W : Submodule ℂ WeilTest) (hW : IsMaximalSubspace (IsSelfDomain exactWeilForm C) W) :
    Cardinal.aleph0 ≤ bilinRank (X := W) (exactWeilForm.restrict W) :=
  maximal_selfDomain_infinite_rank exactWeilForm C hC exactWeil_infinite_rank W hW

variable {T : Type v} [AddCommGroup T] [Module ℂ T]

theorem exactWeil_finiteCodim_no_go
    (Q : LinearMap.BilinForm ℂ T) (J : T →ₗ[ℂ] T) (hJ : Function.Involutive J)
    (ι : WeilTest →ₗ[ℂ] T) (W : Submodule ℂ WeilTest) [Module.Finite ℂ (WeilTest ⧸ W)]
    (hrealize : ∀ x y : W, Q (ι x) (J (ι y)) = exactWeilForm x y) :
    Cardinal.aleph0 ≤ bilinRank Q :=
  finiteCodim_realization_infinite_target Q J hJ ι exactWeilForm W
    exactWeil_infinite_rank hrealize

theorem target_rank_zero_requires_zero_restriction (Q : LinearMap.BilinForm ℂ T)
    (J : T →ₗ[ℂ] T) (hJ : Function.Involutive J) (ι : X →ₗ[ℂ] T)
    (B : LinearMap.BilinForm ℂ X) (W : Submodule ℂ X)
    (hrealize : ∀ x y : W, Q (ι x) (J (ι y)) = B x y)
    (hQ : bilinRank Q = 0) : B.restrict W = 0 := by
  have h := realization_rank_le Q J hJ ι B W hrealize
  rw [hQ, Cardinal.lift_zero, nonpos_iff_eq_zero, Cardinal.lift_eq_zero] at h
  have : Subsingleton (LinearMap.range (B.restrict W)) := rank_zero_iff.mp h
  apply LinearMap.ext
  intro x
  have hz : (⟨B.restrict W x, LinearMap.mem_range_self _ x⟩ :
      LinearMap.range (B.restrict W)) = 0 := Subsingleton.elim _ _
  exact congrArg Subtype.val hz

theorem zero_subspace_realizes_any (Q : LinearMap.BilinForm ℂ T) (J : T →ₗ[ℂ] T)
    (ι : X →ₗ[ℂ] T) (B : LinearMap.BilinForm ℂ X) (x y : (⊥ : Submodule ℂ X)) :
    Q (ι x) (J (ι y)) = B x y := by
  have hx : (x : X) = 0 := by simpa only [Submodule.mem_bot] using x.property
  rw [hx, map_zero, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

#print axioms maximal_selfDomain_eq_radical_of_rank_le_one
#print axioms maximal_selfDomain_unique_iff
#print axioms exactWeil_maximal_selfDomain_infinite_rank
#print axioms exactWeil_finiteCodim_no_go
#print axioms target_rank_zero_requires_zero_restriction
#print axioms zero_subspace_realizes_any

end D02Weil
