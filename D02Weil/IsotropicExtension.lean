import D02Weil.IsotropicBasis

set_option warningAsError true

namespace D02Weil

open LinearMap

universe u

variable {X : Type u} [AddCommGroup X] [Module ℂ X]

theorem isotropic_le_orthogonal (C : LinearMap.BilinForm ℂ X) {T : Submodule ℂ X}
    (hT : IsIsotropic C T) : T ≤ C.orthogonal T :=
  fun _ hx _ hy => hT _ hy _ hx

variable [Module.Finite ℂ X]

theorem isotropic_orthogonal_restrict_kernel (C : LinearMap.BilinForm ℂ X)
    (hs : C.IsSymm) (hn : C.Nondegenerate) (T : Submodule ℂ X) :
    LinearMap.ker (C.restrict (C.orthogonal T)) = T.comap (C.orthogonal T).subtype := by
  let U := C.orthogonal T
  have hdouble : C.orthogonal U = T := C.orthogonal_orthogonal hn hs.isRefl T
  ext x
  constructor
  · intro hx
    change (x : X) ∈ T
    apply (SetLike.ext_iff.mp hdouble (x : X)).mp
    intro y hy
    rw [hs.eq y x]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (⟨y, hy⟩ : U)
  · intro hx
    apply LinearMap.mem_ker.mpr
    ext y
    change C x y = 0
    exact y.property x hx

theorem isotropic_orthogonal_quotient_finrank (C : LinearMap.BilinForm ℂ X)
    (hs : C.IsSymm) (hn : C.Nondegenerate) (T : Submodule ℂ X) (hT : IsIsotropic C T) :
    Module.finrank ℂ ((C.orthogonal T) ⧸ LinearMap.ker (C.restrict (C.orthogonal T))) =
      Module.finrank ℂ X - 2 * Module.finrank ℂ T := by
  rw [isotropic_orthogonal_restrict_kernel C hs hn T]
  have h := Submodule.finrank_quotient_add_finrank (T.comap (C.orthogonal T).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe (isotropic_le_orthogonal C hT)).finrank_eq,
    orthogonal_finrank C hn] at h
  omega

theorem isotropic_exists_strict_extension (C : LinearMap.BilinForm ℂ X)
    (hs : C.IsSymm) (hn : C.Nondegenerate) (T : Submodule ℂ X) (hT : IsIsotropic C T)
    (hd : Module.finrank ℂ T < Module.finrank ℂ X / 2) :
    ∃ W : Submodule ℂ X, T < W ∧ IsIsotropic C W := by
  let U := C.orthogonal T
  let D := C.restrict U
  have hD : D.IsSymm := hs.restrict U
  let q := (LinearMap.ker D).mkQ
  let E := descendCorrection D hD
  have hd' : 2 ≤ Module.finrank ℂ (U ⧸ LinearMap.ker D) := by
    rw [isotropic_orthogonal_quotient_finrank C hs hn T hT]
    omega
  obtain ⟨b, hb⟩ := exists_normalized_orthogonal_basis E
    (descendCorrection_symmetric D hD) (descendCorrection_nondegenerate D hD)
  obtain ⟨S, hiso, hS⟩ := exists_isotropic_finrank_half b E hb
  have hS0 : S ≠ ⊥ := by
    intro heq
    rw [heq, finrank_bot] at hS
    omega
  obtain ⟨z, hzS, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  obtain ⟨x, hx⟩ := (LinearMap.ker D).mkQ_surjective z
  have hker : LinearMap.ker D = T.comap U.subtype :=
    isotropic_orthogonal_restrict_kernel C hs hn T
  let W := (S.comap q).map U.subtype
  have hTW : T ≤ W := by
    intro y hy
    let y' : U := ⟨y, isotropic_le_orthogonal C hT hy⟩
    have hk : y' ∈ LinearMap.ker D := by
      rw [hker]
      exact hy
    have hq : q y' = 0 := by
      change (LinearMap.ker D).mkQ y' = 0
      rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.mem_map.mpr ⟨y', show q y' ∈ S by rw [hq]; exact S.zero_mem, rfl⟩
  have hxW : (x : X) ∈ W := Submodule.mem_map.mpr ⟨x, show q x ∈ S from hx ▸ hzS, rfl⟩
  have hxT : (x : X) ∉ T := by
    intro h
    have hk : x ∈ LinearMap.ker D := by rw [hker]; exact h
    apply hz
    rw [← hx, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hk
  refine ⟨W, lt_of_le_of_ne hTW (fun h => hxT (h.symm ▸ hxW)), ?_⟩
  intro y hy w hw
  obtain ⟨y', hy', rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hw
  exact hiso (q y') hy' (q w') hw'

theorem maximal_isotropic_finrank (C : LinearMap.BilinForm ℂ X)
    (hs : C.IsSymm) (hn : C.Nondegenerate) (T : Submodule ℂ X)
    (hT : IsMaximalSubspace (IsIsotropic C) T) :
    Module.finrank ℂ T = Module.finrank ℂ X / 2 := by
  refine le_antisymm (isotropic_finrank_le_half C hn T hT.1) ?_
  by_contra! h
  obtain ⟨W, hTW, hW⟩ := isotropic_exists_strict_extension C hs hn T hT.1 h
  exact hTW.not_ge (hT.2 W hTW.le hW)

omit [Module.Finite ℂ X] in
theorem maximal_selfDomain_codim (B C : LinearMap.BilinForm ℂ X)
    (hC : C.IsSymm) [Module.Finite ℂ (X ⧸ LinearMap.ker C)]
    (W : Submodule ℂ X) (hW : IsMaximalSubspace (IsSelfDomain B C) W) :
    Module.finrank ℂ (X ⧸ W) = (Module.finrank ℂ (X ⧸ LinearMap.ker C) + 1) / 2 :=
  maximal_selfDomain_codim_of_quotient_dim B C hC W hW
    (maximal_isotropic_finrank (descendCorrection C hC)
      (descendCorrection_symmetric C hC) (descendCorrection_nondegenerate C hC))

#print axioms isotropic_orthogonal_restrict_kernel
#print axioms isotropic_orthogonal_quotient_finrank
#print axioms isotropic_exists_strict_extension
#print axioms maximal_isotropic_finrank
#print axioms maximal_selfDomain_codim

end D02Weil
