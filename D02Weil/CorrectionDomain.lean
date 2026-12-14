import D02Weil.BilinearRank
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Quotient.Bilinear

set_option warningAsError true

namespace D02Weil

open LinearMap

universe u

variable {X : Type u} [AddCommGroup X] [Module ℂ X]

noncomputable def descendCorrection (C : LinearMap.BilinForm ℂ X) (hC : C.IsSymm) :
    LinearMap.BilinForm ℂ (X ⧸ LinearMap.ker C) :=
  C.liftQ₂ (LinearMap.ker C) (LinearMap.ker C) le_rfl (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    ext y
    change C y x = 0
    rw [hC.eq y x]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) y)

@[simp]
theorem descendCorrection_mk (C : LinearMap.BilinForm ℂ X) (hC : C.IsSymm) (x y : X) :
    descendCorrection C hC ((LinearMap.ker C).mkQ x) ((LinearMap.ker C).mkQ y) = C x y := rfl

theorem descendCorrection_symmetric (C : LinearMap.BilinForm ℂ X) (hC : C.IsSymm) :
    (descendCorrection C hC).IsSymm := by
  constructor
  intro x y
  obtain ⟨x, rfl⟩ := (LinearMap.ker C).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (LinearMap.ker C).mkQ_surjective y
  simpa only [descendCorrection_mk] using hC.eq x y

theorem descendCorrection_nondegenerate (C : LinearMap.BilinForm ℂ X) (hC : C.IsSymm) :
    (descendCorrection C hC).Nondegenerate := by
  have hl : (descendCorrection C hC).SeparatingLeft := by
    intro x hx
    obtain ⟨x, rfl⟩ := (LinearMap.ker C).mkQ_surjective x
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    apply LinearMap.mem_ker.mpr
    ext y
    simpa only [descendCorrection_mk, LinearMap.zero_apply] using hx ((LinearMap.ker C).mkQ y)
  exact ⟨hl, fun x hx => hl x fun y => (descendCorrection_symmetric C hC).eq x y ▸ hx y⟩

def IsIsotropic (C : LinearMap.BilinForm ℂ X) (W : Submodule ℂ X) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, C x y = 0

def IsSelfDomain (B C : LinearMap.BilinForm ℂ X) (W : Submodule ℂ X) : Prop :=
  (B - C).restrict W = B.restrict W

def IsMaximalSubspace (P : Submodule ℂ X → Prop) (W : Submodule ℂ X) : Prop :=
  P W ∧ ∀ W', W ≤ W' → P W' → W' ≤ W

theorem selfDomain_iff_isotropic (B C : LinearMap.BilinForm ℂ X) (W : Submodule ℂ X) :
    IsSelfDomain B C W ↔ IsIsotropic C W := by
  constructor
  · intro h x hx y hy
    have hxy : B x y - C x y = B x y :=
      DFunLike.congr_fun (DFunLike.congr_fun h (⟨x, hx⟩ : W)) (⟨y, hy⟩ : W)
    exact sub_eq_self.mp hxy
  · intro h
    show (B - C).restrict W = B.restrict W
    ext x y
    change B x y - C x y = B x y
    rw [h x x.property y y.property, sub_zero]

theorem selfDomain_iff_quotient_isotropic (B C : LinearMap.BilinForm ℂ X) (hC : C.IsSymm)
    (W : Submodule ℂ X) :
    IsSelfDomain B C W ↔ IsIsotropic (descendCorrection C hC) (W.map (LinearMap.ker C).mkQ) := by
  rw [selfDomain_iff_isotropic]
  constructor
  · intro h x hx y hy
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy
    simpa only [descendCorrection_mk] using h a ha b hb
  · intro h x hx y hy
    exact h _ (Submodule.mem_map_of_mem hx) _ (Submodule.mem_map_of_mem hy)

theorem maximal_selfDomain_iff_preimage (B C : LinearMap.BilinForm ℂ X) (hC : C.IsSymm)
    (W : Submodule ℂ X) :
    IsMaximalSubspace (IsSelfDomain B C) W ↔
      ∃ S : Submodule ℂ (X ⧸ LinearMap.ker C),
        IsMaximalSubspace (IsIsotropic (descendCorrection C hC)) S ∧
          W = S.comap (LinearMap.ker C).mkQ := by
  let q := (LinearMap.ker C).mkQ
  have hq : Function.Surjective q := (LinearMap.ker C).mkQ_surjective
  have himage (S : Submodule ℂ (X ⧸ LinearMap.ker C)) : (S.comap q).map q = S :=
    Submodule.map_comap_eq_of_surjective hq S
  have hpre (S : Submodule ℂ (X ⧸ LinearMap.ker C)) :
      IsSelfDomain B C (S.comap q) ↔ IsIsotropic (descendCorrection C hC) S := by
    rw [selfDomain_iff_quotient_isotropic B C hC]
    change IsIsotropic (descendCorrection C hC) ((S.comap q).map q) ↔ _
    rw [himage]
  constructor
  · intro ⟨hW, hmax⟩
    let S := W.map q
    have hS : IsIsotropic (descendCorrection C hC) S :=
      (selfDomain_iff_quotient_isotropic B C hC W).mp hW
    have hle : W ≤ S.comap q := Submodule.le_comap_map q W
    have hsat : W = S.comap q := le_antisymm hle (hmax _ hle ((hpre S).mpr hS))
    refine ⟨S, ⟨hS, ?_⟩, hsat⟩
    intro S' hSS' hS'
    have hle' : W ≤ S'.comap q := hle.trans (Submodule.comap_mono hSS')
    have hmap := Submodule.map_mono (f := q) (hmax _ hle' ((hpre S').mpr hS'))
    rwa [himage] at hmap
  · rintro ⟨S, ⟨hS, hmax⟩, rfl⟩
    refine ⟨(hpre S).mpr hS, ?_⟩
    intro W' hWW' hW'
    have hSS' := Submodule.map_mono (f := q) hWW'
    rw [himage] at hSS'
    have hS' := (selfDomain_iff_quotient_isotropic B C hC W').mp hW'
    exact Submodule.map_le_iff_le_comap.mp (hmax _ hSS' hS')

theorem rankOne_leftKernel (C : LinearMap.BilinForm ℂ X) (L : X →ₗ[ℂ] ℂ)
    (hL : L ≠ 0) (hC : ∀ x y, C x y = L x * L y) :
    LinearMap.ker C = LinearMap.ker L := by
  have hy : ∃ y, L y ≠ 0 := by
    by_contra! h
    exact hL (LinearMap.ext h)
  obtain ⟨y, hy⟩ := hy
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    have hxy := DFunLike.congr_fun hx y
    change C x y = 0 at hxy
    simpa only [hC, mul_eq_zero, hy, or_false] using hxy
  · intro hx
    ext z
    simp [hC, hx]

theorem rankOne_maximal_selfDomain_iff (B C : LinearMap.BilinForm ℂ X) (L : X →ₗ[ℂ] ℂ)
    (hC : ∀ x y, C x y = L x * L y) (W : Submodule ℂ X) :
    IsMaximalSubspace (IsSelfDomain B C) W ↔ W = LinearMap.ker L := by
  have hle (U : Submodule ℂ X) : IsSelfDomain B C U ↔ U ≤ LinearMap.ker L := by
    rw [selfDomain_iff_isotropic]
    constructor
    · intro h x hx
      have hxx := h x hx x hx
      simpa [hC, LinearMap.mem_ker, mul_eq_zero] using hxx
    · intro h x hx y _
      rw [hC, LinearMap.mem_ker.mp (h hx), zero_mul]
  constructor
  · intro ⟨hW, hmax⟩
    exact le_antisymm ((hle W).mp hW) (hmax _ ((hle W).mp hW) ((hle _).mpr le_rfl))
  · rintro rfl
    exact ⟨(hle _).mpr le_rfl, fun U _ hU => (hle U).mp hU⟩

theorem orthogonal_finrank [Module.Finite ℂ X] (C : LinearMap.BilinForm ℂ X)
    (hC : C.Nondegenerate) (S : Submodule ℂ X) :
    Module.finrank ℂ (C.orthogonal S) = Module.finrank ℂ X - Module.finrank ℂ S :=
  C.finrank_orthogonal hC S

theorem isotropic_finrank_le_half [Module.Finite ℂ X] (C : LinearMap.BilinForm ℂ X)
    (hC : C.Nondegenerate) (S : Submodule ℂ X) (hS : IsIsotropic C S) :
    Module.finrank ℂ S ≤ Module.finrank ℂ X / 2 := by
  have hle : S ≤ C.orthogonal S := by
    intro x hx
    exact fun y hy => hS y hy x hx
  have h := Submodule.finrank_mono hle
  rw [orthogonal_finrank C hC S] at h
  have htotal := Submodule.finrank_le S
  omega

theorem preimage_finrank_quotient {V : Type u} [AddCommGroup V] [Module ℂ V]
    (q : X →ₗ[ℂ] V) (hq : Function.Surjective q) (S : Submodule ℂ V)
    [Module.Finite ℂ V] :
    Module.finrank ℂ (X ⧸ S.comap q) = Module.finrank ℂ V - Module.finrank ℂ S := by
  let f := S.mkQ.comp q
  have hf : Function.Surjective f := S.mkQ_surjective.comp hq
  have hk : LinearMap.ker f = S.comap q := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hd := (f.quotKerEquivOfSurjective hf).finrank_eq
  rw [hk] at hd
  have hsum := Submodule.finrank_quotient_add_finrank S
  omega

theorem maximal_selfDomain_codim_of_quotient_dim (B C : LinearMap.BilinForm ℂ X)
    (hC : C.IsSymm) [Module.Finite ℂ (X ⧸ LinearMap.ker C)]
    (W : Submodule ℂ X) (hW : IsMaximalSubspace (IsSelfDomain B C) W)
    (hdim : ∀ S : Submodule ℂ (X ⧸ LinearMap.ker C),
      IsMaximalSubspace (IsIsotropic (descendCorrection C hC)) S →
      Module.finrank ℂ S = Module.finrank ℂ (X ⧸ LinearMap.ker C) / 2) :
    Module.finrank ℂ (X ⧸ W) = (Module.finrank ℂ (X ⧸ LinearMap.ker C) + 1) / 2 := by
  obtain ⟨S, hS, rfl⟩ := (maximal_selfDomain_iff_preimage B C hC W).mp hW
  rw [preimage_finrank_quotient _ (LinearMap.ker C).mkQ_surjective, hdim S hS]
  omega

#print axioms descendCorrection_mk
#print axioms descendCorrection_symmetric
#print axioms descendCorrection_nondegenerate
#print axioms selfDomain_iff_quotient_isotropic
#print axioms maximal_selfDomain_iff_preimage
#print axioms rankOne_leftKernel
#print axioms rankOne_maximal_selfDomain_iff
#print axioms orthogonal_finrank
#print axioms isotropic_finrank_le_half
#print axioms maximal_selfDomain_codim_of_quotient_dim

end D02Weil
