import D02Weil.MaximalIsotropic

set_option warningAsError true

namespace D02Weil

open LinearMap

universe u

variable {X : Type u} [AddCommGroup X] [Module ℂ X]

noncomputable def rankTwoCorrection (l₁ l₂ : X →ₗ[ℂ] ℂ) : LinearMap.BilinForm ℂ X :=
  LinearMap.mk₂ ℂ (fun x y => l₁ x * l₁ y + l₂ x * l₂ y)
    (by intros; simp [add_mul]; ring)
    (by intros; simp [mul_add]; ring)
    (by intros; simp [mul_add]; ring)
    (by intros; simp [mul_add]; ring)

@[simp]
theorem rankTwoCorrection_apply (l₁ l₂ : X →ₗ[ℂ] ℂ) (x y : X) :
    rankTwoCorrection l₁ l₂ x y = l₁ x * l₁ y + l₂ x * l₂ y := rfl

theorem pair_surjective_of_independent (l₁ l₂ : X →ₗ[ℂ] ℂ)
    (h : ∀ a b : ℂ, a • l₁ + b • l₂ = 0 → a = 0 ∧ b = 0) :
    Function.Surjective (l₁.prod l₂) := by
  apply LinearMap.dualMap_injective_iff.mp
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  have hφ0 := LinearMap.mem_ker.mp hφ
  have hrepr (a b : ℂ) : φ (a, b) = φ (1, 0) * a + φ (0, 1) * b := by
    calc
      _ = φ (a • ((1, 0) : ℂ × ℂ) + b • ((0, 1) : ℂ × ℂ)) := by congr 1; simp
      _ = _ := by
        rw [map_add, map_smul, map_smul]
        change a * φ (1, 0) + b * φ (0, 1) = _
        ring
  have hr : φ (1, 0) • l₁ + φ (0, 1) • l₂ = 0 := by
    ext x
    have hx := DFunLike.congr_fun hφ0 x
    change φ (l₁ x, l₂ x) = 0 at hx
    rw [hrepr] at hx
    exact hx
  have ⟨h₁, h₂⟩ := h _ _ hr
  apply LinearMap.ext
  intro ⟨a, b⟩
  rw [hrepr, h₁, h₂]
  simp

theorem rankTwo_leftKernel (l₁ l₂ : X →ₗ[ℂ] ℂ) (hL : Function.Surjective (l₁.prod l₂)) :
    LinearMap.ker (rankTwoCorrection l₁ l₂) = LinearMap.ker l₁ ⊓ LinearMap.ker l₂ := by
  obtain ⟨y₁, hy₁⟩ := hL (1, 0)
  obtain ⟨y₂, hy₂⟩ := hL (0, 1)
  have h₁ : l₁ y₁ = 1 ∧ l₂ y₁ = 0 := ⟨congrArg Prod.fst hy₁, congrArg Prod.snd hy₁⟩
  have h₂ : l₁ y₂ = 0 ∧ l₂ y₂ = 1 := ⟨congrArg Prod.fst hy₂, congrArg Prod.snd hy₂⟩
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · intro hx
    simpa [h₁, h₂] using And.intro (DFunLike.congr_fun hx y₁) (DFunLike.congr_fun hx y₂)
  · rintro ⟨h₁, h₂⟩
    ext y
    simp [h₁, h₂]

theorem rankTwo_correction_rank (l₁ l₂ : X →ₗ[ℂ] ℂ) (hL : Function.Surjective (l₁.prod l₂)) :
    bilinRank (rankTwoCorrection l₁ l₂) = 2 := by
  have hk : LinearMap.ker (l₁.prod l₂) = LinearMap.ker l₁ ⊓ LinearMap.ker l₂ := by
    ext x
    simp [LinearMap.mem_ker]
  rw [bilinRank_eq_rank_quotient_leftKernel, rankTwo_leftKernel l₁ l₂ hL, ← hk]
  have h := ((l₁.prod l₂).quotKerEquivOfSurjective hL).lift_rank_eq
  simpa [← Module.finrank_eq_rank, Module.finrank_prod] using h

noncomputable def witnessPlane (l₁ l₂ : X →ₗ[ℂ] ℂ) (c : ℂ) : Submodule ℂ X :=
  LinearMap.ker (l₁ - c • l₂)

theorem witnessPlane_mem (l₁ l₂ : X →ₗ[ℂ] ℂ) (c : ℂ) (x : X) :
    x ∈ witnessPlane l₁ l₂ c ↔ l₁ x = c * l₂ x := by
  simp only [witnessPlane, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, sub_eq_zero]

theorem witnessPlane_maximal (B : LinearMap.BilinForm ℂ X) (l₁ l₂ : X →ₗ[ℂ] ℂ)
    (hL : Function.Surjective (l₁.prod l₂)) (c : ℂ) (hc : c ^ 2 = -1) :
    IsMaximalSubspace (IsSelfDomain B (rankTwoCorrection l₁ l₂)) (witnessPlane l₁ l₂ c) := by
  let W := witnessPlane l₁ l₂ c
  have hm (x : X) (hx : x ∈ W) := (witnessPlane_mem l₁ l₂ c x).mp hx
  constructor
  · rw [selfDomain_iff_isotropic]
    intro x hx y hy
    rw [rankTwoCorrection_apply, hm x hx, hm y hy]
    calc
      _ = (c ^ 2 + 1) * l₂ x * l₂ y := by ring
      _ = 0 := by simp [hc]
  · intro U hWU hU x hx
    obtain ⟨y, hy⟩ := hL (c, 1)
    have h₁ : l₁ y = c := congrArg Prod.fst hy
    have h₂ : l₂ y = 1 := congrArg Prod.snd hy
    have hyW : y ∈ W := (witnessPlane_mem ..).mpr (by rw [h₁, h₂, mul_one])
    have h := (selfDomain_iff_isotropic ..).mp hU x hx y (hWU hyW)
    rw [rankTwoCorrection_apply, h₁, h₂, mul_one] at h
    apply (witnessPlane_mem ..).mpr
    linear_combination -c * h + l₁ x * hc

theorem witnessPlane_codim (l₁ l₂ : X →ₗ[ℂ] ℂ) (hL : Function.Surjective (l₁.prod l₂)) (c : ℂ) :
    Module.finrank ℂ (X ⧸ witnessPlane l₁ l₂ c) = 1 := by
  let f := l₁ - c • l₂
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨x, hx⟩ := hL (a, 0)
    refine ⟨x, ?_⟩
    have h₁ : l₁ x = a := congrArg Prod.fst hx
    have h₂ : l₂ x = 0 := congrArg Prod.snd hx
    simp [f, h₁, h₂]
  change Module.finrank ℂ (X ⧸ LinearMap.ker f) = 1
  rw [(f.quotKerEquivOfSurjective hf).finrank_eq, Module.finrank_self]

theorem witnessPlanes_intersection (l₁ l₂ : X →ₗ[ℂ] ℂ) :
    witnessPlane l₁ l₂ Complex.I ⊓ witnessPlane l₁ l₂ (-Complex.I) =
      LinearMap.ker l₁ ⊓ LinearMap.ker l₂ := by
  ext x
  simp only [Submodule.mem_inf, witnessPlane_mem, LinearMap.mem_ker]
  constructor
  · rintro ⟨hp, hm⟩
    have h : (2 * Complex.I) * l₂ x = 0 := by linear_combination hm - hp
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hl := (mul_eq_zero.mp h).resolve_left h2I
    exact ⟨by simpa [hl] using hp, hl⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

theorem witnessPlane_strict (l₁ l₂ : X →ₗ[ℂ] ℂ) (hL : Function.Surjective (l₁.prod l₂)) (c : ℂ) :
    LinearMap.ker l₁ ⊓ LinearMap.ker l₂ < witnessPlane l₁ l₂ c := by
  obtain ⟨x, hx⟩ := hL (c, 1)
  have hl₁ : l₁ x = c := congrArg Prod.fst hx
  have hl₂ : l₂ x = 1 := congrArg Prod.snd hx
  have hxW : x ∈ witnessPlane l₁ l₂ c := (witnessPlane_mem ..).mpr (by rw [hl₁, hl₂, mul_one])
  refine lt_of_le_of_ne ?_ ?_
  · intro y hy
    exact (witnessPlane_mem ..).mpr (by simp [LinearMap.mem_ker.mp hy.1, LinearMap.mem_ker.mp hy.2])
  · intro heq
    have h : x ∈ LinearMap.ker l₁ ⊓ LinearMap.ker l₂ := heq.symm ▸ hxW
    exact one_ne_zero (hl₂.symm.trans (LinearMap.mem_ker.mp h.2))

theorem witnessPlanes_distinct (l₁ l₂ : X →ₗ[ℂ] ℂ) (hL : Function.Surjective (l₁.prod l₂)) :
    witnessPlane l₁ l₂ Complex.I ≠ witnessPlane l₁ l₂ (-Complex.I) := by
  intro h
  have heq := witnessPlanes_intersection l₁ l₂
  rw [← h, inf_idem] at heq
  exact (witnessPlane_strict l₁ l₂ hL Complex.I).ne heq.symm

#print axioms rankTwo_correction_rank
#print axioms witnessPlane_maximal
#print axioms witnessPlane_codim
#print axioms witnessPlanes_intersection
#print axioms witnessPlane_strict
#print axioms witnessPlanes_distinct

end D02Weil
