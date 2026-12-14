import D02Weil

/-! Proofs of the independently stated comparison targets. -/

open D02Weil
open TauCeti.LFunctions (zetaZeroMult)
open scoped ContDiff

namespace D02Companion

theorem exact_form_summable (f h : WeilTest) : Summable (weilSummand f h) :=
  weilSummand_summable f h

theorem explicit_formula (F : ℝ → ℝ) (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) (he : F.Even) :
    (∑' z : ℂ, (zetaZeroMult z : ℂ) * weilLaplace F z) =
      weilLaplace F 0 + weilLaplace F 1 - ((∑' m, primeTerm F m : ℝ) : ℂ) -
        ((F 0 * Real.log Real.pi : ℝ) : ℂ) + archFrequency F :=
  weil_explicit_formula hc hs he

theorem archimedean_identity (F : ℝ → ℝ) (hc : HasCompactSupport F)
    (hs : ContDiff ℝ ∞ F) (he : F.Even) (h0 : F 0 = 0) :
    archFrequency F = (archSpace F : ℂ) :=
  archFrequency_eq_archSpace hc hs he h0

theorem arbitrary_minor (n : ℕ) :
    ∃ f h : Fin n → WeilTest, (crossGram exactWeilForm f h).det ≠ 0 :=
  exactWeil_has_crossGram_minor n

theorem infinite_rank : Cardinal.aleph0 ≤ bilinRank exactWeilForm :=
  exactWeil_infinite_rank

theorem correction_classification {X : Type u} [AddCommGroup X] [Module ℂ X]
    (B C : LinearMap.BilinForm ℂ X) (hC : C.IsSymm)
    [Module.Finite ℂ (X ⧸ LinearMap.ker C)] :
    (∃! W, IsMaximalSubspace (IsSelfDomain B C) W) ↔
      Module.finrank ℂ (X ⧸ LinearMap.ker C) ≤ 1 :=
  maximal_selfDomain_unique_iff B C hC

theorem finite_codimension_obstruction {T : Type u} [AddCommGroup T] [Module ℂ T]
    (Q : LinearMap.BilinForm ℂ T) (J : T →ₗ[ℂ] T) (hJ : Function.Involutive J)
    (ι : WeilTest →ₗ[ℂ] T) (W : Submodule ℂ WeilTest) [Module.Finite ℂ (WeilTest ⧸ W)]
    (hrealize : ∀ x y : W, Q (ι x) (J (ι y)) = exactWeilForm x y) :
    Cardinal.aleph0 ≤ bilinRank Q :=
  exactWeil_finiteCodim_no_go Q J hJ ι W hrealize

end D02Companion
