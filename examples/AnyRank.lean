import D02Weil

set_option warningAsError true

open D02Weil

-- Change 100 to any proposed finite upper bound.
example : ∃ f h : Fin (100 + 1) → WeilTest, (crossGram exactWeilForm f h).det ≠ 0 :=
  exactWeil_has_crossGram_minor (100 + 1)

example (r : ℕ) : (r : Cardinal) < bilinRank exactWeilForm := by
  obtain ⟨f, h, hdet⟩ := exactWeil_has_crossGram_minor (r + 1)
  have hr : (r : Cardinal) < ((r + 1 : ℕ) : Cardinal) := by exact_mod_cast Nat.lt_succ_self r
  exact hr.trans_le (crossGram_rank_lower_bound exactWeilForm f h hdet)
