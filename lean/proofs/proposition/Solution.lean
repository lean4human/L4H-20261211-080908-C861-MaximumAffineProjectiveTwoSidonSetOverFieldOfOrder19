-- trureturing-ref: e9f306d23b3c52f8cd5108ce0dcfc77de5d68c38
import Target
import D5.S3.Arith.FiniteFields.ProjectiveSidon19

private abbrev affineProjectiveTwoSidon19 (A : Finset (ZMod 19)) : Prop :=
  ∀ a b c : ZMod 19,
    b ^ 2 - a * c ≠ 0 →
      ((A.powersetCard 2).filter (fun pair =>
        ∃ u ∈ pair, ∃ v ∈ pair,
          u ≠ v ∧ a * u * v + b * (u + v) + c = 0)).card ≤ 2

private theorem predicateAgreement (A : Finset (ZMod 19)) :
    affineProjectiveTwoSidon19 A ↔
      D5.S3.Arith.FiniteFields.ProjectiveSidon19.IsProjectiveTwoSidon A := by
  unfold affineProjectiveTwoSidon19
    D5.S3.Arith.FiniteFields.ProjectiveSidon19.IsProjectiveTwoSidon
    D5.S3.Arith.FiniteFields.ProjectiveSidon.IsProjectiveTwoSidon
  first
  | rfl
  | constructor <;> intro h a b c hDisc <;>
      have hCount := h a b c (by simpa only [pow_two] using hDisc) <;>
      first
      | exact hCount
      | refine le_trans (Finset.card_le_card ?_) hCount
        intro pair hp
        try change pair ∈ Finset.filter _ _ at hp
        try change pair ∈ Finset.filter _ _
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset,
          pow_two] at hp ⊢
        aesop

theorem wishpool_solution : wishpool_target_prop := by
  change ∃ A : Finset (ZMod 19), A.card = 6 ∧ affineProjectiveTwoSidon19 A ∧
    ∀ B : Finset (ZMod 19), affineProjectiveTwoSidon19 B → B.card ≤ 6
  have h := D5.S3.Arith.FiniteFields.ProjectiveSidon19.result
  refine ⟨({0, 1, 2, 3, 4, 9} : Finset (ZMod 19)), h.1,
    (predicateAgreement _).mpr h.2.1, ?_⟩
  intro B hB
  exact h.2.2 B ((predicateAgreement B).mp hB)
