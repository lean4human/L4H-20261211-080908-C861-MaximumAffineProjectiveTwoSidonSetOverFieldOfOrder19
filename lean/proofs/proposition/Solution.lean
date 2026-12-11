-- trureturing-ref: 7447abd4ba80f308e5e2a094f46a3fb312da21ce
import Target
import D5.S3.Arith.FiniteFields.ProjectiveSidon19

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private abbrev admissiblePairs (A : Finset (ZMod 19)) (a b c : ZMod 19) :
    Finset (Finset (ZMod 19)) :=
  (A.powersetCard 2).filter fun pair =>
    ∃ u ∈ pair, ∃ v ∈ pair,
      u ≠ v ∧ a * u * v + b * (u + v) + c = 0

private theorem admissiblePairs_eq_solutionPairs (A : Finset (ZMod 19))
    (a b c : ZMod 19) :
    admissiblePairs A a b c =
      D5.S3.Arith.FiniteFields.ProjectiveSidon.solutionPairs A a b c := by
  classical
  ext pair
  constructor
  · intro hp
    obtain ⟨hpair, u, hu, v, hv, huv, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpair
    have huvPair : ({u, v} : Finset (ZMod 19)) = pair :=
      Finset.eq_of_subset_of_card_le (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hv) (by simp [hcard, Finset.card_pair huv])
    apply D5.S3.Arith.FiniteFields.ProjectiveSidon.mem_solutionPairs.mpr
    exact ⟨u, v, hsub hu, hsub hv, huv, huvPair.symm,
      by simpa only [D5.S3.Arith.FiniteFields.ProjectiveSidon.equation] using heq⟩
  · intro hp
    obtain ⟨u, v, hu, hv, huv, rfl, heq⟩ :=
      D5.S3.Arith.FiniteFields.ProjectiveSidon.mem_solutionPairs.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair huv⟩, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hv
    exact ⟨u, by simp, v, by simp, huv,
      by simpa only [D5.S3.Arith.FiniteFields.ProjectiveSidon.equation] using heq⟩

private theorem targetPredicate_iff (A : Finset (ZMod 19)) :
    (∀ a b c : ZMod 19, b ^ 2 - a * c ≠ 0 →
      (admissiblePairs A a b c).card ≤ 2) ↔
      D5.S3.Arith.FiniteFields.ProjectiveSidon19.IsProjectiveTwoSidon A := by
  constructor
  · intro h a b c hdisc
    change (D5.S3.Arith.FiniteFields.ProjectiveSidon.solutionPairs A a b c).card ≤ 2
    rw [← admissiblePairs_eq_solutionPairs]
    exact h a b c hdisc
  · intro h a b c hdisc
    rw [admissiblePairs_eq_solutionPairs]
    exact h a b c hdisc

theorem wishpool_solution : wishpool_target_prop := by
  change ∃ A : Finset (ZMod 19), A.card = 6 ∧
    (∀ a b c : ZMod 19, b ^ 2 - a * c ≠ 0 → (admissiblePairs A a b c).card ≤ 2) ∧
    ∀ B : Finset (ZMod 19),
      (∀ a b c : ZMod 19, b ^ 2 - a * c ≠ 0 →
        (admissiblePairs B a b c).card ≤ 2) → B.card ≤ 6
  obtain ⟨hcard, hsidon, hmax⟩ :=
    D5.S3.Arith.FiniteFields.ProjectiveSidon19.result
  refine ⟨{0, 1, 2, 3, 4, 9}, hcard, (targetPredicate_iff _).mpr hsidon, ?_⟩
  intro B hB
  exact hmax B ((targetPredicate_iff B).mp hB)
