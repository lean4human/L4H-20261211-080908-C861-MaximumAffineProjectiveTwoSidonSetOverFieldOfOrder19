import Mathlib

def wishpool_target_prop : Prop :=
  let IsProjectiveTwoSidon : Finset (ZMod 19) → Prop := fun A =>
    ∀ a b c : ZMod 19,
      b ^ 2 - a * c ≠ 0 →
        ((A.powersetCard 2).filter (fun pair =>
          ∃ u ∈ pair, ∃ v ∈ pair,
            u ≠ v ∧ a * u * v + b * (u + v) + c = 0)).card ≤ 2
  ∃ A : Finset (ZMod 19),
    A.card = 6 ∧
      IsProjectiveTwoSidon A ∧
        ∀ B : Finset (ZMod 19), IsProjectiveTwoSidon B → B.card ≤ 6
