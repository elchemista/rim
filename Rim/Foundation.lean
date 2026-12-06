import Rim.Foundation.Countermodels
import Rim.Foundation.Observation

namespace Rim.Foundation

theorem finite_model : Valid (Countermodels.protocol .regular) := by
  intro law
  cases law
  · exact Countermodels.regular_individuation
  · exact Countermodels.regular_constitution
  · exact Countermodels.regular_continuity
  · exact Countermodels.regular_composition

theorem finite_countermodel (missing : Law) :
    ∃ variant, (∀ law, law ≠ missing → law.Holds (Countermodels.protocol variant)) ∧
      ¬ missing.Holds (Countermodels.protocol variant) := by
  cases missing with
  | individuation =>
    obtain ⟨fails, constitution, continuity, composition⟩ := Countermodels.individuation_witness
    refine ⟨.unrequestedConfirmation, ?_, fails⟩
    intro law distinct
    cases law
    · exact (distinct rfl).elim
    · exact constitution
    · exact continuity
    · exact composition
  | constitution =>
    obtain ⟨individuation, fails, continuity, composition⟩ := Countermodels.constitution_witness
    refine ⟨.prematureActivation, ?_, fails⟩
    intro law distinct
    cases law
    · exact individuation
    · exact (distinct rfl).elim
    · exact continuity
    · exact composition
  | continuity =>
    obtain ⟨individuation, constitution, fails, composition⟩ := Countermodels.continuity_witness
    refine ⟨.reusedEpisode, ?_, fails⟩
    intro law distinct
    cases law
    · exact individuation
    · exact constitution
    · exact (distinct rfl).elim
    · exact composition
  | composition =>
    obtain ⟨individuation, constitution, continuity, fails⟩ := Countermodels.composition_witness
    refine ⟨.crossKeyGuard, ?_, fails⟩
    intro law distinct
    cases law
    · exact individuation
    · exact constitution
    · exact continuity
    · exact (distinct rfl).elim

/-- Among subsets of the four laws, a law follows exactly when it is included. -/
theorem entails_iff_included (assumptions : Law → Prop) (conclusion : Law) :
    Entails assumptions conclusion ↔ assumptions conclusion := by
  apply entails_iff_of_countermodels _ assumptions conclusion
  intro missing
  obtain ⟨variant, rest, fails⟩ := finite_countermodel missing
  exact ⟨Countermodels.State, Bool, Bool, Countermodels.protocol variant, rest, fails⟩

/-- Every proper subset admits a finite protocol that satisfies the retained laws
    and violates the full specification. -/
theorem proper_subset_insufficient (assumptions : Law → Prop)
    {missing : Law} (absent : ¬ assumptions missing) :
    ∃ variant, (∀ law, assumptions law → law.Holds (Countermodels.protocol variant)) ∧
      ¬ Valid (Countermodels.protocol variant) := by
  obtain ⟨variant, rest, fails⟩ := finite_countermodel missing
  refine ⟨variant, ?_, fun valid => fails (valid missing)⟩
  exact fun law included => rest law (fun same => absent (same ▸ included))

end Rim.Foundation
