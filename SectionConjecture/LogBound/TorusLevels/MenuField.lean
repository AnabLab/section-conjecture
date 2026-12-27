import SectionConjecture.LogBound.FullRows.PointRows
import SectionConjecture.LogBound.TorusLevels.FareTable

/-!
# A field for every stationary marking of a finite menu

Trchoice 22–28. This field can be included in the input of ordered_field.
It is fixed before the replicas and is common to both expansions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots.FareMenu

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open MarkedCharts MovingGates

variable {Z : Type} [Fintype Z] (m : FareMenu Z)

/-- One number field for all the stationary markings, independently of
which of them will occur in the later letters. -/
theorem seed_field :
    ∃ V : IntermediateField ℚ qbar, FiniteDimensional ℚ V ∧
      ∀ {F : Type} [Field F] (φ : F →+* qbar), (V : Set qbar) ⊆ Set.range φ →
        ∀ a : SeedTable, a.toSeedBase ∈ Set.range m.seed →
          ∀ i y j, ((a.γ i).1 y).coeff j ∈ Set.range φ := by
  obtain ⟨V, hV, h, -, -⟩ := FullRows.exists_field_points (T := m.B)
    (S := fun b => (m.seed b).S) (fun b => (m.seed b).M) (fun b => (m.seed b).W)
    (fun b => (m.seed b).route) (fun b => TateSeeds.fibre (m.seed b).W)
    (fun _ => ⟨⊥, inferInstance, fun _ _ _ => by simp [TateSeeds.fibre]⟩) 1
  refine ⟨V, hV, ?_⟩
  intro F _ φ hc a ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨g, rfl⟩ := (m.seed b).covers a hb
  exact fun i y j => hc (h b ((m.seed b).atMark g).γ i y j)

end SectionConjecture.LogBound.OperandSheets.HSlots.FareMenu
end
