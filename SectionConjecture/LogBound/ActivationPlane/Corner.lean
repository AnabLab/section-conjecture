import SectionConjecture.LogBound.ActivationPlane.Join

/-!
# The opposite edges and the two defects

[A, §F.8, (F4)], Appendix A, §23.8. Recover the two
upper edges in the order square and the numerical equations
of the complementary activation theorem.
-/

namespace SectionConjecture.LogBound.ActivationPlane

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Schanuel.Circuit Schanuel.CAT
open Filter Topology Arena
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {t : Therm}
variable {m : ∀ i, Meter (B.arena i)}

open FullBand
variable {u z w : ComplexBand B t Unit}
variable {a : Activation B}

/-- Transfer a saturation equality to the opposite edge. -/
theorem opposite {x : ComplexBand B t Unit} (h : z ⊓ w = u)
    (g : z ⊔ w = x) (hp : x.Pure) (hz : Activation.Edge u z) :
    Activation.Edge w x := by
  refine ⟨hp, g ▸ le_sup_right, ?_, ?_⟩
  · rw [← g, ← D_via_sup, D_via_inf, h, hz.length]
  · rw [← g, sq_opposite, h, hz.sq]

/-- The upper edge above the negative activation. -/
theorem right_edge (ha : a.ActivatedSeed K) (hw : 0 < t.width) :
    Activation.Edge (a.N t) (a.RC t) :=
  opposite (meet ha hw) (join ha hw)
    ((doubled (SeedGrid.real_edge ha hw)).pure (SeedGrid.marker B t).2.pure)
    (SeedGrid.plus_edge ha hw)

/-- The upper edge above the positive activation. -/
theorem up_edge (ha : a.ActivatedSeed K) (hw : 0 < t.width) :
    Activation.Edge (a.P t) (a.RC t) :=
  opposite ((inf_comm ..).trans (meet ha hw)) ((sup_comm ..).trans (join ha hw))
    ((doubled (SeedGrid.real_edge ha hw)).pure (SeedGrid.marker B t).2.pure)
    (SeedGrid.minus_edge ha hw)

/-- Both order defects and the squared length of the other
diagonal in the activation diamond. -/
theorem readings (ha : a.ActivatedSeed K) (hw : 0 < t.width) :
    (a.P t).D (a.N t) = algebraMap ℝ _ t.width ∧
    (a.N t).D (a.P t) = algebraMap ℝ _ t.width ∧
    (a.N t).sq (a.P t) = algebraMap ℝ _ (2 * t.width ^ 2) := by
  have p := SeedGrid.plus_edge ha hw
  have n := SeedGrid.minus_edge ha hw
  rw [D_via_inf, D_via_inf (a.N t), sq_via_inf, inf_comm (a.N t), meet ha hw]
  exact ⟨p.length, n.length, by rw [p.sq, n.sq, two_mul, map_add]⟩

end
end SectionConjecture.LogBound.ActivationPlane
