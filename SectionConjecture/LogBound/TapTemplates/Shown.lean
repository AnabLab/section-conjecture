import SectionConjecture.LogBound.TapTemplates.Pairs
import SectionConjecture.LogBound.TapTemplates.Ports

/-!
# Equivalent row tests, and the tests the origin shows

Facts about the row tests that a point shows (`TapTemplates.Shows`) or that a presentation
represents (`TapTemplates.Represents`), used to compare the tests of a template product with the
full tests of a flag (`blueprint/Proof-TemplateProducts.md` §1).

* `TapTemplates.Shows.congr`, `TapTemplates.Represents.congr`: the row tests of a point or a
  presentation may be replaced by equivalent ones.
* `TapTemplates.shows_hallO`: the origin shows the test at zero alone.
-/

namespace SectionConjecture.LogBound.TapTemplates

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice FlagTests
open Matrix Filter
open PadicSchanuel.LocalWeights
open scoped Classical

section Shows

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {X : Safe C.mood}

/-- A point shows any row tests equivalent to those it shows. -/
theorem Shows.congr {x : Hall C X} {R S : ∀ i, Tests (X i)} (hx : Shows x R)
    (h : ∀ i a u v, R i a u v ↔ S i a u v) : Shows x S := by
  have e : R = S := funext fun i => funext fun a => funext fun u => funext fun v =>
    propext (h i a u v)
  exact e ▸ hx

/-- The origin shows the test at zero alone, with no condition on the register. -/
theorem shows_hallO (C : PriceSystem ι) (X : Safe C.mood) :
    Shows (hallO C X) (fun _ a x y => a = 0 → x = y) := by
  refine ⟨vol_roomO C X, Track.wireAt X 0, (Track.lat_wire_zero ..).symm, ?_⟩
  intro i
  change Reads (Gen.wire (0 * C.step i) (X i)) _
  rw [zero_mul]
  refine ⟨id, ?_, fun _ _ _ => Iff.rfl⟩
  rw [Gen.wire_mat]
  ext i j
  simp [one_apply, probe_apply]

end Shows

/-- A presentation represents any row tests equivalent to those it represents. -/
theorem Represents.congr [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {Z : Frame ι}
    {d : Bulk ι} {p : ValuedPresentation W d Z} {R S : ∀ i, Tests (Z i)} (hp : Represents p R)
    (h : ∀ i a u v, R i a u v ↔ S i a u v) : Represents p S := by
  have e : R = S := funext fun i => funext fun a => funext fun u => funext fun v =>
    propext (h i a u v)
  exact e ▸ hp

end
end SectionConjecture.LogBound.TapTemplates
