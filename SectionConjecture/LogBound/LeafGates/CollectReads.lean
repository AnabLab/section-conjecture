import SectionConjecture.LogBound.LeafGates.Reading

/-!
# Evaluation of a collected page at a fixed complex port

Trmean 37–109 and trmark 119–145. Evaluate at the same point for
every shot. Keep the prescribed complex units in both directions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

variable [Digit] {ι : Type} {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X]
    {p : Pile} (K : ArithmeticPlans ι) (i : ι)
    {J F : Type} [Fintype J] [Field F]

/-- Reading each shot and its inverse gives the two readings of
the whole page, using the same assembly on the complex side. -/
theorem collect_reads_at (r : Port J F .arch) (g : Tags K i P (Puiseux J F))
    (v : Tags K i P ℂ) (x : SeedLeaf P X p)
    (h : ∀ j, Reads r (g j) (v j).val (v j).inv) :
    Reads r (collect K i g x) (collect K i v x).val (collect K i v x).inv := by
  induction x with
  | known =>
    rw [collect, collect]
    exact Reads.one
  | shot j e =>
    rw [collect, collect]
    exact (h j).relabel _
  | tensor a b ha hb =>
    rw [collect, collect]
    exact (ha.tensor hb).relabel _
  | perm e a ha =>
    rw [collect, collect]
    exact ha.relabel _

end
end SectionConjecture.LogBound.LeafGates
