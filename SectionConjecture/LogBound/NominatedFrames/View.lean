import SectionConjecture.LogBound.NominatedFrames.Chart

/-!
# Read one diagram in any nominated frame

Lemma 20.2 (`lem:nominated`). Pull the restriction back on the
unreduced module. Make both quotient changes after the restriction,
so that no chosen quotient basis has to lift to a symmetry.
-/

namespace SectionConjecture.LogBound.NominatedFrames

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A L : Type} [AddCommGroup A] [Field L]
    {Y : A} {y : S.Q → Lˣ}

variable {I : Type} (E : Z.duplicate.α ≃ I × S.Pin) (R : Ingress Z K h d)
  (r a b : Chart Z K h S Y y)

/-- The raw restriction in the new basis. -/
def allowed : AddSubgroup (Columns Z.moving.α K) :=
  R.allowed.comap (a.raw r).toAddMonoidHom

/-- Restriction followed by return to the original coordinates. -/
def pull : allowed R r a ≃+ R.allowed :=
  Carries.restrict (e := a.raw r) fun _ => Iff.rfl

/-- View the same moving wires with the selected raw coordinates and
the selected polynomial and torus markings. -/
def view : Ingress Z K h d where
  allowed := allowed R r a
  poly := ((r.frame a).act d).toAddMonoidHom.comp (R.poly.comp (pull R r a).toAddMonoidHom)
  coeff := (TorusActions.copies S E r.torus a.torus).toAddMonoidHom.comp
    (R.coeff.comp (pull R r a).toAddMonoidHom)
  onto := ((r.frame a).act d).surjective.comp (R.onto.comp (pull R r a).surjective)

/-- On allowed inputs, the unreduced change of basis is exact. -/
theorem carries : Carries (a.raw b) (allowed R r a) (allowed R r b) := by
  intro x
  change b.raw r (a.raw b x) ∈ R.allowed ↔ a.raw r x ∈ R.allowed
  rw [Chart.across]

/-- The corresponding inputs represent one element of the original diagram. -/
theorem underlying (x : allowed R r a) :
    pull R r b ((carries R r a b).restrict x) = pull R r a x :=
  Subtype.ext (a.across b r x.val)

end
end SectionConjecture.LogBound.NominatedFrames
