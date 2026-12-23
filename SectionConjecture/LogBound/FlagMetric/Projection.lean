import SectionConjecture.LogBound.FlagMetric.Attach
import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Shift

/-!
# Nested coordinates without splitting a group extension

Section 15 (`sec:metric`). The colder coordinates can be treated as
a product of sets. Two charts with the same first projection give
the same length by the entropy formula, even if the remaining
coordinates have different group laws.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

variable [M : World] {a : ★ Arena} {A B C D E : Wire}

/-- Only the projection is prescribed. No identification of the
second coordinate with the kernel as a group is required. -/
@[implicit_reducible] def Projects (e : Chart A B C) (i : Hom A B) : Prop :=
  ☆(∀ z, (e z).1 = A.tr B i z)

/-- Appending a cold label in an internal chart. -/
@[implicit_reducible] def append (t : Temp) (e : Chart A B C) (q : A.Register a) :
    B.Register a := ☆(attach e t.l q)

/-- Projection identities at the internal scale in Lemma 15.2. -/
class ProjectionRules (M : World) : Prop where
  proj {A B C : Wire} {i : Hom A B} {p : Hom B C} {e : Chart A B C} :
    e.Honest i p → Projects e i
  comp {A B C D E : Wire} {i : Hom A B} {j : Hom D A} {e : Chart A B C} {f : Chart D A E} :
    Projects e i → Projects f j → ∃ d : Chart D B (E.prod C),
      Projects d (i.comp j) ∧ ∀ {a : ★ Arena} (t : Temp) (q : D.Register a),
        append t e (append t f q) = append t d q
  same {a : ★ Arena} {A B C D : Wire} {i : Hom A B} {e : Chart A B C} {f : Chart A B D} :
    Projects e i → Projects f i → ∀ (t : Temp) (x : B.Register a),
      temp t (e.left x) = temp t (f.left x)


attribute [local instance] Arena.Facts.holds

open Arena DigitWindows.PairedData in
omit M in
/-- Transfer the projection and regrouping identities to the
same worlds as the paired-register calculus. -/
theorem ProjectionRules.event : ∀ᵂ M, ProjectionRules M := by
  eventually M =>
  refine ⟨?_, ?_, ?_⟩
  all_goals transfer
  · rintro A B C i p e ⟨g, he, _⟩ z
    rw [he]
    rfl
  · intro A B C D E i j e f h g
    refine ⟨refineChart e f, ?_, fun {_} t q => attach_attach e f t.l q⟩
    intro z
    rw [tr_comp]
    exact (g (e z).1).trans (congrArg (D.tr A j) (h z))
  · intro a A B C D i e f h g t x
    rw [gradeQ_length, gradeQ_length, show (fun z => (e z).1) = fun z => (f z).1 from
      funext fun z => (h z).trans (g z).symm]

open ValuedLattice

/-- The first projection alone computes the restriction length
of a represented object. This also works for the composite
coordinates in `ProjectionRules.comp`. -/
theorem Projects.size [Arith M] [ChartKit M] [ProjectionRules M]
    {ρ : ★ ℝ} {t : Temp} {b : RegisterModel ρ a t} {i : Hom A B} {e : Chart A B C}
    (h : Projects e i) (hi : i.Inj) {x : B.Register a} {X : b.Obj B} (hx : b.Rep x X) :
    ValuedLattice.size (pull i X) = zoom (t.unit ρ) (temp t (e.left x)) := by
  obtain ⟨f, hf⟩ := ChartKit.honest hi.ses
  rw [ProjectionRules.same h (ProjectionRules.proj hf)]
  exact (hx.left hf).size

end
end SectionConjecture.LogBound.FlagMetric
