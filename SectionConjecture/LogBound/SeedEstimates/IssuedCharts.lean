import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Pattern

/-!
# The two charts of the issued moving subquotient

Trmark 298–318 and 372–378, trwindow 92–116. Choose both cyclic charts on
the finite instruction. At an observation the maps to the common quotient
can have different coordinates. Only the maps have to commute. No comparison
of the chosen sections in the two sets of coordinates is required.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open Grid
open Nonstandard DigitWindows Wire Wire.Register ValuedLattice
open scoped Grid Alphabet

namespace IssuedCharts

/-- The two gradings at the given subquotient, before evaluating a song. -/
def Presents (A B C : PairedData) (q : A.W →+ C.W) (i : B.W →+ C.W)
    (φ : DigitWindows.Pattern A.X B.X) : Prop :=
  ∃ (e : A.X ≃ (kernelW A C q).X × C.X)
    (f : C.X ≃ B.X × (cokernelW B C i).X),
    ChartCompatibility (kernelW A C q) A C e q.ker.subtype q ∧
    ChartCompatibility B C (cokernelW B C i) f i (coutW B C i) ∧
    ∀ (a : Arena) (x : a A.X), φ.eval x = Arena.gradeQ f (Arena.gradeK e x)

open DigitWindows.PairedData in
private theorem chart (A B C : PairedData) (i : A.W →+ B.W) (p : B.W →+ C.W)
    (hi : Function.Injective i) (he : Function.Exact i p) (hp : Function.Surjective p) :
    ∃ e : B.X ≃ A.X × C.X, ChartCompatibility A B C e i p := by
  obtain ⟨e, g, u, v⟩ := exists_goodChart_of_exact (B.tr C p) (A.tr B i)
    ((injective_tr ..).mpr hp) ((surjective_tr ..).mpr hi) (exact_tr A B C he)
  exact ⟨e, g, v.symm, u.symm⟩

/-- No embedding, arena or sampled angles enter this choice. -/
theorem issue (A B C : PairedData) (q : A.W →+ C.W) (i : B.W →+ C.W)
    (hq : Function.Surjective q) (hi : Function.Injective i) :
    ∃ φ, Presents A B C q i φ := by
  obtain ⟨e, he⟩ := chart (kernelW A C q) A C q.ker.subtype q Subtype.val_injective
    (AddMonoidHom.exact_iff.mpr (AddSubgroup.range_subtype _).symm) hq
  obtain ⟨f, hf⟩ := chart B C (cokernelW B C i) i (coutW B C i) hi
    (fun x => QuotientAddGroup.eq_zero_iff x) (QuotientAddGroup.mk'_surjective _)
  exact ⟨{ L := (kernelW A C q).X, B := C.X, R := (cokernelW B C i).X
           left := e, right := f, good_left := he.choose, good_right := hf.choose },
    e, f, he, hf, fun _ _ => rfl⟩

/-- Keep the very same charts when passing to a stage. -/
private theorem charts : ∀ᵂ M, ∀ {A B C : Wire} (q : Hom A C) (i : Hom B C)
    (φ : Grid.Pattern A B), ☆(Presents A B C q i φ) →
    ∃ (e : Chart q.kernel A C) (f : Chart B C i.cokernel),
      e.Honest q.kin q ∧ f.Honest i i.cout ∧
      ∀ (a : ★Arena) (x : A.Register a), φ.eval x = f.left (e.right x) := by
  eventually M =>
  transfer
  exact fun _ _ _ h => h

/-- Read the issued pattern in the observed coordinates. The two squares
use the same intervening map h. This comparison is valid simultaneously
for all representatives, including different markings of a repeated slot. -/
theorem observed : ∀ᵂ M, ∀ [Arith M] [ChartKit M]
    {A B C A' B' : Wire} (q : Hom A C) (i : Hom B C)
    (φ : Grid.Pattern A B), ☆(Presents A B C q i φ) →
    ∀ (d : DropSpec A' B') (s : Hom A A') (t : Hom B B') (h : Hom C d.via),
      h.Inj → h.comp q = d.q.comp s → h.comp i = d.i.comp t →
      ∀ {ρ : ★ℝ} {a : ★Arena} {τ : Temp} {b : RegisterModel ρ a τ}
        {x : A.Register a} {X : b.Obj A}, b.Rep x X →
        b.Rep (φ.eval x) (pull t (residue d (push s X))) := by
  eventually M =>
  intro _ _ A B C A' B' q i φ hp d s t h inj left right ρ a τ b x X hx
  obtain ⟨e, f, he, hf, ev⟩ := ‡charts q i φ hp
  rw [ev a x, residue, ← push_comp, ← left, push_comp, ← pull_comp, ← right,
    pull_comp, pull_push inj]
  exact (hx.right he).left hf

end IssuedCharts
end SectionConjecture.LogBound.SeedEstimates.M5
