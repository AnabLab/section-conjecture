import SectionConjecture.LogBound.SeedEstimates.GradeBins

/-!
# Reading the occupied bins of a seated sample

Trmark 155–220 and trcal 114–189. The two completions of a measured
page only need to agree on the inputs of its seating plan. The dummy
grades outside that plan need no ticket or geometric frame.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds HodgeBounds.DiagramBounds Schanuel Circuit Seating Arena
open scoped Grid Alphabet

/-- Replacing even all the unused grades preserves the specified
sample, with its original presentation and residue pattern. -/
theorem sample_occupied {B : Type} [Finite B] {I : B → Type} [∀ b, Finite (I b)]
    {R : B → ℕ → Type} {N : ℕ} {p : Plan R N} {Y : Type} [AddCommGroup Y]
    {m : SampleProduct I R Y} {k : ℝ} (ready : Ready k m p)
    {A : Arena} (T : ℝ) (x y : BlockStates I R A)
    (same : ∀ b (g : Bin R b), Occupied p b g → x b g.r g.g = y b g.r g.g) :
    m.sample T x = m.sample T y := by
  obtain ⟨e, h⟩ := ready.reset
  apply congrArg m.pat.eval
  rw [h, h]
  have feeds : (fun j => ((p.src I).feed j).emit T x) =
      (fun j => ((p.src I).feed j).emit T y) := by
    funext j
    change Seats B N at j
    rcases j with z | z
    · exact congrArg (run (Equiv.refl (p.M I z))) (same z.1 (p.bin z) ⟨z.2, rfl⟩)
    · rfl
  have emit : (p.src I).emit T x = (p.src I).emit T y :=
    congrArg (fun s : ∀ j : (p.src I).J, A ((p.src I).X j) => packPi s) feeds
  exact congrArg (run e.toEquiv) emit

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
