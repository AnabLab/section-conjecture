import SectionConjecture.LogBound.SeedEstimates.ReadGraph

/-!
# The final output on the measured band

Trmark 372–378. The measured diagram ends at the displayed lattice.
The comparison of the two relations uses the marked return there.
Pull its action through the residue before restoring the band.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid Wire Wire.Register ValuedLattice

variable [M : World] [Arith M] [BandRules M] [GraphKit M]
    {a : ★ Arena} {t : Temp} {k β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog k) a t} {d : Measure k β v N b.toValuedLattice} {K : Band}
    {A X Y C : Wire} {i L : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    {s : Hom A A} {P : GL i (★ℤ_[2])} {x : L → A.Register a}
    {T : L → Case i} {G : L → GL i (★ℚ_[2])} {code : ★(X.W → Y.W → Prop)}

/-- Use the root action on the right of the diagonal comparison. The same
drop works at every label of the marked occurrence. -/
theorem ReadsGraph.at_root (q : Hom X C) (j : Hom Y C) (p : Hom A C)
    (u : Hom (K.line i) C) (hq : SameHom p q) (hj : SameHom u j)
    (rel : ☆(∀ x y, code x y ↔ q x = j y))
    (r : ReadsGraph d K s P 1 code x T G) (lim : ∀ l, Both Limited (G l)) :
    ∃ δ : DropSpec A (K.line i),
      (∀ x y, p x = u y ↔ δ.q (s x) = δ.i (K.pMap P.val y)) ∧
      ∀ l, Live (sLog k) t (x l) ∧
        pull (K.pMap P.val) (residue δ (b.obj (x l))) =
          untwist (G l * dyGL P) (d.run K (T l)) := by
  obtain ⟨δ, e, read⟩ := r.observation q j p u hq hj rel
  refine ⟨δ, e, fun l => ⟨(read l).1, ?_⟩⟩
  rw [(read l).2, untwist_mul (lim l) (dy_both P), untwist_dy]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
