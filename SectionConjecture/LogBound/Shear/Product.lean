import SectionConjecture.LogBound.FlagLimits.Sampling
import SectionConjecture.LogBound.Shear.Copies

/-!
# A common pair of measured registers

Sections 16 and 17. The marginal ensembles use the same weights
as the actual product object with its paired labels.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Shear

noncomputable section

open Ranks
open Register (wire sub inc amount)

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]

variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]
variable {u v : ℕ → ℕ} {c : ℕ}
open Active Active.Stage

/-- Both registers in the same arena with the same cap and scale.
The two objects precede all requested restriction tests. -/
structure Two [M : World] [Arith M] [ExactWireKit M]
    (A B : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
    [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)] (u : ℕ → ℕ) (i : ★ ℕ) where
  a : ★ Arena
  t : Temp
  b : RegisterModel (sLog (Active.value u i)) a t
  X : b.Obj (wire (twice A) i)
  Y : b.Obj (wire (twice B) i)

namespace Two

variable [M : World] [Arith M] {i : ★ ℕ}

/-- The product state before testing any subgroups. -/
def combined [ExactWireKit M] (p : Two A B u i) : Register.State u (whole A B) i :=
  ⟨p.b.toValuedLattice, pull (group A B i) (prod p.X p.Y)⟩

/-- Each state has an actual representative for Lemma 15.2. -/
theorem point [DistanceKit M] (q : Two A B u i) :
    Nonempty (FlagLimits.Point q.combined) := by
  obtain ⟨x, hx⟩ := RegisterModel.exists_rep (b := q.b) (pull (group A B i) (prod q.X q.Y))
  exact ⟨q.a, q.t, q.b, _, x, hx, rfl⟩

end Two

/-- Same mean on each side of the inclusion, for all requests
at the chosen stage. -/
structure Product (A B : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
    [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)] (u v : ℕ → ℕ) (c : ℕ) where
  points : ℕ → ∀ q : Stage u v c, Two (M := q.world) A B u q.i
  n : Stage u v c → ℕ
  weight : ∀ q, Fin (n q) → ℝ
  nonneg : ∀ q j, 0 ≤ weight q j
  total : ∀ q, ∑ j, weight q j = 1

namespace Product

variable (P : Product A B u v c)

/-- First-register ensemble for the common lattice or the arc. -/
def left : Register.Ensemble (twice A) u v c where
  points j q := let : World := q.world
                ⟨(P.points j q).b.toValuedLattice, (P.points j q).X⟩
  n := P.n
  weight := P.weight
  nonneg := P.nonneg
  total := P.total

/-- Second-register ensemble on the same weights. -/
def right : Register.Ensemble (twice B) u v c where
  points j q := let : World := q.world
                ⟨(P.points j q).b.toValuedLattice, (P.points j q).Y⟩
  n := P.n
  weight := P.weight
  nonneg := P.nonneg
  total := P.total

/-- Ensemble used to measure the actual geometric flag. -/
def both : Register.Ensemble (whole A B) u v c where
  points j q := let : World := q.world
                (P.points j q).combined
  n := P.n
  weight := P.weight
  nonneg := P.nonneg
  total := P.total

/-- A simultaneous choice of representatives for all subsequent
requests. The choice is independent of reading time. -/
theorem sampling (U : Ultrafilter (Stage u v c)) :
    Nonempty (FlagLimits.Sampling P.both U) := by
  apply FlagLimits.sampling
  refine .of_forall fun q => ?_
  let : World := q.world
  exact ⟨fun j => (P.points j.val q).point.some⟩

/-- The geometric inclusion before the restrictions of Lemma 17.3.
This is one condition on the original objects for each marking. -/
def Compatible (f : ∀ j, B j →+ A j) (q : Stage u v c) : Prop :=
  let : World := q.world
  ∀ j : Fin (P.n q), Arr (twiceMap f q.i) (P.points j.val q).Y (P.points j.val q).X

end Product

end
end SectionConjecture.LogBound.Shear
