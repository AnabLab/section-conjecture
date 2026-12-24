import SectionConjecture.LogBound.PriceRows.Receiver
import SectionConjecture.LogBound.ReceiverRows.Row

/-!
# The row of a marked receiver comparison

Equation (23.1) and the matched internal row in (23.3), at the
generic phase of §23.4. At each hub sample the value of a receiver
test is the limit, as the hub recedes, of the best values of one
row on a common torus. This is the generic phase theorem of [S],
lines 6640–6797, in the form used by Lemma 23.4 (`thm:actual`).

Each variable of the test reads the coordinate of the common torus
assigned to it. Distinct variables need distinct coordinates. The
pool of hub phases, the winding numbers and the radii are those of
the test.
-/

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open JointPlan RowLaws
open OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison VolumeComparison.PriceSelection PadicSchanuel.LocalWeights

attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited Parameters.finite

variable {k : ℝ} {hk : 2 ≤ k} {b j : ℕ} {a : Suite hk b j} {c : Parameters}
  {I : Type} {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {pool : Fountain p} {u : c.Λ}

namespace FrostTest

variable (g : FrostTest c a pool u) (v : Fin a.n) {N : ℕ} (slot : a.J → Fin N)

/-- The column scalars of a scored test do not vanish. -/
theorem scalar_ne_zero (l : a.C v) : g.w v l ≠ 0 := fun h =>
  (g.scored v).nonzero l (by simp [h])

/-- The row of one receiver test at one hub sample. -/
def row [Nonempty (a.Q v)] (z : Frost c b I p) : Hubs.Row p N :=
  ReceiverRows.row (a.T v) ⟨(a.T v).nonempty.choose, (a.T v).nonempty.choose_spec⟩
    ((price c b u z).1.comp a.ι) (g.w v) g.x (fun l => (g.wind l : ℕ)) slot
    (g.scalar_ne_zero v) (price c b u z).2

/-- **Receiver values as best values.** The hub value of the test
at a sample is the limit of the best values of its row. -/
theorem values_eq [Nonempty (a.Q v)] (hs : Function.Injective slot) (z : Frost c b I p) :
    g.values z v = (g.row v slot z).bestLimit :=
  ReceiverRows.vol_eq (a.T v) _ _ (g.w v) g.x slot (g.scalar_ne_zero v) _ pool g.slot
    g.slot.injective g.wind hs

end FrostTest

end
end SectionConjecture.LogBound.PriceRows
