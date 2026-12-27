import SectionConjecture.LogBound.PassiveWindows.MarkedSource
import SectionConjecture.LogBound.OperandLetters.AtInfinity

/-!
# One marked source from the pointwise bounds

Trchoice 425–438. Keep the marked terms, the enumeration of the
positions and the scalar companions through the root mean square.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks
open Schanuel.Pairing WindowErrors FinitePanels Volume OperandTests
open scoped Classical

local instance costSky : InterpolationSystem := recovery.sky

attribute [local instance] Arch.nonzero
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open ArchDecay PassiveWindows

variable {m d n : ℕ} {r : Regime} {k : ℝ} {Γ : Type}
  {β ε : ℝ} {z : UnitAddTorus (Fin d)} {X : Γ → ℝ} {op : Operands.{1} n}
  {q : Grouped r k d}

variable {P : ℕ} [NeZero P] {c : ProductDisks.Chart r k P d} {p₀ : Factors c}
    {R : ℝ} (B : OperandLetters.Design)

/-- Simultaneous control on each of the two full arrays of one marking. -/
def controlled (R β : ℝ)
    (a : Terms (B.pair.term R false) (B.pair.term R true) p₀) : Prop :=
  ∀ e : Bool, dist (a.program.output (B.pair.term R e))
    (if e then a.target else a.moving) ≤ β * R

private theorem sum_cost {l : ℕ} (x : Fin l → ℝ) (h : ∀ i, 0 ≤ x i) (h' : ∀ i, x i ≤ β * R) :
    ∑ i, x i ^ 2 ≤ l * (β * R) ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin l, (β * R) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (h i) (h' i) _
    _ = _ := by simp

/-- Pass the pointwise estimates to both root mean squares, using
the chosen representatives in the geometric comparison. -/
def marked [NeZero q.P] {p : ∀ j, Factors (q.v j)}
    (hR : 0 < signal k m)
    (a : ∀ j, Terms (B.pair.term (signal k m) false) (B.pair.term (signal k m) true) (p j))
    (ha : ∀ j, controlled B (signal k m) β (a j))
    (e : Fin n ≃ Fin q.n) (lift : Fin q.m → Γ) (hn : 0 < n)
    (same : prices a e hn hR = op)
    (b : ∀ j, Hall (q.v j).F.C ((q.v j).Y ◇ (p j).q.reg))
    (scale : ∀ j, (q.v j).R = signal k (m + 3))
    (cost : ∑ j, ((p j).program.cost z) ^ 2 ≤ q.m * (ε / 8 * signal k m) ^ 2)
    (scalar : ∑ j, dist (p j).b (b j) ^ 2 ≤ q.m * (ε / 8 * signal k m) ^ 2)
    (geometric : ∑ j, ((a j).geometric (b j) - X (lift j) * signal k m) ^ 2 ≤
      q.m * (ε / 8 * signal k m) ^ 2) :
    MarkedSource q m z X op β ε :=
  ⟨B.α, B.pair.term _ false, B.pair.term _ true, p, a, e, lift, hn, hR, same, b, scale,
    sum_cost _ (fun _ => dist_nonneg) (fun j => ha j false),
    sum_cost _ (fun _ => dist_nonneg) (fun j => ha j true), cost, scalar, geometric⟩

end
end SectionConjecture.LogBound.PriceChange
