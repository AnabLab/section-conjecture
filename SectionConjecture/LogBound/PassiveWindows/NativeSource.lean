import SectionConjecture.LogBound.PassiveWindows.Native

/-!
# Native source measurements on the chosen charts

Theorem 19.1, Appendix A and Proof-NativePanel §§2–3. The program and
realization estimates are made on the very charts that passed the phase test.
The two compilation errors are checked on full programs before passing to windows.
-/

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks
open Schanuel.Pairing WindowErrors FinitePanels Volume OperandTests
open scoped Classical

local instance sourceInterpolation : InterpolationSystem := recovery.sky

attribute [local instance] Arch.nonzero
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {h D m d n : ℕ} {r : Regime} {k : ℝ}
  {Q : Request h D × Test → Grouped r k d} {i : Request h D × Test}
  {β ε η : ℝ} {z : UnitAddTorus (Fin d)} {x : Fin n → ℝ} {op : Operands.{1} n}

/-- The two terms of the unstruck source program, the order of the marked windows
and the calibration of the scalar point. Both the program and the chart phase
are evaluated at the original rotation. -/
structure NativeSource (q : Grouped r k d) (m : ℕ) (z : UnitAddTorus (Fin d))
    (x : Fin n → ℝ) (op : Operands.{1} n) (β ε : ℝ) where
  [nz : NeZero q.P]
  α : Type
  u : Term α
  v : Term α
  p : ∀ j, Factors (q.v j)
  a : ∀ j, Terms u v (p j)
  e : Fin n ≃ Fin q.n
  hn : 0 < n
  hr : 0 < signal k m
  same : prices a e hn hr = op
  b : ∀ j, Hall (q.v j).F.C ((q.v j).Y ◇ (p j).q.reg)
  scale : ∀ j, (q.v j).R = signal k (m + 3)
  first : ∑ j, dist ((a j).program.output u) (a j).moving ^ 2 ≤ q.m * (β * signal k m) ^ 2
  second : ∑ j, dist ((a j).program.output v) (a j).target ^ 2 ≤ q.m * (β * signal k m) ^ 2
  cost : ∑ j, ((p j).program.cost z) ^ 2 ≤ q.m * (ε / 8 * signal k m) ^ 2
  scalar : Flags.rms (fun l => let j := (q.order (e l)).1
    dist (p j).b (b j) / signal k m) ≤ ε / 8
  geometric : Flags.rms ((fun l => let j := (q.order (e l)).1
    (a j).geometric (b j) / signal k m) - x) ≤ ε / 8

/-- The full program pays the two compilation errors at the original divisor.
The native panel contributes the one doubled phase cost. -/
theorem NativeSource.measured (w : NativeSource (Q i) m z x op β ε)
    (hη : 0 < η) (he : r.ε ≤ Book.accuracy (η / 2) (5 * Request.count h D))
    (hε : η ≤ ε / 4) (hz : ∀ i, Flags.rms ((Q i).read z) < η / 2) :
    ∃ y : OperandTests.Points op, (compiled op).Close y β ∧ Flags.rms (y.distances - x) ≤ ε := by
  obtain @⟨nz, α, u, v, p, a, e, hn, hr, rfl, b, hv, hx, hy, hc, hs, hd⟩ := w
  refine ⟨endpoints a e hn hr, PassiveWindows.second a e hn hr hx hy, ?_⟩
  exact close_ofTests Q hη he i a e hn hr b z x ((Book.ofTests_good Q hη he z).mpr hz)
    rfl hv (by linarith) (by linarith) hc hs hd

end
end SectionConjecture.LogBound.PassiveWindows
