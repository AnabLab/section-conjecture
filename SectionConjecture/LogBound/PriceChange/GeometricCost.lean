import SectionConjecture.LogBound.PriceChange.Group
import SectionConjecture.LogBound.PassiveWindows.Costs

/-!
# Geometric cost of the installed endpoints

Trcal 449–495 and trchoice 425–438. The two uniform errors at each
marking and the error of reading the reference are added to one
root mean square over the scalar endpoints. The sum is taken on the
original markings, before any repetition of their windows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Pairing
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open ProductDisks PassiveWindows FinitePanels

local instance endpointCostSky : InterpolationSystem := recovery.sky

section Sum

variable {k ε : ℝ} {w : Regime} {l d : ℕ} {Γ α : Type} {u v : Term α}
    {g : Grouped w k d} [NeZero g.P] {p : ∀ i, Factors (g.v i)}
    (X : Γ → ℝ) (lift : Fin g.m → Γ) (W : ∀ i, SourceReference (g.v i))
    (A : ∀ i, Terms u v (p i)) (endpoint : Fin g.m → ℝ)
    {δ κ η ρ : ℝ}

/-- Supply the geometric field of the marked source using the pointwise
physical comparison on the actual split points. The endpoint distances
need only be bounded in root mean square. -/
theorem geometric_sum_of_endpoint
    (hp : ∀ i, |(A i).geometric (p i).b - (W i).reading| ≤ δ + endpoint i + η)
    (he : Flags.rms endpoint ≤ κ)
    (hw : ∀ i, |(W i).reading - X (lift i) * signal k l| ≤ ρ)
    (hn : 0 ≤ δ + η + ρ) (h : δ + κ + η + ρ ≤ ε / 8 * signal k l) :
    ∑ i, ((A i).geometric (p i).b - X (lift i) * signal k l) ^ 2 ≤
      g.m * (ε / 8 * signal k l) ^ 2 := by
  have hk : 0 ≤ κ := (Real.sqrt_nonneg _).trans he
  have hs : ∑ i, endpoint i ^ 2 ≤ g.m * κ ^ 2 := by
    have hsq : Flags.rms endpoint ^ 2 ≤ κ ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
    rwa [Flags.rms_sq, Flags.meanSq, ← Finset.mul_sum,
      inv_mul_le_iff₀ (Nat.cast_pos.mpr g.pos)] at hsq
  let err i := |(A i).geometric (p i).b - X (lift i) * signal k l|
  have point (i) : err i ≤ (δ + η + ρ) + endpoint i := by
    exact (abs_sub_le _ (W i).reading _).trans
      ((add_le_add (hp i) (hw i)).trans_eq (by ring))
  have total := sum_sq_le_add (x := err) (y := fun _ => δ + η + ρ) (z := endpoint)
    hn hk (fun _ => abs_nonneg _) point (by simp) hs
  have allowance : δ + η + ρ + κ ≤ ε / 8 * signal k l := by linarith only [h]
  simpa only [err, sq_abs] using total.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hn hk) allowance 2)
      (Nat.cast_nonneg g.m))

/-- When all four tolerances are specified in signal units, compare
their sum before choosing the replica. -/
theorem geometric_sum_scaled (hS : 0 < signal k l)
    (hp : ∀ i, |(A i).geometric (p i).b - (W i).reading| ≤
      δ * signal k l + endpoint i + η * signal k l)
    (he : Flags.rms endpoint ≤ κ * signal k l)
    (hw : ∀ i, |(W i).reading - X (lift i) * signal k l| ≤ ρ * signal k l)
    (hn : 0 ≤ δ + η + ρ) (h : δ + κ + η + ρ ≤ ε / 8) :
    ∑ i, ((A i).geometric (p i).b - X (lift i) * signal k l) ^ 2 ≤
      g.m * (ε / 8 * signal k l) ^ 2 := by
  apply geometric_sum_of_endpoint X lift W A endpoint hp he hw
  · simpa only [add_mul] using mul_nonneg hn hS.le
  · simpa only [add_mul] using mul_le_mul_of_nonneg_right h hS.le

end Sum

section Marking

open Filter OAI.Analysis.Harmonic Schanuel.Window
open VolumeComparison HodgeBounds.DiagramBounds
open BoundaryCosts HodgeBounds LeafPlacement LeafTemplates
open WindowErrors Volume OperandTests
open scoped Alphabet Classical

attribute [local instance] Arch.nonzero
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {k β ε : ℝ} {w : Regime} {d n l : ℕ} {z : UnitAddTorus (Fin d)}
    {g : Grouped w k d} [NeZero g.P] {p : ∀ i, Factors (g.v i)}
    {Γ R : Type} {m m' : Menu} {t C ζ : ℝ} {q : ℕ} {r : R → List ℝ}
    {op : Operands.{1} n} (X : Γ → ℝ) (lift : Fin g.m → Γ)
    (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (j : ∀ i, Columns (p i) z m m' R q)
    (v : ∀ i, (j i).Charts fit F hc K hz)
    (hs : 0 < signal k l)
    (T : ∀ i, Bool → (j i).register ⇝ (j i).register)
    (U : ∀ i, (j i).register ⇝ (j i).register)

local notation "A₀" => (fun i => Columns.Charts.issue (v i) hs (T i) (U i))

/-- Assemble the issued array with its actual scalar split points.
The geometric comparison may come from either endpoint estimate. -/
def marked_issued_of_sum (hε : 0 < ε)
    (h : ∀ i, (v i).OnScale l) (hβ : ζ + C / √(2 ^ q) ≤ β)
    (e : Fin n ≃ Fin g.n) (hn : 0 < n) (same : prices A₀ e hn hs = op)
    (hy : ∀ i, dist (g.v i).target ((g.v i).s.place (p i).t (p i).y) ≤ ε / 128 * signal k l)
    (hb : ∀ i, dist (g.v i).split ((g.v i).v.place (p i).q (p i).b) ≤ ε / 32 * signal k l)
    (geo : ∑ i, (((A₀) i).geometric (p i).b - X (lift i) * signal k l) ^ 2 ≤
      g.m * (ε / 8 * signal k l) ^ 2) : MarkedSource g l z X op β ε :=
  marked (pairDesign fit F q hc K hz) hs A₀
    (fun i => (v i).control hs (T i) (U i) (h i).rate (h i).gates hβ)
    e lift hn same (fun i => (p i).b) (fun i => (h i).scale)
    (exact_cost hs hε (fun i => (h i).moving) (fun i => (h i).scalar) hy hb)
    (by simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) g.m) (sq_nonneg (ε / 8 * signal k l)))
    geo

/-- Use the physical comparison with uniform errors on both sides
of the scalar endpoint. Only the endpoint distances enter the RMS.
All four allowances are in units of the original signal. -/
def marked_issued_endpoint (W : ∀ i, SourceReference (g.v i))
    (ht : ∀ i, (W i).t ≤ (p i).t) (hy : ∀ i, (p i).y = thru (ht i) (W i).y)
    (hε : 0 < ε) (h : ∀ i, (v i).OnScale l) (hβ : ζ + C / √(2 ^ q) ≤ β)
    (e : Fin n ≃ Fin g.n) (hn : 0 < n) (same : prices A₀ e hn hs = op)
    (hc₀ : ∀ i, dist (g.v i).target ((g.v i).s.place (W i).t (W i).y) ≤ ε / 128 * signal k l)
    (hb : ∀ i, dist (g.v i).split ((g.v i).v.place (p i).q (p i).b) ≤ ε / 32 * signal k l)
    (endpoint : Fin g.m → ℝ) {δ κ η ρ : ℝ}
    (hp : ∀ i, |((A₀) i).geometric (p i).b - (W i).reading| ≤
      δ * signal k l + endpoint i + η * signal k l)
    (he : Flags.rms endpoint ≤ κ * signal k l)
    (hw : ∀ i, |(W i).reading - X (lift i) * signal k l| ≤ ρ * signal k l)
    (hnonneg : 0 ≤ δ + η + ρ) (allow : δ + κ + η + ρ ≤ ε / 8) :
    MarkedSource g l z X op β ε := by
  refine marked_issued_of_sum X lift fit F hc K hz j v hs T U hε h hβ e hn same ?_ hb
    (geometric_sum_scaled X lift W A₀ endpoint hs hp he hw hnonneg allow)
  intro i
  rw [hy, place_thru]
  exact hc₀ i

end Marking

end
end SectionConjecture.LogBound.PriceChange
