import SectionConjecture.LogBound.PriceChange.Charts
import SectionConjecture.LogBound.BoundaryCosts.Conversion

/-!
# The sampled array on a whole group of markings

Trwindow 209–221, trchoice 425–438. The left and right geodesics, digit
lists and error parameters are common to every marking of this group.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance rowSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

section

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}

namespace Columns

variable {j : Columns p z m m' R q}
    {t C K ζ : ℝ} {r : R → List ℝ} {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {hz : 0 < ζ}

/-- All signal estimates paid by the cast itself, before the choice
of the final gates or the comparison of the two central points. -/
structure Charts.OnScale (v : j.Charts fit F hc K hz) (l : ℕ) : Prop where
  scale : c.R = signal k (l + 3)
  rate : j.X.rate * t ^ 2 ≤ (signal k l * C) ^ 2
  gates : ∀ i, ArchDecay.Within (v.letters i) (signal k l * K)
  moving : c.s.bends p.t p.x = c.A z
  scalar : dist (c.v.place p.q p.a) (c.scalar z) = 0

end Columns

end

open ShiftedLattice WindowErrors Volume OperandTests
open BoundaryCosts.Physical.Installed

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {k β ε : ℝ} {w : Regime} {d n l : ℕ} {z : UnitAddTorus (Fin d)}
    {g : Grouped w k d} [NeZero g.P] {p : ∀ i, Factors (g.v i)}

omit [NeZero g.P] in
/-- Exact samples at both pages leave only the two approximations
at the centres of the physical chart. -/
theorem exact_cost (hs : 0 < signal k l) (he : 0 < ε)
    (hm : ∀ i, (g.v i).s.bends (p i).t (p i).x = (g.v i).A z)
    (ha : ∀ i, dist ((g.v i).v.place (p i).q (p i).a) ((g.v i).scalar z) = 0)
    (hy : ∀ i, dist (g.v i).target ((g.v i).s.place (p i).t (p i).y) ≤ ε / 128 * signal k l)
    (hb : ∀ i, dist (g.v i).split ((g.v i).v.place (p i).q (p i).b) ≤ ε / 32 * signal k l) :
    ∑ i, ((p i).program.cost z) ^ 2 ≤ g.m * (ε / 8 * signal k l) ^ 2 := by
  have h (i) : (p i).program.cost z ≤ ε / 8 * signal k l := by
    refine ((p i).cost z).trans ?_
    rw [hm, dist_self, ha]
    nlinarith [hy i, hb i]
  calc
    _ ≤ ∑ _i : Fin g.m, (ε / 8 * signal k l) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (add_nonneg dist_nonneg dist_nonneg) (h i) _
    _ = _ := by simp

variable {Γ R : Type} {m m' : Menu} {t C ζ : ℝ} {q : ℕ} {r : R → List ℝ}
    {op : Operands.{1} n} (X : Γ → ℝ) (lift : Fin g.m → Γ)
    (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (j : ∀ i, Columns (p i) z m m' R q)
    (v : ∀ i, (j i).Charts fit F hc K hz)
    (hs : 0 < signal k l)
    (T : ∀ i, Bool → (j i).register ⇝ (j i).register)
    (U : ∀ i, (j i).register ⇝ (j i).register)
    (W : ∀ i, SourceReference (g.v i))
    (ht : ∀ i, (W i).t ≤ (p i).t) (hq : ∀ i, (W i).q ≤ (p i).q)
    (hy : ∀ i, (p i).y = thru (ht i) (W i).y)
    (hw : ∀ i, |(W i).reading - X (lift i) * signal k l| ≤ ε / 32 * signal k l)

local notation "A₀" => (fun i => Columns.Charts.issue (v i) hs (T i) (U i))

variable (a : ∀ i, Installed (g.v i) l ε (X (lift i)))
    (hW : ∀ i, ∃ t₀ q₀, ∃ h : (g.v i).join.tray t₀ q₀ ≤
      (g.v i).join.tray (W i).t (W i).q, (W i).w = thru h ((a i).padded t₀ q₀))
    (href : ∀ i, F.value (j i).y = (a i).ref.toCell)
    (term : ∀ i, T i true ⨟ U i = idG)
    (x : ∀ i, Cell (g.v i).F.W ((g.v i).Y ◇ (p i).q.reg).post)
    (align : ∀ i, run (restore ((v i).issue hs (T i) (U i)).program
      ((v i).issue hs (T i) (U i)).j) (beside (p i) (p i).b.toCell) = beside (p i) (x i))
    (scalar : Flags.rms (fun i => dist (x i) (thru (hq i) (W i).b).toCell) ≤
      (3 * ε / 32) * signal k l)

include hy hw hW href term align scalar in
/-- The geometric bound on the actual pairs, using the original
split point at every marking. The modes have already been placed,
so the only remaining displacement is the scalar endpoint. -/
theorem geometric_issued :
    ∑ i, (((A₀) i).geometric (p i).b - X (lift i) * signal k l) ^ 2 ≤
      g.m * (ε / 8 * signal k l) ^ 2 := by
  refine geometric_sum_of_conversion lift X W p ht hq hy A₀ (fun _ => idG)
    hw term ?_ x align scalar
  intro i
  rw [run_id]
  obtain ⟨t₀, q₀, h, hj⟩ := hW i
  exact (j i).placed fit F hc K hz ((v i).code hs) (T i) (U i) (a i) (W i)
    hj (ht i) (hq i) (href i)

/-- Supply both pointwise estimates and the three cost fields of the
marked source with the same array, placement and final transports. -/
def marked_issued (hε : 0 < ε)
    (h : ∀ i, (v i).OnScale l)
    (hβ : ζ + C / √(2 ^ q) ≤ β)
    (e : Fin n ≃ Fin g.n) (hn : 0 < n) (same : prices A₀ e hn hs = op)
    (hc₀ : ∀ i, dist (g.v i).target ((g.v i).s.place (W i).t (W i).y) ≤ ε / 128 * signal k l)
    (hb : ∀ i, dist (g.v i).split ((g.v i).v.place (p i).q (p i).b) ≤ ε / 32 * signal k l) :
    MarkedSource g l z X op β ε := by
  refine marked (pairDesign fit F q hc K hz) hs A₀
    (fun i => (v i).control hs (T i) (U i) (h i).rate (h i).gates hβ)
    e lift hn same (fun i => (p i).b) (fun i => (h i).scale) ?_ ?_ ?_
  · refine exact_cost hs hε (fun i => (h i).moving) (fun i => (h i).scalar) ?_ hb
    intro i
    rw [hy, place_thru]
    exact hc₀ i
  · simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity
  · exact geometric_issued X lift fit F hc K hz j v hs T U W ht hq hy hw a hW href term x
      align scalar

end
end SectionConjecture.LogBound.PriceChange
