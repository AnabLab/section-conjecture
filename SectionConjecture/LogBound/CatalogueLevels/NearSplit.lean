import SectionConjecture.LogBound.CatalogueLevels.RetainedSeed
import SectionConjecture.LogBound.CatalogueLevels.SplitComparison

/-!
# The two full comparisons on the same retained event

Trrank 293–360 and trwindow 92–122. Use the full-lift event of
`centres_of_lifts`. Both arrays of blocks approximate the products
already used for the distances, at the allowance fixed before selection.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

open Schanuel HodgeBounds HodgeBounds.DiagramBounds Schanuel.ThermalPrice
open Construction BoundaryCosts PriceBounds SeedEstimates SeedEstimates.ArchSlice
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

open PassiveWindows ProductDisks

variable {N l₀ : ℕ} {Y : PhysicalLayer u N l₀}
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)
variable {W : MarkedWires.Systems} {width δ Bc : ℝ} {t₀ : ℕ}
  {frame : JointPlan.Frame W.shape (2 * f.π.a) d}
  (L : frame.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
    width r.window.lambda₀ (fun i => (q.σ i : ℝ)) t₀)

local notation "tol" => allowance (δ / 100) Bc
open ProbeProducts Grid

variable (P : ℕ) (C A : ∀ i, frame.Γ i → LongBlocks W)

/-- The two errors demanded by the links on the entire lift fibre. -/
def NearSplit (δ Bc : ℝ) (i : ℕ) : Prop :=
  let k := (Register.retained u r.round).k
  let σ := fun l => (q.σ l : ℝ)
  let err := allowance (δ / 100) Bc / 512 * (ScaleCap.width * Real.sqrt (Real.log (seedHeight u i)))
  ∀ x,
    dist (frame.splitCommon Y.g P k σ width r.window.lambda₀ C i x) (L.common i x) ≤ err ∧
    dist (frame.splitArc Y.g P k σ width r.window.lambda₀ A i x) (L.arc i x) ≤ err

variable {L q P C A}

/-- Both comparisons hold simultaneously on every lift, for the same
products and allowance as in the joint reading. -/
theorem OrdinaryData.nearSplit (h : OrdinaryData L δ Bc)
    {R₀ : ℕ} (H : Ranks.Hodge (2 * f.π.a) d R₀)
    (gr : Y.g.Readings (Register.retained u r.round) r.window.toBand W.shape
      (2 * f.π.a) d R₀ t₀ width r.window.lambda₀ (fun i => (q.σ i : ℝ)))
    (hP : P + 1 ≤ N) (hr : frame.Ranged P Y.L)
    (hall : ∀ᶠ i in Y.L.toFilter, frame.good i = Set.univ)
    (hb : ∀ᶠ i in Y.L.toFilter, ∀ x ∈ frame.good i,
      (C i x).Reads (frame.mainFlags i x) ∧ (A i x).Reads (frame.arcFlags i x)) :
    ∀ᶠ i in Y.L.toFilter, NearSplit q L P C A δ Bc i := by
  have hd : 0 < tol := allowance_pos (div_pos h.small (by norm_num))
    (JointPlan.Frame.sourceCap_nonneg.trans h.budget)
  have hp := h.displays.measured (L.productCaps_of_all h.products) h.speed gr
  let v := Register.retained u r.round
  have he := hp.dist_splitProducts H (Register.square u r.round) v.increasing v.grows
    hP hr C A hb (div_pos hd (by norm_num : (0 : ℝ) < 512))
  filter_upwards [hall, he] with i hi hi' x
  exact hi' x (Set.eq_univ_iff_forall.mp hi x)

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
