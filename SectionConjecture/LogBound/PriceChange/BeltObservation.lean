import SectionConjecture.LogBound.TorusLevels.BeltPairs

/-!
# Specialize one registered bank at a new observation

Trmean 190–253. Only the formal units, axes and budget enter
the registered bank. The evaluation data of each wire may vary.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

local instance beltObservationSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts Topology
open MovingGates SignedSamples Pivot TraceRows

section Data

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
  {k J α : ℝ} {v : Moving ι k J α} {Y L : Type} [Field L] [NumberField L]
  {m : Menu} (hm : v.prep.meal.menu = m) (η : ℝ) (n i : ℕ)
  (φ : L →+* qbar) (e : Y → ℕ+)

/-- The arithmetic data of one occurrence in its assigned chart.
The price is compared after placing both budgets on the original roots. -/
structure HRead.SameUnits (x y : Σ p : HRead v, p.moving.Chart Y) : Prop where
  axis : x.2.axis = y.2.axis
  orders : x.2.e = y.2.e
  routes : x.1.moving.routeTest = y.1.moving.routeTest
  inputs : ∀ j, (x.1.moving.r j).InputsOver φ ↔ (y.1.moving.r j).InputsOver φ
  price : ((x.1.moving.chartBudget η x.2 φ n i).rename (Function.Embedding.refl _) e) =
    ((y.1.moving.chartBudget η y.2 φ n i).rename (Function.Embedding.refl _) e)
  moving : ∀ l, x.1.moving.chartUnits η x.2 n i hm l =
    y.1.moving.chartUnits η y.2 n i hm l

end Data

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j N : ℕ} {cap δ : ℝ} {env : Envelope}

namespace BeltRows

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (p : a.A → HRead v) (b : ∀ j, (p j).moving.Chart a.Y)
    (same : ∀ x, HRead.SameUnits hm η n i a.φ a.depth
      ⟨p x, b x⟩ ⟨a.p x, a.b x⟩)

local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i
local notation "price₀" p₁:max b₁:max =>
  cutbackPrice η (fun j : a.A => HRead.moving (p₁ j)) (fun j : a.A => HRead.scalar s (p₁ j))
    b₁ (fun _ => a.ξ) a.φ n i a.last
local notation "move₀" p₁:max b₁:max =>
  hMotion v η s n M P d hm hm' fit F q hc K hz D hw i p₁ b₁ (fun _ => a.ξ) a.φ

include same

set_option maxHeartbeats 400000 in
/-- The occurrence equations identify the two prices and every moving
unit. All scalar gates use the same preparation and the same cutback. -/
theorem same_rows :
    lastRows (c₀ := c₀) v η s n M P d hm hm' fit F q hc K hz D hw i
      p b a.φ a.u a.S a.last a.slot a.wind a.shift a.order a.ξ a.T =
    lastRows (c₀ := c₀) v η s n M P d hm hm' fit F q hc K hz D hw i
      a.p a.b a.φ a.u a.S a.last a.slot a.wind a.shift a.order a.ξ a.T := by
  have hp : price₀ p b = price₀ a.p a.b := by
    unfold cutbackPrice arithmeticPrice
    exact congrArg (fun g => GroupBudget.price g
      (fun _ : a.A => (s.scalarBudget a.φ n i (s.P.cutback s.d)).rename a.ξ a.depth)
      a.last) (funext fun x => (same x).price)
  have hm₁ : move₀ p b = move₀ a.p a.b := by
    funext x l
    have he : (b x).axis = (a.b x).axis := (same x).axis
    have hg : (p x).moving.chartUnits η (b x) n i hm l.1 =
        (a.p x).moving.chartUnits η (a.b x) n i hm l.1 := (same x).moving l.1
    unfold hMotion
    rw [he, hg]
  let banks := fun (price : GrowthBudget a.L a.depth) (motion : a.A →
      (pairDesign fit F q hc K hz).I → (Block (bank₀).bank.W.gen.portLayout a.Y a.L)ˣ) =>
    FixedPorts.assemble a.φ a.S price a.slot a.wind a.shift (fun f =>
      let pp := (a.order f).2
      FixedPorts.pack (b := (bank₀).bank)
        ⟨⟨motion (a.order f).1, (bank₀).prep pp⟩, a.T f,
          (bank₀).present pp, (bank₀).future pp, (bank₀).disjoint pp⟩)
  exact congrArg₂ banks hp hm₁

/-- The same paid list with the observed moving and scalar programs. -/
def observed : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env :=
  { a with
    p := p
    b := b
    paid := (a.same_rows p b same).symm ▸ a.paid
    axis := fun x => (same x).axis.trans (a.axis x)
    order_eq := fun x => (a.order_eq x).trans (same x).orders.symm
    routes := fun x => (same x).routes.symm ▸ a.routes x
    inputs := fun x j => ((same x).inputs j).mpr (a.inputs x j) }

/-- Reuse the issued bank together with its payment on the prescribed
design, even when the two archimedean readings differ. -/
theorem observed_atDesign {D₁ : OperandLetters.Design} (hd : pairDesign fit F q hc K hz = D₁) :
    (a.observed p b same).atDesign hd = a.atDesign hd := by
  cases hd
  exact Subtype.ext (a.same_rows p b same)

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
