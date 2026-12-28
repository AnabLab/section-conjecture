import SectionConjecture.LogBound.PriceChange.BeltRates
import SectionConjecture.LogBound.PriceChange.BeltForms
import SectionConjecture.LogBound.MarkedCatalogue.DirectedBlocks
import SectionConjecture.LogBound.InternalSheets.SharedSlot
import SectionConjecture.LogBound.PriceChange.HTemplate
import SectionConjecture.LogBound.PriceChange.EndpointBounds

/-!
# Both orders of a collected H key at one outer observation

Trmean 190–268 and 316–323. The prepared layouts, marked orders,
budgets and last actions precede the draw. On the actual joint graph
the two scalar coordinates stay fixed. A local identification of the
individual moving shots suffices at each of the two paths.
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

local instance outerInputSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts Topology
open MovingGates SignedSamples Pivot TraceRows

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : (Reg.prod (v.page η n) (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz
local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i

variable {g N : ℕ} {Λ : Trace.Basis g} {U : Set (Trace.Space g)}
    (G : TraceCharts.GraphData g Λ U N)

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j : ℕ} {cap δ strike : ℝ} {env : Envelope}
    {ι₀ : Type}

local notation "rows₀" w:max => BeltRows v η s n M w d hm hm' fit F q hc K hz D hw i
  c₀ N hk j cap δ env
local notation "level₀" => units hk i j

variable [NeZero G.w] [NeZero N] (Z : BeltCloud v η n d i G)
    (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (dir : Bool) (norm weight : ℝ) (hq : |strike| ≤ cap)
    (slots : TraceRows.Slots c₀ g) (o : slots.Outer i) (a₀ : ι₀)
    (ref : BeltRows v η s n M G.w d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (hU : IsOpen U) (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤)
    (hρ : ∀ f, ∀ z ∈ U, AnalyticAt ℂ (fun z => G.ρ z f) z)
    (family : ∀ z, CuspPath.Family s.P s.o s.d (band s.ι s.p z))
    (hr : s.mesh = tateMesh family) (own : ↑s.o.2.1 ⊆ Set.range s.φ)

local notation "sig₀" => PeriodBounds.signal k j
local notation "left₀" => alignTerm p₀ δ (GatedTrees.Pair.term (OperandLetters.Design.pair design₀) sig₀ (!dir))
local notation "right₀" => alignTerm p₀ δ (GatedTrees.Pair.term (OperandLetters.Design.pair design₀) sig₀ dir)
local notation "mark₀" a => GateBlock.marked (BeltRows.compiled a p₀ hδ dir) norm weight hq
local notation "obs₀" => slots.recover i (o, a₀, (0 : UnitAddTorus (Fin g)))
local notation "bank₁" => hBank v η s n M G.w d fit F q hc K hz D hw i
local notation "leg₁" => FixedPorts.leg (Reg.prod (v.page η n) (M.prod (scalarPage s n)))
  G.w d t (VolumeComparison.tick i) q i
local notation "letter₁" a => hLetter v η s n M G.w d hm hm' fit F q hc K hz D hw i
  (BeltRows.p a) (BeltRows.b a) (fun _ => BeltRows.ξ a) (BeltRows.first a)
local notation "fixed₁" => (BeltRows.point ref obs₀ ∘ BeltRows.ξ ref)

local notation "cover₁" => collectedCover (hk := hk) (j := j) (strike := strike)
  (p₀ := p₀) (δ := δ) v η s n M G d hm hm' fit F q hc K hz D hw i (BeltRows.p ref) (BeltRows.b ref)
    (BeltRows.ξ ref) (BeltRows.first ref) dir hU hgen hρ (BeltCloud.tags Z) (BeltCloud.holo Z)
    (Prod.fst (Prod.fst o)) fixed₁

include hr own in
set_option maxHeartbeats 400000 in
/-- Both endpoints can use the cover fixed by the reference row. The two
variables of the scalar factor need not be the moving sample and cusp. -/
private theorem belt_end
    (hs : ∀ c, AbsoluteGate o.1.1 fixed₁ (((letter₁ ref) c).gS))
    (fb : Fin G.w → Stack.Window (bank₁).bank (level₀).lam
      (Branch.compile left₀) (SignalTerms.scores 1 (-((level₀).R * strike)) (Branch.compile right₀)))
    (row : rows₀ G.w) (a : ι₀) (t' : UnitAddTorus (Fin g))
    (share : ∀ y, SharedSlot slots (mark₀ ref) (mark₀ row) (ref.ξ y) (row.ξ y))
    (strict : row.MovingAt o.1.1)
    (V : Set ℂ) (ho : IsOpen V) (hc' : Convex ℝ V) (h₀ : 0 ∈ V) (h₁ : 1 ∈ V)
    (path : ℂ → Trace.Space g) (hp : DifferentiableOn ℂ path V) (hps : Set.MapsTo path V U)
    (germ : row.Germ G Z (slots.recover i (o, a, t')) path) :
    (cover₁ hs fb).Assigned (mark₀ row) (slots.recover i (o, a, t')) right₀ (path 1) := by
  obtain ⟨Q, V₀, hV, hQ, ha, hray⟩ := germ
  have fixed : row.point (slots.recover i (o, a, t')) ∘ row.ξ = fixed₁ :=
    funext fun y => ((share y).tint_eq o a₀ a 0 t').symm
  exact collected_at_end (p₀ := p₀) (δ := δ) (hδ := hδ) (c₀ := c₀)
    v η s n M G d hm hm' fit F q hc K hz D hw i row.p row.b row.φ row.u row.S row.last
    row.slot row.wind row.shift row.order row.ξ row.first dir hU hgen hρ Z.tags Z.holo
    (slots.recover i (o, a, t')) row.T row.paid norm weight hq row.ax row.axis row.order_eq
    row.routes row.inputs family hr own row.cover row.mesh strict fixed₁ fixed hs fb
    ho hc' h₀ h₁ path hp hps Q hV hQ ha hray

include a₀ hU hgen hρ hr own in
set_option maxHeartbeats 400000 in
/-- Fix the same scalar evaluations, graph lift and rates for both
negative lists. The actual graphs and paths are supplied subsequently. -/
theorem belt_cover
    (strict : ref.ScalarAt o.1.1) (ma sa rate : ℝ)
    (hn : 0 ≤ ma + sa) (hpay : ma + sa ≤ rate) (hmargin : env.F ≤ rate)
    (hm'₀ : Z.A₀ ^ factors v.prep.pile ≤ Real.exp (ma * (level₀).R / (level₀).lam))
    (hs'₀ : ref.scalarBound o.1.1 ≤ Real.exp (sa * (level₀).R / (level₀).lam)) :
    ∃ F₀ : InternalSheets.Cover G.Point N Λ U (bank₁).bank (level₀).lam
        (Branch.compile left₀)
        (SignalTerms.scores 1 (-((level₀).R * strike)) (Branch.compile right₀)),
      let H := rate * (level₀).R / (level₀).lam
      (∀ y ∈ U, ∀ f, F₀.π f = TraceRows.project Λ y →
        Bounds (F₀.W f) (Real.exp H) (Real.exp H) H) ∧
      ∀ (row : rows₀ G.w) (a : ι₀) (t' : UnitAddTorus (Fin g)),
        (∀ y, SharedSlot slots (mark₀ ref) (mark₀ row) (ref.ξ y) (row.ξ y)) →
        row.MovingAt o.1.1 →
        ∀ V : Set ℂ, IsOpen V → Convex ℝ V → 0 ∈ V → 1 ∈ V →
          ∀ path : ℂ → Trace.Space g, DifferentiableOn ℂ path V → Set.MapsTo path V U →
          row.Germ G Z (slots.recover i (o, a, t')) path →
          F₀.Assigned (mark₀ row) (slots.recover i (o, a, t')) right₀ (path 1) := by
  obtain ⟨hs, hS⟩ := collected_scalar v η s n M G.w d hm hm' fit F q hc K hz D hw i
    ref.p ref.b ref.φ ref.S ref.ξ o.1.1 ref.first family hr own ref.cover ref.mesh strict
    (ref.angles obs₀)
  let fb : Fin G.w → Stack.Window (bank₁).bank (level₀).lam (Branch.compile left₀)
    (SignalTerms.scores 1 (-((level₀).R * strike)) (Branch.compile right₀)) :=
    (fun w => complexWindow (fun _ => 1)
      (fun c => (bank₁).prep w (.inr c.1) c.2) leg₁ ((bank₁).present w) ((bank₁).future w)
      (align p₀ δ ((design₀).pair.radius sig₀ (!dir))) (align p₀ δ ((design₀).pair.radius sig₀ dir))
      ((level₀).R * strike))
  refine ⟨cover₁ hs fb, ?_, ?_⟩
  · exact collected_bounds (p₀ := p₀) (δ := δ) (hδ := hδ) (hk := hk) (j := j)
      v η s n M G d hm hm' fit F q hc K hz D hw i ref.p ref.b ref.ξ ref.first dir
      hU hgen hρ Z.tags Z.holo o.1.1 fixed₁ hs fb ma sa rate hn hpay hq
      (ref.paid.margin.trans hmargin) Z.one Z.bounds hS hm'₀ hs'₀
  · exact belt_end G Z p₀ hδ dir norm weight hq slots o a₀ ref hU hgen hρ family hr own hs fb

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
