import SectionConjecture.LogBound.MarkedCatalogue.DirectedBlocks
import SectionConjecture.LogBound.InternalSheets.SharedSlot
import SectionConjecture.LogBound.PriceChange.BeltShot
import SectionConjecture.LogBound.PriceChange.HTemplate
import SectionConjecture.LogBound.TraceCharts.AssignedEndpoint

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

local instance beltFormsSky : InterpolationSystem := recovery.sky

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

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz
local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i

section Last

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {N : ℕ} {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y)
    (φ : L →+* qbar) (u : A → Air Y L (M i × scalarPage s n i))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {c₀ : RowLaws.Parameters} (slot : Y ↪ Fin (c₀.ordinary + c₀.privateDim))
    (wind : Y → ℕ+) (shift : Y → Circle)
    (order : Fin N ≃ A × Fin P)

variable (ξ : Bool ↪ Y)
local notation "U₀" =>
    arithmeticBanks η (fun j => HRead.moving (p j)) (fun j => HRead.scalar s (p j))
    n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
    i b (fun _ => ξ) φ u S last slot wind shift order
/-- This covers reset outputs, unchanged outputs and internal rows. -/
def lastRows (T : Fin N → Bool → (Block (bank₀).bank.W.gen.portLayout Y L)ˣ) :
    Banks (design₀) N (c₀.ordinary + c₀.privateDim) :=
  { U₀ with row := fun a => { (U₀).row a with last := T a } }

end Last

/-- Inputs of the priced bank at one label. The lead and internal
banks can use different rings, slot alphabets and orders. -/
structure BeltRows (c₀ : RowLaws.Parameters) (N : ℕ) (hk : 2 ≤ k)
    (j : ℕ) (cap δ : ℝ) (env : Envelope) where
  A : Type
  [occurrences : Fintype A]
  Y : Type
  [vars : Fintype Y]
  L : Type
  [field : Field L]
  [number : NumberField L]
  p : A → HRead v
  b : ∀ a, (p a).moving.Chart Y
  φ : L →+* qbar
  u : A → Air Y L (M i × scalarPage s n i)
  depth : Y → ℕ+
  S : Y → ℝ
  last : GrowthBudget L depth
  slot : Y ↪ Fin (c₀.ordinary + c₀.privateDim)
  wind : Y → ℕ+
  shift : Y → Circle
  order : Fin N ≃ A × Fin P
  ξ : Bool ↪ Y
  T : Fin N → Bool → (Block (bank₀).bank.W.gen.portLayout Y L)ˣ
  paid : (lastRows (c₀ := c₀) v η s n M P d hm hm' fit F q hc K hz D hw i
    p b φ u S last slot wind shift order ξ T).Fits hk i j (cap + δ / (units hk i j).R) env
  ax : Bool ↪ Y
  axis : ∀ a, (b a).axis = ax
  order_eq : ∀ a, depth = (b a).e
  routes : ∀ a, ↑(p a).moving.routeTest ⊆ Set.range φ
  inputs : ∀ a y, ((p a).moving.r y).InputsOver φ
  cover : ↑s.o.2.1 ⊆ Set.range φ
  mesh : depth ∘ ξ = CompositeHeights.mesh s.P.e

attribute [instance] BeltRows.occurrences BeltRows.vars BeltRows.field BeltRows.number

variable {g N : ℕ} {Λ : Trace.Basis g} {U : Set (Trace.Space g)}
    (G : TraceCharts.GraphData g Λ U N)

/-- All sheets in the continuation region use this one tag family.
Neither the chosen row nor its order enters the definition. -/
structure BeltCloud where
  tags : (G.D →+* ℂ) → Fin G.w → Fin (G.w * d i) →
    Tags (counter k (melodies k η) n) i (v.p.inputsOf ι) ℂ
  holo : ∀ (V : Set (Trace.Space g)), IsOpen V → V ⊆ U →
    ∀ Q : Trace.Space g → G.D →+* ℂ,
    (∀ z ∈ V, (∀ f, Q z (algebraMap G.R G.D f) = G.ρ z f) ∧
      ∀ f, AnalyticAt ℂ (fun w => Q w f) z) →
    ∀ w l y, Holo V fun z => (tags (Q z) w l y).val
  A₀ : ℝ
  one : 1 ≤ A₀
  bounds : ∀ y ∈ U, ∀ δ : G.D →+* ℂ,
    (∀ f, δ (algebraMap G.R G.D f) = G.ρ y f) → ∀ w l j,
    Op (tags δ w l j).val A₀ ∧ Op (tags δ w l j)⁻¹.val A₀

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j : ℕ} {cap δ : ℝ} {env : Envelope}
    {ι₀ : Type}

namespace BeltRows

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)

/-- The issued gates, including the two aligned operands in the requested order. -/
def compiled (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (dir : Bool) :
    GateBlock hk i j N (c₀.ordinary + c₀.privateDim) cap :=
  (GateBlock.AtPrice.compile (M := cap) p₀ hδ (a.paid.price false) dir).gates

/-- Both the scalar and the moving factors use this same strict price. -/
def Strict (τ : qbar →+* ℂ) : Prop :=
  ∀ y, (cutbackPrice η (fun j => HRead.moving (a.p j)) (fun j => HRead.scalar s (a.p j))
    a.b (fun _ => a.ξ) a.φ n i a.last).h none (τ.comp a.φ) y < a.S y

def angles (x : PriceRows.Arch c₀ i ι₀) :=
  RowLaws.Angles.tint
    (Angles.ofVars (o := c₀.ordinary) (d := c₀.privateDim) a.slot a.wind a.shift)
    (Equiv.symm (Fintype.equivFin a.Y)) (x.1.2.1, x.2)

def point (x : PriceRows.Arch c₀ i ι₀) := Puiseux.tint a.depth a.S (a.angles x)

/-- The scalar factor of the reference is evaluated once at the original cutback. -/
def scalarBound (τ : qbar →+* ℂ) :=
  let cost := s.scalarBudget a.φ n i (s.P.cutback s.d)
  Real.exp (cost.b none (τ.comp a.φ) +
    Puiseux.depth (CompositeHeights.mesh s.P.e) (a.S ∘ a.ξ) cost.m)

def first : a.A := (a.order ⟨0, a.paid.pos⟩).1

variable [NeZero G.w]
    (row : BeltRows v η s n M G.w d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (Z : BeltCloud v η n d i G)

/-- Only the germ at the initial fibre. Its numbering includes the
window appearing in the paid order at the original position. -/
def Germ (x : PriceRows.Arch c₀ i ι₀) (path : ℂ → Trace.Space g) : Prop :=
  ∃ (Q : Fin N → ℂ → G.D →+* ℂ) (V₀ : Set ℂ), V₀ ∈ 𝓝 0 ∧
    (∀ a f, ContinuousOn (fun z => Q a z f) V₀) ∧
    (∀ z ∈ V₀, ∃ e : Fin N ↪ OAI.NumberTheory.Transcendence.Sol (G.ρ (path z)) G.D × Fin G.w,
      ∀ a, (e a).1.toRingHom = Q a z ∧ (e a).2 = (row.order a).2) ∧
    ∀ a : Fin N, ∀ (y : B × Fin v.N) (l : Fin (G.w * d i)), ∀ᶠ z : ℂ in 𝓝 0,
      let a' := (row.order a).1
      let u' := ordinaryRay (beltAxes ((row.p a').moving.r y).axis)
        (FourierPump.read (row.ax true) (row.ax false) 1 (row.point x) l (0 : Fin 1) ∘
          (row.b a').wire y) z
      let g' := ((row.p a').moving.r y).full (TensorBand.span n) i (TensorBand.tone k η n i)
      ∃ h : AbsoluteGate x.1.1.2 u' g',
        Z.tags (Q a z) (row.order a).2 l y = evalUnit x.1.1.2 u' g' h

end BeltRows

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
