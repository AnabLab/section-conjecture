import SectionConjecture.LogBound.SeedEstimates.ArrowOrder
import SectionConjecture.LogBound.SeedEstimates.CentreMeasure
import SectionConjecture.LogBound.SeedEstimates.RootInstruction
import SectionConjecture.LogBound.SeedEstimates.SeatAction
import SectionConjecture.LogBound.SeedEstimates.StepArrows
import SectionConjecture.LogBound.SeedEstimates.StageNumerator

/-!
# Read the issued relation of an ordinary plan

Trmark 298–318 and 372–378. The ordinary plan, rational bases and
nominal relations are fixed at issuance. An integral return supplies
the turns, while the flags use the displaced grading at each vertex.
Every phase is read in this same diagram.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows OrdinaryTree LeafSeat
open scoped LaurentSeries Alphabet Grid

universe v w

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m n : FI} {B : P → PointComparison m} {C : P → PointComparison n}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {G : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- Read the action and the finite graph on the compiled wire. The
hypothesis for an input is local to its own occurrence, even when
several occurrences refer to the same geometric system. -/
def Plan.readsIn (p : Plan φ m B F) (basis : GL m.α ℚ)
    (graph : ∀ (K : Region) {Λ : Type} (data : Λ → PairedData) (node : p.tree.Code → Λ),
      (∀ i, M5.FiniteDiagram (data (node i)) (Band.regionWire K (p.tree.input i).1)) →
      M5.FiniteDiagram ((p.tree.compile node).stdWire K data) (Band.regionWire K m))
    (test : P → P → (ℤ → GL m.α ℤ_[2]) → Prop) : Prop :=
  ∀ {Param : Type w} [Core.Fits.{w}] (band : Param → Region)
      {Λ : Type} (node : p.tree.Code → Λ)
      (data : Param → Λ → PairedData) (act : ∀ t i, (data t i).W →+ (data t i).W)
      (leaf : ∀ t i, M5.FiniteDiagram (data t (node i))
        (Band.regionWire (band t) (p.tree.input i).1)),
  ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} [Giant S.k] {s : Stage R P S}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    (ev : Evaluation s.realizes p.tree X A D),
    List.Forall₂ s.sameArrow p.arrows (evaluatedArrows ev) →
    ∀ (l q : ★P) (u : ★(ℤ → GL m.α ℤ_[2])), ☆(test l q u) →
    (∀ {β} (h : S.Phase β), Holds (Poly S.k) h.sector) →
    ∀ {Ctr : Type v} (pk : Ctr → S.Pick) (Φ : p.tree.VertexFrames S Ctr),
    ev.VertexLaws pk Φ → ∀ {r : ℕ}, ev.VertexCosts pk Φ r →
    ∀ Z : p.tree.CentreMatrices S Ctr, ev.CentreEdges pk Z → ev.CentreBounds Z r →
    ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {depth : ℕ} {N : ℕ → ℕ}
      (b : RegisterModel (sLog S.k) a t) (d : Measure S.k β depth N b.toValuedLattice)
      (π : ★Param),
    Wide S.k (N r) (cut band π) →
    ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
      (lw : Λ → Wire) (x : ∀ h, L → (lw h).Register a),
    (∀ i, let ν := ev.node i
      let j := (p.tree.input i).1
      ∀ (e : j.α ≃ ν.J) (Y : P → PointComparison j) (z : ★(ℤ → GL j.α ℤ_[2])),
      HEq Y (p.tree.input i).2.shot → ☆(Motion.Shows Y 1 l q z) →
      PlanStep (b := b) d (cut band π) e 1 ☆(z 0)
        (X := ☆(data π (node i))) ☆(act π (node i)) ☆((leaf π i).holds)
        (x (node i))
        (fun k => bettiCase (atCentre ν.Y (Z (p.tree.leafVertex i) c ν.Y))
          (Φ (p.tree.leafVertex i) c ν.Y ν.G ν.E (ph k).s) ν.E ⟨pk c, β, w, ph k⟩)
        (fun k => ν.Y.across (pk c) (ph k).turn (pk c) 0)) →
    ∃ e : m.α ≃ I, Coordinates m e ∧ centreCosts pk (Φ p.tree.top) (Z p.tree.top) X A D r ∧
      PlanStep (b := b) d (cut band π) e basis ☆(u 0)
        (X := ☆((p.tree.compile node).stdWire (band π) (data π)))
        ☆((p.tree.compile node).action (band π) (data π) (act π))
        ☆((graph (band π) (data π) node (leaf π)).holds)
        (fun k => (p.tree.compile node).src a t (cut band π) lw (fun j => x j k))
        (fun k => bettiCase (atCentre X (Z p.tree.top c X))
          (Φ p.tree.top c X A D (ph k).s) D ⟨pk c, β, w, ph k⟩)
        (fun k => X.across (pk c) (ph k).turn (pk c) 0)

/-- At interior vertices the output basis and the test on the turn
are both determined by the original integral construction. -/
abbrev Plan.hasReading (p : Plan φ m B F) : Prop :=
  p.readsIn.{v,w} (p.basis (fun _ => 1)) p.integralGraph (p.IntegralTurns (fun _ => 1))

/-- At a leaf the plan reads the nominated action and graph directly. -/
theorem Plan.reading_fuel (s₀ : Input R P) :
    (Plan.fuel (φ := φ) s₀).hasReading.{v,w} := by
  unfold Plan.hasReading Plan.readsIn
  intro Param _ band Λ node data act leaf
  eventually M =>
  intro _ _ _ S _ s I _ _ _ X A D ev _ l q u turns _ Ctr pk Φ _ r cost Z _ bounds a t β
    depth N b d π _ c w L ph lw x leaves
  cases ev with
  | fuel ν _ system _ =>
    obtain ⟨e, _, he, _⟩ := system.1
    exact ⟨e, he, centre_cost (Z := Z ()) cost bounds, leaves () e s₀.shot u HEq.rfl turns⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
