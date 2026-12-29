import SectionConjecture.LogBound.SeedEstimates.SeatReading
import SectionConjecture.LogBound.SeedEstimates.EmitsSource

/-!
# One assignment for the measured plan

Trmark 298–318 and 372–378. Read all occurrences on the designated
grades. The same frame change applies to each use of a given grade.
The arithmetic return is checked in its own coordinates at each leaf.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows LeafSeat
open GeometricTree
open scoped LaurentSeries Alphabet Grid

universe u v w

variable {System : Type u} [Tangent.Current] {T : OrdinaryTree System}
    {B : Type} {I₀ : B → FI} {R : B → ℕ → Type} {Param : Type w} [Core.Fits.{w}]
    {band : Param → Region} (seats : Allocation T I₀ R band)

set_option maxHeartbeats 400000 in
/-- The ordered sources and their readings at all occurrences. -/
theorem issued_seats :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {realizes : Realizes S System} {Ctr : Type v}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation realizes T X A D)
      (pk : Ctr → S.Pick) (Φ : T.VertexFrames S Ctr) (Z : T.CentreMatrices S Ctr)
      {n q : ℕ}, ev.VertexCosts pk Φ n → ev.CentreBounds Z n → q ≤ n →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {depth : ℕ} (o : OrientationData S.k β a depth)
        (width : rig.width = t.width) (π : ★Param), t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin n) (cut band π) →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (f : L → ★(HodgeState.Flags (cols I₀) R)),
      (∀ i j, ∃ g, NoteAt pk (diagonalNode (ev.node i) (Z (T.leafVertex i) c (ev.node i).Y))
        (fun y => Φ (T.leafVertex i) y (ev.node i).Y (ev.node i).G (ev.node i).E)
        depth q c w (ph j) (placed (ev.node_spec i).2.1 (seats i) π (f j)) g) →
      ∀ (shift : ★(∀ b (K : Region), R b K.len → GL (I₀ b).α ℤ_[2])),
      (∀ i, Emits (seats i).page π t.width ((seats i).source (a := a) π t)) ∧
      ∀ i, let ν := ev.node i
        let m := (T.input i).1
        ∀ (e : m.α ≃ ν.J) (F : ★(Matrix m m ℤ_[2])) (p : ★(GL m.α ℤ_[2])),
          ☆(((seats i).seatShift shift π).val * F = p.val) →
          PlanStep (b := o.toRegisterModel.recast t width) o.meter (cut band π) e 1 p
            (X := ☆(pageWire m (band π)))
            ☆((AddMonoidHom.id (Band.regionWire (band π) m).W).prodMap
              (copP (band π) ((seats i).seatShift shift π).val))
            ☆(((M5.FiniteDiagram.single (Band.regionWire (band π) m)).col
              (C := Band.regionWire (band π) m) (copP (band π) F)).holds)
            (fun j => (seats i).source π t (song o.W (f j)))
            (fun j => bettiCase (atCentre ν.Y (Z (T.leafVertex i) c ν.Y))
              (Φ (T.leafVertex i) c ν.Y ν.G ν.E (ph j).s) ν.E ⟨pk c, β, w, ph j⟩)
            (fun j => ν.Y.across (pk c) (ph j).turn (pk c) 0) := by
  have emit := fun i => (seats i).emitsSource
  unfold EmitsSource at emit
  have allE := Filter.eventually_all.mpr emit
  have allR := Filter.eventually_all.mpr fun i => LeafSeat.plan_reading.{v,w} (seats i)
  eventually M =>
  intro _ _ _ S realizes Ctr I _ _ _ X A D ev pk Φ Z n q costs bounds hq a t β depth o width π
    lo warm wide c w L ph f notes shift
  refine ⟨fun i => ‡allE i π t lo, ?_⟩
  intro i ν m e F p hp
  obtain ⟨_, _, solid, _⟩ := (ev.node_spec i).2.2.2
  exact ‡allR i (ν := ev.node i) (Φ := Φ (T.leafVertex i)) (Z := Z (T.leafVertex i))
    hq (bounds.leaf_costs costs i) o width π lo warm wide c w ph f e (ev.node_spec i).2.1
    (bettiNode_of_solid solid.toSolid (pk c)) (notes i) shift F p hp

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
