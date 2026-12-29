import SectionConjecture.LogBound.CatalogueLevels.NominatedFrame
import SectionConjecture.LogBound.SeedEstimates.PhysicalLandings

/-!
# Both retained probes on the nominated physical frame

Use the range of the retained raw probes themselves. This fixes the
radius at the issued value, even if the existential range in Displays
was witnessed by some other integer. The lift count and the two reads
use that very same table throughout.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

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

local instance nominatedSplitSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance nominatedSplitDigit : Digit := ⟨2, Nat.prime_two⟩
local instance nominatedSplitArena : Arena.Facts := Arena.Facts.holds

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks JointPlan.Centres ProbeProducts

variable {N l₀ R₀ P : ℕ} {Y : PhysicalLayer u N l₀} {W : MarkedWires.Systems}
  {F : JointPlan.Frame W.shape (2 * f.π.a) d} {width : ℝ} {σ : ℕ → ℝ}
  {left right : ∀ i, F.Γ i → LongBlocks W}

set_option maxHeartbeats 400000 in
/-- The bounds on a retained raw table suffice for the nominated
frame. For a paired frame the uniform law is definitional. -/
theorem NominatedFrame.of_bounded
    (law : ∀ i x, F.law.weight i x = (Fintype.card (F.Γ i) : ℝ)⁻¹)
    (room : P + 1 ≤ N) (display : Y.Displays F width σ)
    (bounded : ∀ᶠ i in Y.L.toFilter, F.good i = Set.univ ∧ ∀ x,
      FullLift.bounded P (left i x) (F.mainFlags i x) ∧
      FullLift.bounded P (right i x) (F.arcFlags i x))
    (centres : ∀ t₀ (L : F.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
      width r.window.lambda₀ σ t₀), L.HasCentres (Register.retained u r.round).k
      (Register.retained u r.round).depth r.window.toBand R₀) :
    Y.NominatedFrame (Z := W) F P width σ R₀ left right := by
  refine ⟨law, room, ⟨?_, ?_⟩, display, bounded.mono (fun _ hi => hi.1), ?_, centres⟩
  · filter_upwards [bounded] with i hi x _ j
    exact ⟨(hi.2 x).1.2.2.2 j, (hi.2 x).2.2.2.2 j⟩
  · filter_upwards [bounded] with i hi x _
    obtain ⟨⟨_, ma, md, _⟩, ⟨_, aa, ad, _⟩⟩ := hi.2 x
    exact ⟨ma, md, aa, ad⟩
  · filter_upwards [bounded] with i hi x _
    exact ⟨(hi.2 x).1.1, (hi.2 x).2.1⟩

open Groups MarkedWires
open SeedEstimates.CircleSeed.GeometricTree JointPlan.Centres.WireSide
open scoped Alphabet

attribute [local instance] fibreFintype LiftPairing.fibreNonempty

variable [OAI.AlgebraicGeometry.ZilberPink.Tangent.Current] {R₁ P₁ ι : Type} [CommRing R₁] [Finite ι]
  {D₁ : Bare R₁ P₁ ι} {plan : SeedEstimates.CircleSeed.GeometricTree.Plan
    D₁.φ D₁.root.n D₁.root.shot D₁.root.flag}
  {win wa : D₁.Window plan} {I X O : FI} {band : CentralBand}
  {main arc : WireSide D₁.root.n (2 * f.π.a) d R₀ band}
  {S₀ E₀ K : Type} [CommRing S₀] [CommRing E₀] [Algebra S₀ E₀]
  [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Module.Free S₀ E₀] [Module.Finite S₀ E₀] [Algebra.Etale S₀ E₀] [Nontrivial E₀]
  (pair : LiftPairing (S := S₀) E₀ K) {v : ℕ → K →+* ℂ}
  {energy C C₀ : ℝ} {n n₀ : ℕ} {H : Ranks.Hodge (2 * f.π.a) d R₀}
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)
  {T : ∀ i, pair.Γ i → Option (LiftMatrices D₁.root.n I X O (2 * f.π.a) d R₀)}

set_option maxHeartbeats 400000 in
/-- The three conclusions of `factorial_displays` supply both
`Framed.registered_frame` and the raw probes for `at_local_landings`.
Use the degree of the common cover as the issued lift count. -/
theorem nominated_landings (hs : win.Specializes) (ha' : wa.Specializes) (room : band.radius + 1 ≤ N)
    (wt : D₁.root.n.α → ℤ) {μ : D₁.root.n.α → ℝ} (mark : ∀ j, μ j = (wt j : ℝ) / 2)
    (pb pa : ∀ i, pair.Γ i → P₁) (δ : ∀ i, pair.Γ i → Fin (2 * f.π.a) → ℤ) :
    let w := (Register.schedule u r.round).scale
    let k₀ := (Register.retained u r.round).k
    let slope := fun i => (q.σ i : ℝ)
    let fr := pair.pairedFrame main arc v energy w k₀ slope C n T (fun _ _ _ => 0)
    let Block := LiftPairing.BlockInput main arc r.window.toBand energy v w k₀ slope C₀ n₀ H I X O
    let localArc := fun i (x : pair.Γ i) => wa.rebase (arc.basis.pathGL (PeriodFlags.translateGL d (δ i x)))
    Y.Displays fr band.width slope →
    (∀ᶠ i in Y.L.toFilter, fr.good i = Set.univ ∧ ∀ x, ∃ z, T i x = some z ∧ z.H = H ∧
      win.Source (pb i x) z.common ∧ (localArc i x).Source (pa i x) z.arc ∧
      z.common.moving = μ ∧ z.arc.moving = μ ∧
      ∃ (s : Block i) (m : z.Nomination main arc r.window.toBand energy (w i) (k₀ i)),
        Bare.Window.AtBoth win (localArc i x) (pb i x) (pa i x) s ∧ s.Matches z m) →
    (∀ t₀ (L : fr.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
      band.width r.window.lambda₀ slope t₀),
      L.HasCentres k₀ (Register.retained u r.round).depth r.window.toBand R₀) →
    (∀ i, Module.finrank S₀ E₀ = Fintype.card (fr.Γ i)) ∧
    ∃ retained ∈ Y.L.toFilter,
    ∃ tab : ∀ i, pair.Γ i → Σ z : LiftMatrices D₁.root.n I X O (2 * f.π.a) d R₀,
      RawBlocks z.common × RawBlocks z.arc,
      let left := fun i x => LongBlocks.ofRaw (tab i x).1.data energy (tab i x).2.1
      let right := fun i x => LongBlocks.ofRaw (tab i x).1.data energy (tab i x).2.2
      Y.NominatedFrame (Z := Restriction.systems D₁.root.n (2 * f.π.a) d R₀ I X O)
        fr band.radius band.width slope R₀ left right ∧
      (∀ i ∈ retained, fr.good i = Set.univ ∧ ∀ x, ∃ z, T i x = some z ∧ z.H = H ∧
        win.Source (pb i x) z.common ∧ (localArc i x).Source (pa i x) z.arc ∧
        ∃ (s : Block i) (m : z.Nomination main arc r.window.toBand energy (w i) (k₀ i)),
          Bare.Window.AtBoth win (localArc i x) (pb i x) (pa i x) s ∧ s.Matches z m ∧ tab i x = ⟨z, m.common, m.arc⟩) ∧
      ∀ i ∈ retained, ∀ x,
        let a := tab i x
        win.Lands (pb i x) a.2.1.activeMoving a.2.1.dormantMoving ∧
        (localArc i x).Lands (pa i x) a.2.2.activeMoving a.2.2.dormantMoving ∧
        (∀ j, a.1.common.moving j = (wt j : ℝ) / 2) ∧
        (∀ j, a.1.arc.moving j = (wt j : ℝ) / 2) ∧
        FullLift.bounded band.radius (left i x) (fr.mainFlags i x) ∧
        FullLift.bounded band.radius (right i x) (fr.arcFlags i x) := by
  intro w k₀ slope fr Block localArc display given centres
  obtain ⟨retained, large, tab, read, tests⟩ := Bare.Window.physical_landings
    (c := main) (a := arc) (v := v) (w := w) (energy := energy) (T := T) (H := H)
    (C := C) (n := n) (C₀ := C₀) (n₀ := n₀) (D₀ := fun _ _ _ => 0)
    pair hs ha' wt mark Y.free q pb pa δ given
  refine ⟨fun i => (Sol.card (A := E₀) (pair.common i)).symm, retained, large, tab, ?_⟩
  intro left right
  refine ⟨NominatedFrame.of_bounded (Y := Y) (F := fr) (left := left) (right := right) (fun _ _ => rfl)
    room display ?_ centres, read, tests⟩
  filter_upwards [large] with i hi
  exact ⟨(read i hi).1, fun x => (tests i hi x).2.2.2.2⟩

end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
