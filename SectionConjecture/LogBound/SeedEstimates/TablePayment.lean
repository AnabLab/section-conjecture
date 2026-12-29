import SectionConjecture.LogBound.SeedEstimates.TablePoint
import SectionConjecture.LogBound.SeedEstimates.PaidGrade

/-!
# Prescribe the exact letters at the arithmetic point

Trmark 187–220 and trcal 114–189, 238–258. The reading of the arms
changes with the landing. The notes, frame tower, column names and
excursion positions belong to the fixed chart. Carry the original
bounds of the wire through the insertion of the letter table.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration MarkedCharts HallFrames GeneratingLine
open ArchSlice DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet
open Transport.Transit PuiseuxBounds TraceCharts LocalSplitting RoomCap Polynomial Metric
open SectionConjecture.LogBound.LegendreBlock
open Wire Wire.ReferenceFeet Wire.Letters HodgeState

local instance tablePaymentDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Tangent.Current] {I : Type} [Fintype I] [DecidableEq I] {J : Hall}
    {O : VariationTuple} {A : TensorPresentation O I}
    {C : Cage J} {f : ∀ j, Pass C.W (O.U j)}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    {p : Placement C P (fun t => (π t).toRingHom)}
    {N det bound : ℕ} {G : NamedFrame A f p N det bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of I, K⟩ ℓ σ} [IsDomain w.S.A] (a : TablePoint G w)
    {R : Type} [CommRing R] [Algebra R[X] J.A] {ev : J.A →+* R}
    {χ : R →+* ℂ} (μ : a.Motion ev χ)
    {b : TupleIndex O → J.A} {Z : Set (TupleIndex O → ℂ)} {r δ : ℝ}
    {k cost speed ε : ℝ} {fuel : ThermalData k} {temp : Therm}
    {W : GridW fuel temp} {ng : ℕ}
    {H H₀ u₀ t₀ C₁ D D₀ r₀ M : ℝ} {L m n₀ C₀ h depth : ℕ}

/-- At a fixed arithmetic point the frame notes are chosen from the
tower, independently of the displaced analytic arcs and both angles. -/
def TablePoint.rows : LetterTable ⟨FI.of I, K⟩ w.M.G w.r.n :=
  tupleTable G.block G.name w a.table a.size a.pos a.flat ((G.notes a.β).choose a.n)

/-- The actual cap of this table and these arcs supplies the shift.
Its reduction refers to the same written rows, also at depth zero. -/
def TablePoint.AtSource (α : ∀ j, Arc (O.B j)) (base : J.A →+* ℂ)
    (d : GL I ℤ_[2]) : Prop :=
  ∃ shift, Nomination (O := withArcs O α) (A₀ := onArcs A α) (w := LetterTable.write w a.rows)
    (G.on_arcs α).full G.cusp (LetterTable.program w a.rows) a.table.base.toRingHom
    a.table.read.toRingHom a.table.deck.toMonoidHom (RingHom.id ℂ) base shift ∧
    reduceP K d = a.rows.down shift

include μ in
set_option maxHeartbeats 400000 in
/-- Keep the prescribed letters on the wire, including their
original angular argument and shift at each paid bin. -/
theorem TablePoint.paid_rows
    (cov : IsCoveringMap π)
    (α : ∀ j, Arc (O.B j))
    (disk : TupleDisk (O := withArcs O α) b f G.cusp ev Z r δ ℓ.d)
    (hδ : 0 < δ)
    (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (U : CuspLine.DiskLift ev C b χ Z δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (arms : ReadsTuple (withArcs O α) b χ)
    (room : w.Room) (wet : w.Wet)
    (grid : PairingBounds ⟨FI.of I, K⟩ A.B W speed ε ng)
    (small : Real.exp (-k / 4) ≤ 1/8)
    (hc₁ : 1 ≤ cost) (rate : speed ≤ cost) (hr : Real.exp (-k / 4) ≤ r)
    (time : ℓ.S false = cost * k)
    (hs : Real.exp (-ℓ.S true) ≤ δ) (ht : Real.exp (-ℓ.S false) ≤ min δ r)
    {Tag X₀ : Type}
    {Stops : Tag → Type} (c : ∀ j, ShearRoutes G.block.gen (Stops j))
    (same : ∀ j, (c j).name = G.name)
    (o : ∀ j, ExcursionOrder (fun i => ((c j).line i).n) w.r.n)
    (V : Tag → Set T) (t : Tag → X₀ × ℂ → T) (U₁ : Tag → Set (X₀ × ℂ))
    (f₀ : ∀ j, Stops j → w.S.A) (point : Circle → X₀ × ℂ)
    (feet : ∀ x, AtFoot (B := fun _ : Tag => G.block) c o
      (fun _ y => (π y).toRingHom.comp a.table.base.toRingHom) V t U₁ w.r.centre
      a.pos f₀ bound D₀ r₀ (point x) (Wire.foot wet x))
    (issued : w.Issued k H H₀ u₀ t₀ C₁ m n₀ C₀)
    (cut : 0 ≤ k ∧ 4 * Real.exp (-(u₀ * k)) ≤ r₀)
    (charge : C₁ ≤ D) (large : D₀ ≤ D) (jets : 1 ≤ w.C)
    (size : (C₀ : ℝ) ≤ D) (len : 2 * n₀ + 1 ≤ L)
    (budget : radius (FI.of I) temp.width M ≤ D)
    (columns : ∀ j y, y ∈ P.landing → P.base y ∈ V j →
      ∀ i, FrameBound (G.chart.B y) (G.chart.F y) (G.block.gen.note (G.name i) y) M)
    (initial : Smooth I → TopologicalSpace.Opens ℂ → ℂ → Prop)
    (entry : ∀ j y, P.base y ∈ V j → ∀ v : Smooth I, v.B = G.chart.B y → v.F = G.chart.F y →
      initial v (P.U (P.base y)) (P.z y))
    (direct : Spin → Smooth I)
    (home : ∀ z, direct z = Wire.Letters.placed 1 (direct z))
    (rank : ∀ z, (direct z).B.L < N)
    (hits : ∀ x θ, ∃ s τ, Source.AtAngles ℓ x θ s τ ∧
      (onArcs A α).Hit (RingHom.id ℂ) s τ (direct (DiagramBounds.pair x θ))) :
    ∃ (d : GL I ℤ_[2]) (v : Spin → Smooth I),
      a.AtSource α (χ.comp ev) d ∧
      (∀ z, (v z).Regular ∧ (v z).B.L < N) ∧
      (∀ z, dist (recenter (direct z) W K) (recenter (v z) W K) ≤ 4 * Real.exp (-k/4)) ∧
      ∀ ω, let x := placed d ∘ v
        (LetterTable.letters w a.rows).TourAt ω k temp.width D L bound N x
          (fun θ => (labels (x θ) K).toEquiv) (fun θ => initial (x θ)) := by
  have matched : ∃ (d : GL I ℤ_[2]) (v : Spin → Smooth I),
      a.AtSource α (χ.comp ev) d ∧
      (∀ z, (v z).Regular ∧ (v z).B.L < N) ∧
      (∀ z, dist (recenter (direct z) W K) (recenter (v z) W K) ≤ 4 * Real.exp (-k/4)) ∧
      (LetterTable.letters w a.rows).OnReserved wet (B := fun _ : Tag => G.block) (c := c)
        (fun _ => G.chart) (placed d ∘ v) (fun z => (labels (placed d (v z)) K).toEquiv)
        V bound D₀ r₀ := by
    obtain ⟨d, v, ⟨g, src, reduced⟩, reg, close, acts⟩ := tuple_matched (O := withArcs O α) (A := onArcs A α) (w := w) (wet := wet)
      p (G.on_arcs α).full G.cusp G.large G.block G.name cov a.β (G.on_arcs α).change
      a.table a.size a.pos a.flat
      (G.notes a.β).choose (G.notes a.β).choose_spec disk hδ hev U fixed arms room μ.u
      a.origin a.ordinary μ.axis μ.h μ.pass
      μ.q μ.b₀ μ.cont μ.coords μ.zero μ.one μ.start μ.move μ.end_eq
      a.centre a.arc a.hole a.at_cusp grid cut.1 small hc₁ rate hr time hs ht
      c same o V t U₁ f₀ bound D₀ r₀ point 1 direct direct home rank hits a.middle feet
    rw [one_mul] at reduced
    exact ⟨d, v, ⟨g, src, reduced⟩, reg, close, acts⟩
  obtain ⟨d, v, src, reg, close, visit⟩ := matched
  refine ⟨d, v, src, reg, close, fun _ => ?_⟩
  refine tour_of_reserved (LetterTable.letters w a.rows) wet (B := fun _ : Tag => G.block)
    (c := c) (fun _ => G.chart) (placed d ∘ v) (fun θ => (labels (placed d (v θ)) K).toEquiv)
    (fun θ => initial (placed d (v θ))) (LetterTable.issued w a.rows issued) cut
    charge large jets size len (LetterTable.at_start w a.rows) a.centre a.arc a.middle a.closed
    (fun _ => (p.block (chosen G.full) G.block G.cusp G.large).punctured)
    (fun _ => G.plays) budget V ?_ (fun _ j y hy => entry j y hy _) visit
  intro j y hy mem i
  rw [same]
  exact columns j y hy mem i

include μ in
set_option maxHeartbeats 400000 in
/-- The three angular hypotheses concern the same ray in the frame
of the fixed presentation. There is no independent choice of notes
or right-hand representative at each angle. -/
theorem TablePoint.paid
    (cov : IsCoveringMap π)
    (α : ∀ j, Arc (O.B j))
    (disk : TupleDisk (O := withArcs O α) b f G.cusp ev Z r δ ℓ.d)
    (hδ : 0 < δ)
    (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (U : CuspLine.DiskLift ev C b χ Z δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (arms : ReadsTuple (withArcs O α) b χ)
    (room : w.Room) (wet : w.Wet)
    (grid : PairingBounds ⟨FI.of I, K⟩ A.B W speed ε ng)
    (small : Real.exp (-k / 4) ≤ 1/8)
    (hc₁ : 1 ≤ cost) (rate : speed ≤ cost) (hr : Real.exp (-k / 4) ≤ r)
    (time : ℓ.S false = cost * k)
    (hs : Real.exp (-ℓ.S true) ≤ δ) (ht : Real.exp (-ℓ.S false) ≤ min δ r)
    {Tag X₀ : Type}
    {Stops : Tag → Type} (c : ∀ j, ShearRoutes G.block.gen (Stops j))
    (same : ∀ j, (c j).name = G.name)
    (o : ∀ j, ExcursionOrder (fun i => ((c j).line i).n) w.r.n)
    (V : Tag → Set T) (t : Tag → X₀ × ℂ → T) (U₁ : Tag → Set (X₀ × ℂ))
    (f₀ : ∀ j, Stops j → w.S.A) (point : Circle → X₀ × ℂ)
    (feet : ∀ x, AtFoot (B := fun _ : Tag => G.block) c o
      (fun _ y => (π y).toRingHom.comp a.table.base.toRingHom) V t U₁ w.r.centre
      a.pos f₀ bound D₀ r₀ (point x) (Wire.foot wet x))
    (issued : w.Issued k H H₀ u₀ t₀ C₁ m n₀ C₀)
    (holes : w.S.C.holes.card ≤ h) (deep : depth ≤ w.C)
    (cut : 0 ≤ k ∧ 4 * Real.exp (-(u₀ * k)) ≤ r₀)
    (charge : C₁ ≤ D) (large : D₀ ≤ D) (jets : 1 ≤ w.C)
    (size : (C₀ : ℝ) ≤ D) (len : 2 * n₀ + 1 ≤ L)
    (budget : radius (FI.of I) temp.width M ≤ D)
    (columns : ∀ j y, y ∈ P.landing → P.base y ∈ V j →
      ∀ i, FrameBound (G.chart.B y) (G.chart.F y) (G.block.gen.note (G.name i) y) M)
    (initial : Smooth I → TopologicalSpace.Opens ℂ → ℂ → Prop)
    (entry : ∀ j y, P.base y ∈ V j → ∀ v : Smooth I, v.B = G.chart.B y → v.F = G.chart.F y →
      initial v (P.U (P.base y)) (P.z y))
    (direct : Spin → Smooth I)
    (home : ∀ z, direct z = Wire.Letters.placed 1 (direct z))
    (rank : ∀ z, (direct z).B.L < N)
    (hits : ∀ x θ, ∃ s τ, Source.AtAngles ℓ x θ s τ ∧
      (onArcs A α).Hit (RingHom.id ℂ) s τ (direct (DiagramBounds.pair x θ))) :
    PaidGrade W ℓ σ H H₀ u₀ t₀ C₁ D m n₀ C₀ h depth L bound N K direct initial := by
  obtain ⟨d, v, _, reg, price, tours⟩ := a.paid_rows μ cov α disk hδ hev U fixed arms room wet
    grid small hc₁ rate hr time hs ht c same o V t U₁ f₀ point feet issued cut charge large jets
    size len budget columns initial entry direct home rank hits
  exact ⟨LetterTable.write w a.rows, LetterTable.letters w a.rows,
    ⟨LetterTable.issued w a.rows issued⟩, holes, deep, d, v, reg, price, tours⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
