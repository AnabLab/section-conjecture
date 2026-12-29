import SectionConjecture.LogBound.SeedEstimates.TablePayment
import SectionConjecture.LogBound.SeedEstimates.ChartStart
import SectionConjecture.LogBound.SeedEstimates.BandTour

/-!
# Pay the original table at the marked return

Trmark 155–220 and trcal 114–189. A block has one frame and a
family of chart neighbourhoods. The wire and the notes at its
algebraic point precede the choice of a motion. The disk at a
landing and the estimates at the reference feet enter separately.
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

local instance frameVisitsDigit : Digit := ⟨2, Nat.prime_two⟩

/-- One named tower per block. Several tags can refer to the same
marking. The common bound on the determinant applies to all tags. -/
structure FrameCover (I : Type) [Fintype I] [DecidableEq I] (N bound : ℕ) where
  J : Hall
  O : VariationTuple
  A : TensorPresentation O I
  C : Cage J
  f : ∀ j, Pass C.W (O.U j)
  T : Type
  [top : TopologicalSpace T]
  P : MarkedLines T
  π : T → J.Pt
  cov : IsCoveringMap π
  p : Placement C P (fun t => (π t).toRingHom)
  det : ℕ
  G : NamedFrame A f p N det bound
  Tag : Type
  V : Tag → Set T

attribute [instance] FrameCover.top

/-- Use the same marking space and projections for all the tagged
neighbourhoods of one tower. -/
abbrev NamedFrame.cover {I : Type} [Fintype I] [DecidableEq I] {J : Hall}
    {O : VariationTuple} {A : TensorPresentation O I}
    {C : Cage J} {f : ∀ j, Pass C.W (O.U j)}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    {p : Placement C P (fun t => (π t).toRingHom)} {N det bound : ℕ}
    (G : NamedFrame A f p N det bound) (cov : IsCoveringMap π)
    {Tag : Type} (V : Tag → Set T) : FrameCover I N bound where
  J := J
  O := O
  A := A
  C := C
  f := f
  T := T
  P := P
  π := π
  cov := cov
  p := p
  det := det
  G := G
  Tag := Tag
  V := V

namespace FrameCover
variable [Tangent.Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ} (F : FrameCover I N bound)
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of I, K⟩ ℓ σ}

/-- The displaced return for the grade over this bin. Both angular
arguments are read from the same tuple of arms. -/
structure Landing (ℓ : PrescribedBranch ℂ) (direct : Spin → Smooth I) where
  R : Type
  [ring : CommRing R]
  [param : Algebra R[X] F.J.A]
  ev : F.J.A →+* R
  zero : ev.comp (algebraMap R[X] F.J.A) = evalRingHom 0
  χ : R →+* ℂ
  α : ∀ j, Arc (F.O.B j)
  b : TupleIndex F.O → F.J.A
  Z : Set (TupleIndex F.O → ℂ)
  r : ℝ
  δ : ℝ
  hδ : 0 < δ
  disk : TupleDisk (O := withArcs F.O α) b F.f F.G.cusp ev Z r δ ℓ.d
  lift : CuspLine.DiskLift ev F.C b χ Z δ
  fixed : (χ.comp ev).comp (algebraMap F.J.E F.J.A) = algebraMap F.J.E ℂ
  arms : ReadsTuple (withArcs F.O α) b χ
  home : ∀ z, direct z = Wire.Letters.placed 1 (direct z)
  rank : ∀ z, (direct z).B.L < N
  hits : ∀ x θ, ∃ s τ, Source.AtAngles ℓ x θ s τ ∧
    (onArcs F.A α).Hit (RingHom.id ℂ) s τ (direct (DiagramBounds.pair x θ))

attribute [instance] Landing.ring Landing.param

/-- The route, the order and the reference coordinates are those of
the issued table. The comparison includes every foot of the wire. -/
structure Visits (a : TablePoint F.G w) (wet : w.Wet) (D₀ r₀ : ℝ) where
  X : Type
  Stops : F.Tag → Type
  c : ∀ j, ShearRoutes F.G.block.gen (Stops j)
  same : ∀ j, (c j).name = F.G.name
  order : ∀ j, ExcursionOrder (fun i => ((c j).line i).n) w.r.n
  t : F.Tag → X × ℂ → F.T
  U : F.Tag → Set (X × ℂ)
  f₀ : ∀ j, Stops j → w.S.A
  point : Circle → X × ℂ
  feet : ∀ x, AtFoot (B := fun _ : F.Tag => F.G.block) c order
    (fun _ y => (F.π y).toRingHom.comp a.table.base.toRingHom) F.V t U w.r.centre
    a.pos f₀ bound D₀ r₀ (point x) (Wire.foot wet x)

variable {F} {k : ℝ} {fuel : ThermalData k} {temp : Therm}
    {H H₀ u₀ t₀ C₁ D : ℝ} {L m n₀ C₀ : ℕ} {direct : Spin → Smooth I}

/-- Data at a displaced point. The grid, branch, marks and table are
parameters. The speed in the pairing estimate is the orbit speed. -/
structure Crossing (a : TablePoint F.G w) (wet : w.Wet) (W : GridW fuel temp)
    (D : ℝ) (direct : Spin → Smooth I) where
  atEnd : F.Landing ℓ direct
  move : a.Motion atEnd.ev atEnd.χ
  speed : ℝ
  ε : ℝ
  ng : ℕ
  grid : PairingBounds ⟨FI.of I, K⟩ F.A.B W speed ε ng
  cost : ℝ
  paid : 1 ≤ cost
  rate : speed ≤ cost
  time : ℓ.S false = cost * k
  small : Real.exp (-k / 4) ≤ atEnd.r
  inside : Real.exp (-k / 4) ≤ atEnd.δ
  D₀ : ℝ
  r₀ : ℝ
  vis : F.Visits a wet D₀ r₀
  large : D₀ ≤ D
  M : ℝ
  budget : radius (FI.of I) temp.width M ≤ D
  columns : ∀ j, BandColumns ⟨FI.of I, K⟩ F.G.chart (vis.c j) (F.V j) M

variable {a : TablePoint F.G w} {wet : w.Wet} {W : GridW fuel temp}

set_option maxHeartbeats 400000 in
/-- Retain the origin of the change of marking while paying the table. The horizontal
radius uses the issued sampling exponent. The cusp uses the
quarter-rate bound and every tag uses the given chart. -/
theorem Crossing.pay_source [IsDomain w.S.A] (x : Crossing a wet W D direct)
    (room : w.Room) (issued : w.Issued k H H₀ u₀ t₀ C₁ m n₀ C₀)
    (scale : 1 ≤ k) (small : Real.exp (-k / 4) ≤ 1/8)
    (sample : Real.exp (-(k ^ t₀)) ≤ x.atEnd.δ) (cut : 4 * Real.exp (-(u₀ * k)) ≤ x.r₀)
    (charge : C₁ ≤ D) (jets : 1 ≤ w.C) (size : (C₀ : ℝ) ≤ D) (len : 2 * n₀ + 1 ≤ L)
    (initial : Smooth I → TopologicalSpace.Opens ℂ → ℂ → Prop)
    (entry : ∀ j y, F.P.base y ∈ F.V j → ∀ v : Smooth I,
      v.B = F.G.chart.B y → v.F = F.G.chart.F y → initial v (F.P.U (F.P.base y)) (F.P.z y)) :
    ∃ (d : GL I ℤ_[2]) (v : Spin → Smooth I),
      a.AtSource x.atEnd.α (x.atEnd.χ.comp x.atEnd.ev) d ∧
      (∀ z, (v z).Regular ∧ (v z).B.L < N) ∧
      (∀ z, dist (recenter (direct z) W K) (recenter (v z) W K) ≤ 4 * Real.exp (-k/4)) ∧
      ∀ ω, let y := placed d ∘ v
        (LetterTable.letters w a.rows).TourAt ω k temp.width D L bound N y
          (fun θ => (labels (y θ) K).toEquiv) (fun θ => initial (y θ)) := by
  have hk : 0 ≤ k := zero_le_one.trans scale
  have ht : Real.exp (-ℓ.S false) ≤ Real.exp (-k / 4) := by
    rw [x.time, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right x.paid hk]
  have hs : Real.exp (-ℓ.S true) ≤ x.atEnd.δ := by
    rw [issued.sample]
    exact (Real.exp_le_exp.mpr (neg_le_neg
      (Real.rpow_le_rpow_of_exponent_le scale issued.sampling))).trans sample
  refine a.paid_rows x.move F.cov x.atEnd.α x.atEnd.disk x.atEnd.hδ x.atEnd.zero
    x.atEnd.lift x.atEnd.fixed x.atEnd.arms room wet x.grid small x.paid x.rate
    x.small x.time hs (ht.trans (le_min x.inside x.small))
    x.vis.c x.vis.same x.vis.order F.V x.vis.t x.vis.U x.vis.f₀ x.vis.point x.vis.feet
    issued ⟨hk, cut⟩ charge x.large jets size len x.budget ?_ initial entry direct
    x.atEnd.home x.atEnd.rank x.atEnd.hits
  intro j y hy mem i
  rw [← x.vis.same j]
  exact x.columns j y hy mem i

set_option maxHeartbeats 400000 in
/-- Pay with the letters of the actual table. The horizontal
radius uses the issued sampling exponent. The cusp uses the
quarter-rate bound and every tag uses the given chart. -/
theorem Crossing.pay [IsDomain w.S.A] (x : Crossing a wet W D direct)
    (room : w.Room) (issued : w.Issued k H H₀ u₀ t₀ C₁ m n₀ C₀)
    (scale : 1 ≤ k) (small : Real.exp (-k / 4) ≤ 1/8)
    (sample : Real.exp (-(k ^ t₀)) ≤ x.atEnd.δ) (cut : 4 * Real.exp (-(u₀ * k)) ≤ x.r₀)
    (charge : C₁ ≤ D) (jets : 1 ≤ w.C) (size : (C₀ : ℝ) ≤ D) (len : 2 * n₀ + 1 ≤ L)
    (initial : Smooth I → TopologicalSpace.Opens ℂ → ℂ → Prop)
    (entry : ∀ j y, F.P.base y ∈ F.V j → ∀ v : Smooth I,
      v.B = F.G.chart.B y → v.F = F.G.chart.F y → initial v (F.P.U (F.P.base y)) (F.P.z y)) :
    ∃ (d : GL I ℤ_[2]) (v : Spin → Smooth I),
      (∀ z, (v z).Regular ∧ (v z).B.L < N) ∧
      (∀ z, dist (recenter (direct z) W K) (recenter (v z) W K) ≤ 4 * Real.exp (-k/4)) ∧
      ∀ ω, let y := placed d ∘ v
        (LetterTable.letters w a.rows).TourAt ω k temp.width D L bound N y
          (fun θ => (labels (y θ) K).toEquiv) (fun θ => initial (y θ)) := by
  obtain ⟨d, v, _, ok, close, walk⟩ :=
    x.pay_source room issued scale small sample cut charge jets size len initial entry
  exact ⟨d, v, ok, close, walk⟩

end FrameCover
end SectionConjecture.LogBound.SeedEstimates.RootedSweep
