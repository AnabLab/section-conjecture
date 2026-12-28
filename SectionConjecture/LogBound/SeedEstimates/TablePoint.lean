import SectionConjecture.LogBound.SeedEstimates.NamedFrame
import SectionConjecture.LogBound.GeneratingLine.TupleTable

/-!
# The issued chart at its arithmetic point

Trmark 187–220. The full and visible levels, position map, and
starting point of the disk are those of the given wire. Keep the
coordinate comparison at the two ends of the actual displacement.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration MarkedCharts HallFrames
open ArchSlice DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet
open Transport.Transit PuiseuxBounds TraceCharts LocalSplitting RoomCap Polynomial Metric

variable {I : Type} [Fintype I] [DecidableEq I] {J : Hall}
    {O : VariationTuple} {A : TensorPresentation O I}
    {C : Cage J} {f : ∀ j, Pass C.W (O.U j)}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    {p : Placement C P (fun t => (π t).toRingHom)}
    {m det bound : ℕ} (G : NamedFrame A f p m det bound)
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    (w : Wire ⟨FI.of I, K⟩ ℓ σ)

/-- The identification with a single level in the original tower.
No representative of the grade occurs in this data. -/
structure TablePoint where
  β : J.A →+* qbar
  n : ℕ
  table : TableLevel w.M C (G.levels n)
  size : K.len ≤ n
  pos : I ↪ Fin w.r.n
  flat : ∀ i, w.r.arc (pos i).succ = 0
  origin : β.comp table.base.toRingHom = w.M.q
  ordinary : ∀ i, table.base (w.r.centre (pos i).succ) = C.aux
  centre : w.r.centre 0 = w.S.c
  arc : w.r.arc 0 = Polynomial.X
  middle : ∀ i, i ≠ 0 → i ≠ Fin.last w.r.n → w.r.arc i = 0
  closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1
  hole : w.S.c ∈ w.S.C.holes
  at_cusp : table.base w.S.c = 0

variable {G w} (a : TablePoint G w)
    {R : Type} [CommRing R] [Algebra R[X] J.A] (ev : J.A →+* R)
    (χ : R →+* ℂ)

/-- Follow the original horizontal deformation from its initial point
to the landing. All axes, base coordinates and the phase are on `w`. -/
structure TablePoint.Motion where
  u : Spin
  axis : a.table.base (w.U.u 0) = algebraMap R[X] J.A X
  h : Fin w.U.g → R
  pass : ∀ i : Fin w.U.g,
    a.table.base (w.U.u i.succ) = algebraMap R[X] J.A (Polynomial.C (h i))
  q : (Fin w.U.g → ℂ) → R →+* ℂ
  b₀ : Fin w.U.g → ℂ
  η : ℝ
  cont : ∀ r, ContinuousOn (fun z => q z r) (closedBall 0 η)
  coords : ∀ z ∈ closedBall 0 η, ∀ i, q z (h i) = b₀ i + z i
  z₀ : Fin w.U.g → ℂ
  z₁ : Fin w.U.g → ℂ
  zero : z₀ ∈ closedBall 0 η
  one : z₁ ∈ closedBall 0 η
  start : ((q z₀).comp ev).comp a.table.base.toRingHom = σ.comp w.M.q
  move : ∀ i : Fin w.U.g, z₁ i = z₀ i + subPt w.s σ (w.palette u) (some i.succ)
  end_eq : q z₁ = χ

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
