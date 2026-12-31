import SectionConjecture.LogBound.LegendreBlock.CMFibreChartRead
import SectionConjecture.LogBound.LegendreBlock.CMRegister

/-!
# Ordinary and scalar flags along the common lift

Fxstart 10–31 and trmark 163–220. Keep the scalar blocks that issue
the arithmetic columns. All ordinary and scalar flags are horizontal
on the very same lift through the prescribed working mark. The
common grid bound is chosen before the angle and before the levels.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace SectionConjecture.LogBound

namespace LegendreBlock.TateLanding.Actual

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open BoundaryCosts.Physical ShearCalibration MarkedSystems DigitWindows
open Coefficients LegendreFamily FlagGeneration.CurveDetection Tangent Groups Grid
open PlaneAnchor.PlaneChart.Cubic IntegralCusp SeedEstimates SeedEstimates.CuspRoute
open SeedEstimates.ArchSlice.Wire
open scoped Grid Alphabet UpperHalfPlane

variable {H : Hall} {C : Cage H} {T : Type} [TopologicalSpace T]
    {P : MarkedLines T} {π : T → H.Pt} {hi : Complex.I ∈ H.E}
    {p : HallFrames.Placement C P (fun t => (π t).toRingHom)}
    {hc : C.cusp} (A : Actual hi p hc)

/-- The marked block selected by the actual arithmetic visits.
The frame, level, order, precision and sampling points remain free. -/
structure FibreBlock (a : ℕ) where
  block : MarkedBlock P (Fin (2*a+1))
  plays : ∀ N, (A.power a).B.L ≤ N → (A.periodChart a block).Plays N
  visits : ∀ (K : Region) {w : CuspRoute Unit}
      (F : ArithmeticSystem.TorsorFrame (powerIntegral A.spec A.f a))
      {n : ℕ} (level : TableLevel w.M C (F.T n)) (size : K.len ≤ n)
      {Z : Type} (c : ShearRoutes block.gen Z)
      (o : ExcursionOrder (fun i => (c.line i).n) w.r.n)
      (Q : Pool) (S : Bool → ℝ) (N d : ℕ),
    w.Stops → level.base '' (w.S.C.holes : Set w.S.A) = (C.holes : Set H.A) →
    ∃ col, Prescribed (b := fullBand a K) (w := w)
      F level size p (A.periodChart a block) c o Q S N d col

theorem exists_fibre_block (a : ℕ) : Nonempty (A.FibreBlock a) := by
  obtain ⟨block, plays, visits⟩ := A.booked_visits a
  exact ⟨⟨block, plays, visits⟩⟩

end LegendreBlock.TateLanding.Actual

namespace TraceCharts.BlockModel.ChosenCM.Charts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open TorusCharts TorusCharts.Centre SAV AV Vertical Polynomial LegendreBlock

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} [TopologicalSpace B.Fibre]
    {A : Type} [Finite A] {y : A → B.ring} {P : PuncturedLineData B.ring}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {H : Holes P y} {σ : k →+* ℂ}
    {cont : ∀ z : B.ring, Continuous fun x : B.Fibre => σ (x z)}
    {a : LegendreBlock.Pair (2 : E)⁻¹} {w : ℂ} {ρ : ℝ}
    {O : OriginChart G} {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}
    {m : ℕ} {ε : ℝ} {S : ChosenCM H σ cont a w}
    {b : PathBoxes S.paths.routes.path S.paths.routes.patches ε (m + 2)}
    {r : (S.paths.routes.diagram b).OnCover s z σ}
    {T : Type} [CommRing T] [IsDomain T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
    {Q : PuncturedLineData T} {Y : A → T} {M : BlockModel r p q P Q Y}
    {cm : M.HasCMHoles} {W : M.CMFibre cm} (D : S.Charts b r W ρ)

/-- The strict inequality on the pairing is the slack used by
`ArchSlice.chart_grade`. Horizontality is in the logarithmic coordinate. -/
def PlaysOn {I : Type} [Fintype I] [DecidableEq I] {β : MarkedBlock W.lines I}
    (F : ArchChart β) (N₀ : ℕ) : Prop :=
  F.Plays N₀ ∧ (∀ t, (F.B t).L < N₀) ∧ ∀ (x : B.Fibre) (v : ℂ),
    ‖Complex.exp v‖ < ρ → MumfordTate.H.VHS.Horizontal (F.F ∘ (D.chart x).mark) v

theorem playsOn_of_plays {I : Type} [Fintype I] [DecidableEq I]
    {β : MarkedBlock W.lines I} {F : ArchChart β} {N₀ : ℕ}
    (h : F.Plays N₀) (room : ∀ t, (F.B t).L < N₀) : D.PlaysOn F N₀ :=
  ⟨h, room, fun x _ hv => (D.chart x).horizontal h hv⟩

/-- Choose the blocks before fixing a scale. Both systems admit
the same enlarged scale throughout the disk. The scalar columns
use `(R j).visits`, and their paths can use `D.additional`. -/
theorem common_plays {J : Type} [Finite J] (d : J → ℕ) :
    ∃ (R : ∀ j, W.scalar.FibreBlock (d j)) (N₀ : ℕ), 1 ≤ N₀ ∧
      ∀ N₁ ≥ N₀, (∀ i, D.PlaysOn ((D.l i).arch W.aux) N₁) ∧
        ∀ j, D.PlaysOn (W.scalar.periodChart (d j) (R j).block) N₁ := by
  let R := fun j => (W.scalar.exists_fibre_block (d j)).some
  let height := fun j => (W.scalar.power (d j)).B.L
  obtain ⟨n₀, bound⟩ := (Set.finite_range height).bddAbove
  let N₀ := max n₀ a.variation.pairing.L + 1
  have pos : 1 ≤ N₀ := Nat.succ_pos _
  refine ⟨R, N₀, pos, ?_⟩
  intro N₁ hN₁
  constructor
  · intro i
    apply D.playsOn_of_plays ((D.l i).plays W.aux (pos.trans hN₁))
    intro t
    change a.variation.pairing.L < N₁
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) hN₁
  · intro j
    have h : (W.scalar.power (d j)).B.L < N₁ :=
      lt_of_lt_of_le (Nat.lt_succ_of_le
        ((bound (Set.mem_range_self j)).trans (le_max_left _ _))) hN₁
    exact D.playsOn_of_plays ((R j).plays N₁ h.le) (fun _ => h)

end TraceCharts.BlockModel.ChosenCM.Charts
end SectionConjecture.LogBound
end
