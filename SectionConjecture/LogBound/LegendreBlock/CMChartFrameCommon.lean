import SectionConjecture.LogBound.LegendreBlock.CMChartFrameVisits
import SectionConjecture.LogBound.LegendreBlock.CMFibreChartPlays

/-!
# Scalar visits on the simultaneous ordinary and CM chart

Fxstart 10–57, trmark 163–220 and trcal 194–258. Fix the common
plays, the shafts and the full arithmetic towers before sampling.
At pitch Ck/2 the scalar excursions and the horizontal flags use
one mark on the logarithmic chart. The argument on an issued page
is the private slot of the descended board, at the original depth.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace SectionConjecture.LogBound

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter MeasureTheory
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux Matrix
open BoundaryCosts.Physical ShearCalibration MarkedSystems DigitWindows
open Coefficients LegendreFamily FlagGeneration.CurveDetection Tangent Groups Grid
open PlaneAnchor.PlaneChart.Cubic IntegralCusp SeedEstimates SeedEstimates.CuspRoute
open SeedEstimates.ArchSlice.Wire
open scoped Grid Alphabet UpperHalfPlane Classical

namespace LegendreBlock.FibreChart

/-- A bound uniform in the orders, levels and all scalar visits.
The half-depth controls the parameter of the pass, before squaring. -/
structure Pitch (ρ C δ R k : ℝ) : Prop where
  pos : 0 < C
  nonneg : 0 ≤ k
  room : 2 * Real.exp (-(C*k/2)) < min 1 ρ
  clear : ∀ D ≥ max (C/2) R,
    ∀ (v : CuspRoute Unit) (σ : qbar →+* ℂ), v.Stops → v.Separated σ δ R →
    ∀ (Q : Pool), Q.e = v.M.e → ∀ (S : Bool → ℝ), S false = C*k/2 →
    ∀ (wet : ∀ (θ : Circle) j f,
      Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (v.fibre j f)),
      Cleared wet k D

theorem pitch_eventually {ρ C δ R : ℝ} (hρ : 0 < ρ) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ k : ℝ in atTop, Pitch ρ C δ R k := by
  filter_upwards [root_room (lt_min one_pos hρ) hC,
    uniform_clearance (R := R) hδ (half_pos hC)] with k hk clear
  refine ⟨hC, hk.1, hk.2, ?_⟩
  intro D hD v σ st sep Q order S depth wet
  exact clear D hD v σ st sep Q order S (by rw [depth]; ring) wet

theorem Pitch.small {ρ C δ R k : ℝ} (h : Pitch ρ C δ R k)
    {S : Bool → ℝ} (depth : S false = C*k/2) : Real.exp (-S false) < min 1 ρ := by
  rw [depth]
  linarith only [h.room, Real.exp_pos (-(C*k/2))]

end LegendreBlock.FibreChart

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

open MovingGates MovingGates.Vertical LegendreBlock.FibreChart

variable {J : Type} (d : J → ℕ)

/-- Choose the entire towers before selecting any levels. One shaft
at each centre works for all the ordinary and scalar comparisons. -/
structure Markings where
  block : ∀ j, W.scalar.FibreBlock (d j)
  tower : ∀ j, ArithmeticSystem.TorsorFrame
    (powerIntegral W.scalar.spec W.scalar.f (d j))
  shaft : ∀ x, (D.chart x).Aligned W.placement
  height : ℕ
  pos : 1 ≤ height
  plays : ∀ N₁ ≥ height, (∀ i, D.PlaysOn ((D.l i).arch W.aux) N₁) ∧
    ∀ j, D.PlaysOn (W.scalar.periodChart (d j) (block j).block) N₁

theorem exists_markings [Finite J] (hρ : 0 < ρ) : Nonempty (D.Markings d) := by
  obtain ⟨block, height, pos, plays⟩ := D.common_plays d
  exact ⟨⟨block, fun j => (powerIntegral W.scalar.spec W.scalar.f (d j)).reel.some,
    fun x => ((D.chart x).exists_aligned W.placement M.holes.cusp hρ).some,
    height, pos, plays⟩⟩

variable {D d} (F : D.Markings d) {C δ R κ : ℝ}

/-- Only the common argument is lifted. The marked ray above each
centre lands at the very mark used by all its horizontal flags. -/
theorem Markings.common [Finite J] (pitch : FibreChart.Pitch ρ C δ R κ)
    (m₀ : ℕ+) (e : J → ℕ+) (Δ : Bool → ℝ) (depth : Δ false = C*κ/2)
    (H₀ : ℝ) (hH : max 1 C ≤ H₀) :
    ∃ (order ratio : ℕ+) (proj : J → ℕ+), order = m₀ * ratio ∧
      (∀ j, order = e j * proj j ∧
        MeasurePreserving (fun θ : Circle => θ ^ (proj j).val) circleMeasure circleMeasure) ∧
      ∀ θ : Circle, let τ := samplePhase order Δ θ
        let v := logAt τ
        ∃ small : ‖MarkedSystems.Puiseux.q τ‖ < min 1 ρ,
          (∀ j, MarkedSystems.Puiseux.q (τ / (e j).val) =
            MovingGates.Vertical.vertical (e j) Δ (θ ^ (proj j).val)) ∧
          ∀ x : B.Fibre, let t := (D.chart x).mark v
            ((F.shaft x).ray small).lift 1 = W.placement.mark t ∧
            ((F.shaft x).ray small).ray.z 1 = τ ∧
            W.lines.Admits H₀ κ t ∧ D.Reads x (Complex.exp v) t ∧
            coord (W.scalar.f.lift (W.placement.mark t)) ^ 2 =
              -((Real.exp (-(C*κ)) : ℂ) / ((rootHalo order).turn (θ ^ 2) : ℂ)) ∧
            (∀ i, MumfordTate.H.VHS.Horizontal
              (((D.l i).arch W.aux).F ∘ (D.chart x).mark) v) ∧
            ∀ j, MumfordTate.H.VHS.Horizontal
              ((W.scalar.periodChart (d j) (F.block j).block).F ∘ (D.chart x).mark) v := by
  obtain ⟨order, ratio, proj, share, -, h⟩ :=
    MovingGates.Vertical.simultaneous m₀ e C κ Δ depth
  refine ⟨order, ratio, proj, share, fun j => ⟨(h j).1, (h j).2.1⟩, ?_⟩
  intro θ τ v
  have small : ‖MarkedSystems.Puiseux.q τ‖ < min 1 ρ := by
    change ‖MarkedSystems.Puiseux.q (samplePhase order Δ θ)‖ < min 1 ρ
    rw [sample_size]
    exact pitch.small (S := Δ) depth
  have hv : ‖Complex.exp v‖ < ρ := (lt_min_iff.mp small).2
  have size : ‖Complex.exp v‖ = Real.exp (-(C*κ/2)) :=
    (sample_size order Δ θ).trans (by rw [depth])
  have sq : Complex.exp v ^ 2 =
      (Real.exp (-(C*κ)) : ℂ) / ((rootHalo order).turn (θ ^ 2) : ℂ) := by
    change MarkedSystems.Puiseux.q (samplePhase order Δ θ) ^ 2 = _
    rw [sample_point, FibreChart.project share, projected_square share,
      depth, show 2 * (C*κ/2) = C*κ by ring]
  refine ⟨small, fun j => private_root (h j).1 (S := Δ) (S' := Δ) rfl θ, ?_⟩
  intro x t
  obtain ⟨mark, log⟩ := (F.shaft x).endpoint small
  have read : D.Reads x (Complex.exp v) t := D.reads x hv
  obtain ⟨ordinary, scalar⟩ := F.plays F.height le_rfl
  refine ⟨mark, log, (D.chart x).admits pitch.nonneg pitch.pos hH size
    (pitch.room.trans_le (min_le_right _ _)), read, ?_,
    fun i => (ordinary i).2.2 x v hv, fun j => (scalar j).2.2 x v hv⟩
  rw [read.2.1, mul_pow, Complex.I_sq, neg_one_mul, sq]

variable (j : J) (K₀ : Region) {v : CuspRoute Unit} {n₀ : ℕ}
    (level : TableLevel v.M M.cage ((F.tower j).T n₀))
    (st : v.Stops) (cusp : level.base v.S.c = 0)

/-- For a fixed level, the chosen lift precedes all the remaining
data of the scalar table, including the private root projection. -/
def Markings.frame (x : B.Fibre) (ν : qbar →+* ℂ)
    (base : (M.cmPoint x).toRingHom.comp level.base.toRingHom = ν.comp v.M.q) :
    ChartMatch (b := fullBand (d j) K₀) (w := v) (F.tower j) level W.placement (D.chart x) ν :=
  (chartMatch (b := fullBand (d j) K₀) (w := v) (F := F.tower j) (level := level)
    (F.shaft x) st base cusp).some

/-- Book the columns once, before the embedding and sampling board.
The inputs left at a visit are the identification of the issued level,
separation, convergence, and the ordered route through the given notes.
The grid and norm estimates enter later, in ChartVisit.shifted. -/
theorem Markings.issued (size : K₀.len ≤ n₀)
    (holes : level.base '' (v.S.C.holes : Set v.S.A) = (M.cage.holes : Set M.hall.A))
    {Z : Type} (c : ShearRoutes (F.block j).block.gen Z)
    (o : ExcursionOrder (fun i => (c.line i).n) v.r.n)
    (Q₀ : Pool) (order : Q₀.e = v.M.e) (Δ' : Bool → ℝ) (N₀ d₀ : ℕ) :
    ∃ col, Prescribed (b := fullBand (d j) K₀) (w := v) (F.tower j) level size
      W.placement (W.scalar.periodChart (d j) (F.block j).block) c o Q₀ Δ' N₀ d₀ col ∧
    ∀ (x : B.Fibre) (ν : qbar →+* ℂ)
      (base : (M.cmPoint x).toRingHom.comp level.base.toRingHom = ν.comp v.M.q),
    ∀ {C δ R κ : ℝ}, FibreChart.Pitch ρ C δ R κ → v.Separated ν δ R →
    ∀ D₀ ≥ max (C/2) R, ∀ (Δ : Bool → ℝ),
    Δ false = C*κ/2 → Δ' false = Δ false →
    ∀ {e₀ proj : ℕ+}, e₀ = Q₀.e * proj →
    ∀ (wet : ∀ (θ : Circle) i f,
        Absolute ν (Q₀.tint Δ' (pair 1 θ) ∘ cuspSlot) (v.fibre i f))
      (f : Z → ℂ) (x₀ : W.lines.Y), W.lines.base x₀ = x → c.Sings f x₀ →
      W.lines.z x₀ = 1 →
      (∀ i, i ≠ 0 → i ≠ Fin.last v.r.n →
        ν (v.M.q (v.r.centre i)) =
          o.coord (W.lines.z x₀) (W.lines.aux (W.lines.base x₀)) f i) →
      c.mat.det.natAbs ≤ N₀ → Reduces (fullBand (d j) K₀).n N₀ d₀ →
      Cleared wet κ D₀ ∧ ∀ {n₁ : ℕ} (φ : Phases n₁) (u : UnitAddTorus (Fin n₁)),
        let θ := BoundaryCosts.angles φ.u' φ.j' (u, φ.θ) false
        let ψ := φ.descend proj
        let θ' := BoundaryCosts.angles ψ.u' ψ.j' (u, φ.θ) false
        let s₀ := (D.chart x).atLog (logAt (samplePhase e₀ Δ θ))
        let a₀ := F.frame j K₀ level st cusp x ν base
        Nonempty (ChartVisit (b := fullBand (d j) K₀) (w := v) (F := F.tower j)
          (level := level) (p := W.placement) wet (W.scalar.periodChart (d j) (F.block j).block)
          size c o col d₀ s₀ a₀.shift θ') ∧
        ∀ i, i = 0 ∨ i = Fin.last v.r.n →
          let value := markedAt wet θ' i (Jet.coord v.S.C v.M.F)
          value = W.lines.z s₀.atMark ∧
          coord (W.scalar.f.lift (W.placement.mark s₀.atMark)) ^ 2 = -(value ^ 2) := by
  obtain ⟨col, pick⟩ :=
    (F.block j).visits K₀ (w := v) (F.tower j) level size c o Q₀ Δ' N₀ d₀ st holes
  refine ⟨col, pick, ?_⟩
  intro x ν base C δ R κ pitch sep D₀ hD Δ depth equal e₀ proj share wet
    f x₀ hx sings start centres det red
  have clear := pitch.clear D₀ hD v ν st sep Q₀ order Δ' (equal.trans depth) wet
  refine ⟨clear, ?_⟩
  intro n₁ φ u θ ψ θ' s₀ a₀
  have hit := a₀.at_board (S := Δ) (S' := Δ') wet order share equal φ u
    (pitch.small (S := Δ) depth)
  have plays := ((F.plays F.height le_rfl).2 j).1
  obtain ⟨visit⟩ := pick.at_mark (s := s₀) (shift := a₀.shift) (θ := θ')
    clear plays hit f x₀ hx sings (by rw [start, a₀.zero, zero_add]) centres det red
  refine ⟨⟨visit⟩, ?_⟩
  intro i hi value
  have atEnd : value = W.lines.z s₀.atMark := visit.coordinate i hi
  have atLoc : W.lines.co s₀.atMark = (x, W.lines.z s₀.atMark) :=
    Prod.ext ((D.chart x).base (logAt (samplePhase e₀ Δ θ))) rfl
  refine ⟨atEnd, ?_⟩
  rw [(D.reads_of_mark atLoc).2.1, mul_pow, Complex.I_sq, neg_one_mul, atEnd]

end TraceCharts.BlockModel.ChosenCM.Charts
end SectionConjecture.LogBound
end
