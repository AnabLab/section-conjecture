import SectionConjecture.LogBound.LegendreBlock.CMFibreChartPlaced

/-!
# All coordinates of a single marked point on the common circle

Fxstart 10–26 and 47–57. Read the two ordinary parameters and the
CM parameter in the actual passes of the interpolated model. Every
logarithm of a given sample uses the same chart. The corresponding
marks need not coincide after a turn.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence PeriodBounds
open MarkedSystems HodgeBounds VolumeComparison MeasureTheory Filter
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily

namespace LegendreBlock.Lines

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E} {a : Pair c}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}

/-- Both Legendre parameters at a mark of the covering space. -/
theorem parameters (l : Lines P a) (t : P.Y) :
    coord (a.x₁.lift (l.mark t)) = (c : ℂ) * P.z t ∧
    coord (a.x₂.lift (l.mark t)) = (c : ℂ) * l.y (P.base t) * P.z t /
      (1 + (l.y (P.base t) - 1) * P.z t) := by
  have x : (chart c).U.eval (l.mark t) ((chart c).open.X none) = P.z t := by
    change (chart c).open.coord ((chart c).U.loc (l.mark t)) none = _
    rw [l.agrees, l.place]
    rfl
  have y : (chart c).U.eval (l.mark t) ((chart c).open.X (some ())) = l.y (P.base t) := by
    change (chart c).open.coord ((chart c).U.loc (l.mark t)) (some ()) = _
    rw [l.agrees, l.place]
    rfl
  constructor
  · rw [a.coord₁, x]
  · simpa only [x, y] using a.coord₂ (l.mark t)

end LegendreBlock.Lines

namespace TraceCharts.BlockModel.ChosenCM.Charts

open TorusCharts TorusCharts.Centre SAV AV Vertical Polynomial LegendreBlock
open MovingGates.Vertical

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

/-- Read the ordinary parameters through the passes of the frame
towers. The scalar uses the same mark of the same cage. -/
def Reads (x : B.Fibre) (u : ℂ) (t : W.lines.Y) : Prop :=
  W.lines.co t = (x, u) ∧
  coord (W.scalar.f.lift (W.placement.mark t)) = Complex.I * u ∧
  ∀ i, let v := σ (x (y i))
    let m₀ := (D.f i).lift (W.placement.mark t)
    coord (a.x₁.lift m₀) = (↑((2 : E)⁻¹) : ℂ) * u ∧
    coord (a.x₂.lift m₀) = (↑((2 : E)⁻¹) : ℂ) * v * u / (1 + (v - 1)*u)

theorem reads_of_mark {x : B.Fibre} {u : ℂ} {t : W.lines.Y}
    (ht : W.lines.co t = (x,u)) : D.Reads x u t := by
  have base : W.lines.base t = x := congrArg Prod.fst ht
  have val : W.lines.z t = u := congrArg Prod.snd ht
  refine ⟨ht, ?_, ?_⟩
  · change (line M.hall.E).H.eval (W.scalar.f.lift (W.placement.mark t))
      ((line M.hall.E).X ()) = _
    rw [W.scalar.f.eval_lift, RingHom.comp_apply, W.scalar.projection, map_mul]
    let i : M.hall.E := ⟨Complex.I, cm.hi⟩
    exact congrArg₂ (· * ·) ((M.cage.W.loc (W.placement.mark t)).commutes i)
      ((W.placement.val t).trans val)
  · intro i
    have h := (D.l i).parameters t
    rw [(D.agree i).2.1 t, base, val, (D.agree i).2.2 x] at h
    exact h

theorem reads (x : B.Fibre) {v : ℂ} (hv : ‖Complex.exp v‖ < ρ) :
    D.Reads x (Complex.exp v) ((D.chart x).mark v) :=
  D.reads_of_mark (Prod.ext ((D.chart x).base v) ((D.chart x).z_eq hv))

/-- The threshold precedes even the finite list of orders. The
hyperbolic point varies on the original marked sheet, with clearance
at scale H. Its Legendre parameter is i w, and the cubic uses −w². -/
theorem at_roots (hρ : 0 < ρ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ k₀ : ℝ in atTop, ∀ {J : Type} [Finite J] (m₀ : ℕ+) (e : J → ℕ+)
      (S₀ : Bool → ℝ), S₀ false = C*k₀/2 → ∀ H₀ ≥ max 1 C,
    ∃ (order ratio : ℕ+) (d : J → ℕ+), order = m₀ * ratio ∧
      (∀ j, order = e j * d j ∧
        MeasurePreserving (fun θ : Circle => θ ^ (d j).val) circleMeasure circleMeasure ∧
        MeasurePreserving (fun θ : Circle => (θ ^ (d j).val) ^ 2) circleMeasure circleMeasure) ∧
      ∀ θ : Circle, let u := vertical order S₀ θ ^ order.val
        u = vertical m₀ S₀ (θ ^ ratio.val) ^ m₀.val ∧
        (∃ v : ℂ, Complex.exp v = u) ∧
        ∀ v : ℂ, Complex.exp v = u → ‖Complex.exp v‖ < ρ ∧
        ∀ x : B.Fibre, let t := (D.chart x).mark v
          W.lines.Admits H₀ k₀ t ∧ D.Reads x u t ∧
          coord (W.scalar.f.lift (W.placement.mark t)) ^ 2 =
            -((Real.exp (-(C*k₀)) : ℂ) / ((rootHalo order).turn (θ ^ 2) : ℂ)) ∧
          ∀ j, D.Reads x (vertical (e j) S₀ (θ ^ (d j).val) ^ (e j).val) t := by
  filter_upwards [FibreChart.root_room hρ hC] with k₀ h
  intro J _ m₀ e S₀ depth H₀ hH
  obtain ⟨order, ratio, d, ho, -, hd⟩ := MovingGates.Vertical.simultaneous m₀ e C k₀ S₀ depth
  refine ⟨order, ratio, d, ho, fun j => ⟨(hd j).1, (hd j).2.1, (hd j).2.2.1⟩, ?_⟩
  intro θ u
  have size : ‖u‖ = Real.exp (-(C*k₀/2)) := by
    change ‖vertical order S₀ θ ^ order.val‖ = _
    rw [FibreChart.root_size, depth]
  have nz : u ≠ 0 := norm_pos_iff.mp (by rw [size]; exact Real.exp_pos _)
  refine ⟨FibreChart.project ho S₀ θ, ⟨Complex.log u, Complex.exp_log nz⟩, ?_⟩
  intro v hv
  have small : ‖Complex.exp v‖ < ρ := by
    rw [hv, size]
    linarith [h.2, Real.exp_pos (-(C*k₀/2))]
  refine ⟨small, ?_⟩
  intro x t
  have read : D.Reads x u t := by rw [← hv]; exact D.reads x small
  refine ⟨(D.chart x).admits h.1 hC hH ((congrArg norm hv).trans size) h.2,
    read, ?_, fun j => ?_⟩
  · have sq : u ^ 2 = (Real.exp (-(C*k₀)) : ℂ) / ((rootHalo order).turn (θ ^ 2) : ℂ) := by
      change (vertical order S₀ θ ^ order.val) ^ 2 = _
      rw [FibreChart.project ho, projected_square ho, depth, show 2 * (C*k₀/2) = C*k₀ by ring]
    rw [read.2.1, mul_pow, Complex.I_sq, neg_one_mul, sq]
  · rw [← FibreChart.project (hd j).1]
    exact read

end TraceCharts.BlockModel.ChosenCM.Charts
end SectionConjecture.LogBound
end
