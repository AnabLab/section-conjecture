import SectionConjecture.LogBound.Coding.RealizedPlayback
import SectionConjecture.LogBound.TorusExpansion.SampledPlayback

/-!
# Analytic estimates for the issued arc of the reserved table

The same radius works for every large stage and every admissible pair.
The estimates on the padded equation list are uniform in the interpolant.
Only the arc leg needs the identities for the time, point and displacement.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open RationalJets
open scoped Classical

open Coding GroundRows OutputJets Components
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open OAI.NumberTheory.Transcendence SmallColumns PeriodBounds MovingGates.Radial
open TorusCharts Counterexample.Original.Charts TorusSamples InverseChart

variable [Algebra.IsAlgebraic ℚ k] {τ : Type} {V : TorusCharts.Values l.T τ}
  {P : V.Presentation u} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀} {b₀ : LocalData A₀ z I s}
  {K₀ : IntermediateField ℚ k} {R : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}

attribute [local instance] FixedField.number

open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
open OAI.NumberTheory.RankCircuits.EC ComplexGraph Scales PriceBounds

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {ν : Parameters l.T.origin u} {m₀ : ℕ}

set_option maxHeartbeats 400000 in
/-- The six analytic hypotheses of the priced matrix comparison for any table
arising from the prescribed interpolant. The cutoff precedes the choice of
the pair, the mesh, the interpolation, the table, and the complex embedding. -/
theorem eventually_issued_arc_playback (A : OnTower Q.ground hv hw z ν m₀)
    (c₀ : ℕ) (r : Stages f C₁) (L : RationalRows.ListBound H (P.slots ρ f.π.a))
    (E₀ : RationalRows.Extra (P.slots ρ f.π.a)) (hK : K ⊔ E₀.ground.field ≤ K₀)
    (he : α.exponent ≤ C₁) {charge : ℝ} (hc : 0 < charge) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ᶠ i in atTop,
      let κ := (r.round.k i : ℝ)
      let B := r.window.toBand
      let v := playbackShrink B κ
      let room := 1 / 2 * (v * radius)
      ∀ {a₁ s₁ : ℝ}, B.admits a₁ s₁ →
      ∀ {J : Type} (ord : J → ℕ+) (depth : J → ℝ) (ξ : J → Circle) (j : J),
        charge * κ ^ a₁ ≤ depth j →
      ∀ {s' : l.Multiple} {d' : LocalData A₀ z I s'} (Y : Interpolation A c₀ d') (n : ℕ),
      let X := Y.arc n
      let t := tint ord depth ξ j ^ (ord j : ℕ)
      ∀ {W : FI} {h d : ℕ} {hR : 1 < R} {sel vert : Fin h → Slots σ ρ f.π.a ⊕ τ}
        {anchor : Fin h} {m : ℕ} {C : ℝ}
        (Z : SmallColumns.Table Q.ground.F.val.toRingHom Q.pair Q.polys
          (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
          W d hR sel vert anchor A.den B m C κ (reservedRows (L.scaled A.pos) (r.level i) R) X)
        (ψ : Q.ground.F →ₐ[ℚ] ℂ) (side : Bool) (t₀ : ℂ)
        (pt : Slots σ ρ f.π.a ⊕ τ → ℂ) (δ : Slots σ ρ f.π.a ⊕ τ → PowerSeries ℂ),
        (side = true → t₀ = t) →
        (side = true → ∀ l, pt l = w∞.sum (PowerSeries.map ψ.toRingHom (X l)) (fun _ => t)) →
        (side = true → δ = shift (displacement ψ.toRingHom X) (fun _ => t)) →
        ∃ (M : ℝ) (g : (Slots σ ρ f.π.a ⊕ τ) → (Unit → ℂ) → ℂ),
          (side = true → 0 < v ∧ v < 1 ∧ 0 < v ^ 2 ∧ ‖t₀‖ + v ^ 2 ≤ room) ∧
          (side = true → ∀ l, w∞.HasSeries (fun _ : Unit => room) (g l)
            (PowerSeries.map ψ.toRingHom (X l))) ∧
          (side = true → ∀ l, w∞.HasSeriesAt (g l) (fun _ => t₀)
            (δ l + algebraMap ℂ (PowerSeries ℂ) (pt l))) ∧
          (side = true → ∀ l, w∞.CoeffBound (fun _ : Unit => radius)
            (PowerSeries.map ψ.toRingHom (SmallColumns.arc (R := R) A.den X l)) M) ∧
          (side = true → ∀ l, w∞.CoeffBound (fun _ : Unit => radius)
            (PowerSeries.map ψ.toRingHom (Z.quotient l)) M) ∧
          (side = true → ∀ l : ℕ, l < R →
            let tail := M * v ^ (⌊ramp B κ⌋₊ + 1) * 2
            tail ≤ playbackError B κ * (v ^ 2) ^ l ∧
              (room + ‖ψ Q.rule.t‖) ^ (2 * R - 1) * tail ≤ playbackError B κ * (v ^ 2) ^ l) := by
  let ι := Q.ground.F.val.toRingHom
  have hι : (↑(K ⊔ E₀.ground.field) : Set k) ⊆ Set.range ι :=
    fun x hx => ⟨⟨x, Q.ground.contains (hK hx)⟩, rfl⟩
  have slope : 0 ≤ complexRate Q A c₀ := by
    have hgrowth := A.growth_nonneg
    have := Q.rule.nonneg
    unfold complexRate archRate
    positivity
  obtain ⟨U, _, rows⟩ := arc_rows_over ι Q.ground.φ r L
    (RationalRows.chart_rows_over H E₀ hι) he R A.pos (D₀ := complexRate Q A c₀) A.nonneg
  let cost := max U ((A.den : ℝ) ^ R + R * (1 + A.offset))
  obtain ⟨radius, hr, bound⟩ := SmallColumns.eventually_realized_playback
    r.window.toBand R Q.ground.φ Q.rule.ne cost slope
  have grow : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  refine ⟨radius, hr, ?_⟩
  filter_upwards [rows, grow.eventually bound,
    grow.eventually (eventually_sampled_playback (Q := Q) A c₀ r.window.toBand hc hr)]
    with i row coeff sampled
  intro κ B v room a₁ s₁ adm J ord depth ξ j hj s' d' Y n X t
    W h d hR sel vert anchor m C Z ψ side t₀ pt δ ht hp hδ
  by_cases hs : side = true
  · have arch : ∀ l, Arch A.offset (complexRate Q A c₀) (PowerSeries.map Q.ground.φ (X l)) :=
      Q.rule.arc_arch (RationalRows.weight Complexity.lie) c₀ A.expansion.chart
        (Y.targets n) A.nonneg A.growth_nonneg
    have eval := row X (Q.rule.arc_clears _ c₀ A.expansion.chart (Y.targets n)) arch
    obtain ⟨M, hM, hM', first, second, factor⟩ :=
      coeff Z A.nonneg (le_max_right ..) arch (by
        intro l
        obtain ⟨g, hg, _, hu⟩ := eval l
        refine ⟨g, hg, fun w hw n => (hu w hw n).trans (Real.exp_le_exp.mpr ?_)⟩
        exact add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) _) ψ
    obtain ⟨shrink, ⟨g, glob, loc⟩, rate⟩ :=
      sampled adm ord depth ξ j hj Y ψ.toRingHom n pt δ (hp hs) (hδ hs)
    rw [ht hs]
    exact ⟨M, g, fun _ => shrink, fun _ => glob, fun _ => loc, fun _ => first,
      fun _ => second, fun _ => rate hM.le hM' factor⟩
  · exact ⟨0, fun _ _ => 0, fun h => (hs h).elim, fun h => (hs h).elim,
      fun h => (hs h).elim, fun h => (hs h).elim, fun h => (hs h).elim, fun h => (hs h).elim⟩

end
end SectionConjecture.LogBound.TorusExpansion
