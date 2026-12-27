import SectionConjecture.LogBound.MarkedCentres.GridCover

/-!
# Choosing the height and rate before the packets

Trperiod 982–1013 and trmean 190–268. The height of the moving
discs is fixed before the frequency windows, levels or scale. The
rate covers both families, allowing the seed fare to depend on the level.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCentres

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking AGp.Mark JointPlan PeriodBoxes Sampling

variable [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)

open CategoryTheory AlgebraicGeometry Limits TraceCharts Trace TraceRows
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {n N : ℕ} {V : Universal (target f.π.toProjector) n}
  {Uᵣ : ScalarOpen V.family} {Kᵣ L : Type} [Field Kᵣ] [Field L]
  [Algebra (MvPolynomial (Fin n) Uᵣ.C.R) Kᵣ] [Algebra Kᵣ L]
  {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ L} {J I Hᵣ : Type} {Dᵣ : Bᵣ.Paths J I Hᵣ}
  {σᵣ : k →+* ℂ} {sᵣ : V.family.Normalized l.T}
  {ι : Type} {zᵣ : ι → l.T.R} {Cᵣ : Dᵣ.OnCover sᵣ zᵣ σᵣ}
  {Tᵣ : Type} [CommRing Tᵣ] {pᵣ : Bᵣ.ring[X] →+* Tᵣ} {qᵣ : Tᵣ →+* Bᵣ.ring}
  {Pᵣ : PuncturedLineData Bᵣ.ring} {Q : PuncturedLineData Tᵣ}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

variable [IsDomain Tᵣ]
  {A : Type} {Y : A → Tᵣ} (R : BlockModel Cᵣ pᵣ qᵣ Pᵣ Q Y)
  {Eᵣ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ Eᵣ]
  {cᵣ : Eᵣ} {a : LegendreBlock.Pair cᵣ}

variable [Fintype J] [DecidableEq J] [FiniteDimensional Kᵣ L]

open OAI.Analysis.Harmonic MeasureTheory Arith ReceiverCost RowLaws PriceRows
open scoped OAI.Analysis.Harmonic EmbeddingLaw
open CostedLists Volume SignedSamples Scored Trace MarkedCatalogue
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot FullRows LocalSplitting Specialize Receiver
open Receiver.Pullback
attribute [local instance] Packet.positive TraceRows.Slots.outer_prob
attribute [local instance] PairPatch.ring PairPatch.alg
attribute [local instance] PairPatch.RightData.ring PairPatch.RightData.alg
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable (org : Origin f.π.A f.π.a)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < f.π.a)

variable {X₁ I₀ : Type} [Fintype X₁] [Fintype I₀]
  {slot : X₁ → l.T.R} {δ : I₀ → l.T.R} (patch : PairPatch l.T Cᵣ.P.d slot δ)
  (rightData : patch.RightData)
  (hz : patch.atOrigin.toRingHom.comp patch.plus.toRingHom = Cᵣ.P.zeroPoint)

variable (i₀ : ι₀) (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts i₀).locus ≤
    (principalEmb l.T Cᵣ.P.d).opensRange)
  (hopen : IsOpenImmersion (pairMap l.T patch.left patch.right))

include hT hopen in
set_option maxHeartbeats 400000 in
/-- The same chart and compact region work on every later scale and every
choice of the levels. The cusp depth is linear in the rounded scale. -/
theorem grid_before_stage [Algebra.IsAlgebraic ℚ k]
    {Γ : Type} [Group Γ] [Finite Γ] (F₀ : Torsor R.M.line.B Γ)
    (K' : IntermediateField ℚ k) [FiniteDimensional ℚ K'] :
    ∃ H₀ ≥ (1 : ℝ), ∀ (C₀ : ℝ), 2 * H₀ < C₀ →
    ∀ (V₁ L₁ : ℕ) (rate : ℝ), 0 ≤ rate →
    movingRate H₀ C₀ (V₁ + 1) L₁ + seedRate C₀ V₁ L₁ ≤ rate →
    ∀ {E : IntermediateField f.π.F ℂ_[p]},
    TorusCharts.Contains (f := f) E (R.graph_field f.π.toProjector K').choose →
    ∀ {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))} (w : Box f.π.A (2 * f.π.a) U₀),
    U₀ ⊆ TraceRows.good (Cut.divisors org cuts hg).M →
    ∀ {C₁ : ℕ} (r : Stages f C₁) (i : ℕ), 2 ≤ (r.round.k i : ℝ) →
    ∀ (L₀ : ℝ), 0 ≤ L₀ → L₀ ≤ (r.round.k i : ℝ) →
    ∀ {E' : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E']
      {cᵣ : E'} {a : LegendreBlock.Pair cᵣ} {Λ₀ : Type} [DecidableEq Λ₀] [Fintype Λ₀]
      (paths : Λ₀ → Pass R.cage.W (chart cᵣ).U)
      (frames : ∀ i, BlockFrames R.cage a (paths i))
      (levels : Λ₀ → ℕ) {b₀ : ℕ} (h₀ : 1 ≤ b₀), (∀ i, b₀ ≤ levels i) →
    ∀ (B₁ F₁ : ℝ),
    GridCover (H := H) (W := W) (B := B) (r := r) (E := E) (i := i)
      w R paths frames levels org cuts hg patch rightData hz h₀ (H₀ := H₀) (L₀ := L₀)
      (C₀ * r.round.k i) rate V₁ L₁ B₁ F₁ := by
  obtain ⟨H₀, hH, P₀, hP, discs⟩ := R.exists_period_discs (targetCart f.π.toProjector)
    org cuts hg i₀ F₀ (incl_isIntegral f.π.toProjector) hT
  refine ⟨H₀, hH, ?_⟩
  intro C₀ hc V₁ L₁ rate ha hrate E hK U₀ w hU C₁ r i hk L₀ hL hl E' _ cᵣ a Λ₀ _ _
    paths frames levels b₀ h₀ hi B₁ F₁
  let x₀ := (Cᵣ.P.fibreEquiv Bᵣ.ring).symm R.fibre.some
  let χ := (IsAlgClosed.lift (R := ℚ) (S := k) (M := qbar)).toRingHom
  let v := χ.comp (x₀.toRingHom.comp R.coverBase)
  obtain ⟨disc, hb⟩ := discs L₀ hL
  have hC : 0 ≤ C₀ := by linarith
  have hK₀ : H₀ * (1 + L₀) < C₀ * r.round.k i := by
    calc
      _ ≤ H₀ * (2 * (r.round.k i : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * H₀ * (r.round.k i : ℝ) := by ring
      _ < _ := mul_lt_mul_of_pos_right hc (by linarith)
  exact covered_at_grid w R paths frames levels org cuts hg patch rightData hz h₀ i₀ hT disc hb
    _ rate V₁ L₁ B₁ F₁ hopen hU ha K' hK
    (tape_cutoff w R paths frames levels org cuts hg patch rightData hz h₀ hi v i₀ hT disc hb
      _ rate V₁ L₁ B₁ F₁ hP hH hL hK₀ hk hl hC le_rfl hrate)

end SectionConjecture.LogBound.MarkedCentres
