import SectionConjecture.LogBound.TorusExpansion.RowOriginTable
import SectionConjecture.LogBound.SeedEstimates.RowClocks

/-!
# Read the retained table from the clocked row test

The test at a nominated lift supplies a proof that the row is available.
Use that proof for the sample, the equation embedding and both endpoint
logarithms. The table and the two extensions are already fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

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

variable {ν : Parameters l.T.origin u} {m₀ c₀ : ℕ}
  {A : OnTower Q.ground hv hw z ν m₀} {Y : Interpolation A c₀ b₀}

open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
open OAI.NumberTheory.RankCircuits.EC ComplexGraph Scales PriceBounds MarkedSystems
open PriceChange.RoleSlots (BeltAxes time)
open OAI.Analysis.Harmonic

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

open PeriodBounds.ExactCosts MarkedDraws MarkedCentres
open SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
open JointPlan.Centres.FactorialColumns WireSide
attribute [local instance] Packet.ground Packet.tower

variable {region : Set (D.S → ℂ_[p])} {t i q : ℕ} {pkt : Packet r E D B₀ region t i q}
    {label : pkt.Label} (L : RationalRows.ListBound H (P.slots ρ f.π.a))
    (graph : RationalJets.ExtendsChange) (smooth : H.Smooth) (centre : Centre pkt label H)
    (w : qbar →+* ℂ) (W : FI) (d : ℕ)
    (axis : Fin (2 * f.π.a) ↪ τ) (vertical : Fin (2 * f.π.a) ↪ Slots σ ρ f.π.a)

set_option maxHeartbeats 400000 in
/-- Specialize the test from `LegsOn.held_tape_tests` at a retained
packet. All sample estimates are conditional on the row being present.
The test provides that witness, even when the sample depends on it. -/
theorem Interpolation.TableAt.hold_clocked_row {good : Prop}
    (samples : good → Reserved.Sample (Reserved.select axis vertical))
    {hR : 1 < R} {anchor : Fin (2 * f.π.a)}
    {G₁ H₁ : Hall} {pass : Pass G₁ H₁} {logs : Fin (2 * f.π.a) → C(H₁.Mark, ℂ)}
    {window : Set G₁.Mark} {charge T₀ ε η bound radius cost moving : ℝ}
    {n scale : ℕ}
    (tables : Y.TableAt r L W d hR
      (fun j => Reserved.select axis vertical (.inl j))
      (fun j => Reserved.select axis vertical (.inr j)) anchor pass logs window
      charge T₀ ε η bound radius cost moving n i scale)
    {e₁ s₁ : ℝ} (adm : r.window.toBand.admits e₁ s₁) (hk : 1 ≤ (scale : ℝ))
    {Δ : Type} {o₁ n₁ r₁ : ℕ} (belt : BeltAxes Δ o₁ n₁ r₁ e₁ charge)
    (ω : UnitAddTorus (Fin o₁)) {N : ℕ} (rampRoot tb ta : ℂˣ)
    {vb va : G₁.Mark} (mb : vb ∈ window) (ma : va ∈ window) :
    let B := r.window.toBand
    let κ := (scale : ℝ)
    let V₁ := Reserved.points (Slots σ ρ f.π.a) τ
    let T₁ := Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count
    let row := fun hi : good => tableRow L graph smooth centre w W d axis vertical (samples hi) A
    let ψ := w.comp centre.ext.toQ
    let β := ψ.comp Q.ground.F.val.toRingHom
    let τ₁ := β.toRatAlgHom
    let value := Units.mk0 (τ₁ Q.pair.β) ((map_ne_zero τ₁).mpr Q.basis_nonzero)
    let ord := belt.ord.arc (Δ := Δ)
    let depth := belt.dep.arc (Δ := Δ) κ s₁
    let ξ := belt.layout.phase belt.wind belt.shift ω
    let τ₀ : Unit → ℂ := fun _ => tint ord depth ξ time ^ (ord time : ℕ)
    let zb := fun j => logs j (pass.lift vb)
    let za := fun j => logs j (pass.lift va)
    ∀ (generators : ∀ hi, (row hi).chart.equationGenerators = T₁),
    (∀ hi, (row hi).chart.ReadOrdinary B κ) →
    (tb ^ N).val = τ₁ Q.rule.t →
    (∀ hi, (samples hi).Clocked κ s₁ (rampRoot ^ N) (ta ^ N).val) →
    (∀ hi, ‖(samples hi).time‖ < T₀) →
    (∀ hi j, ‖(samples hi).point j‖ ≤ Real.exp (κ ^ (B.α + 10 * B.upper)) ∧
      ‖((samples hi).point j)⁻¹‖ ≤ Real.exp κ) →
    (∀ hi, (samples hi).time = τ₀ ()) →
    (∀ hi j, (samples hi).point j = w∞.sum (PowerSeries.map β (Y.arc (r.level i) j)) τ₀) →
    (∀ hi, (samples hi).delta = shift (displacement β (Y.arc (r.level i))) τ₀) →
    ∀ {cb : Fin (2 * f.π.a) → ℂ}
      {S : MarkedWires.Shape} {J : Ranks.Hodge (2 * f.π.a) d R} {data : HodgeData S J}
      {main : Location data false} {arc : Location data true}
      {X : Extension main} {Z : Extension arc},
    clockedRowTest V₁ T₁ W (2 * f.π.a) d R
      B ⟨p, Fact.out⟩ (R + L.size) scale s₁ value (rampRoot ^ N) A.den
      (τ₁ Q.rule.t) (ta ^ N).val (good := good) (U := fun hi => (row hi).chart.pointVariables.α)
      (fun hi => Reserved.RowOrigin (row hi) (T := T₁)
        (Equiv.cast (congrArg FI.α (generators hi))).toEmbedding d)
      (fun hi => (samples hi).point) cb
      (fun hi j => (samples hi).point ((row hi).chart.torusAndLie (.inl j)))
      zb za data main arc X Z →
    HeldTable B V₁ T₁ W (2 * f.π.a) d (R + L.size) A.den n scale N anchor Q.pair Q.polys
      hR bound T₀ s₁ η cost moving (τ₁ Q.rule.t) value rampRoot tb ta zb za
      data main arc X Z := by
  intro B κ V₁ T₁ row ψ β τ₁ value ord depth ξ τ₀ zb za generators
    ordinary root clocked small sharp timeEq pointEq deltaEq cb S J data main arc X Z test
  obtain ⟨hi, installed, expb, expa⟩ := test
  -- This chart uses the complete generator list, so the cast along
  -- generators hi is definitionally the identity embedding.
  exact Interpolation.TableAt.hold_row L graph smooth centre w W d axis vertical (samples hi)
    tables adm hk belt ω (N := N) rampRoot tb ta mb ma
    (ordinary hi) root (clocked hi) (small hi) (sharp hi) (timeEq hi) (pointEq hi) (deltaEq hi)
    installed expb expa

end SectionConjecture.LogBound.TorusExpansion
