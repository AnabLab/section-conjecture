import SectionConjecture.LogBound.TorusExpansion.BeltLegs
import SectionConjecture.LogBound.TorusExpansion.IssuedArcPlayback

/-!
# Table estimates at the retained belt sample

Use the clock, point and displacement readings of one sample on the
issued axes. A single coefficient radius works on both legs, with
the series identities required only on the arc.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components MovingGates.Radial Arith PeriodBounds
open OAI.NumberTheory.RankCircuits.EC TorusExpansion

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

/-- The six analytic premises of the paid table comparison, with the
translation radius fixed to the square of the shrink factor. -/
def Table.Germs {F K : Type} [Field F] [NumberField F] [Field K] {V : FI}
    {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Coding.OutputJets.Pair V p θ R}
    {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
    {sel vert : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
    {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
    {x : V.α → PowerSeries F} (Z : Table ι q b T W d hR sel vert anchor a B m c k E x)
    (e : F →ₐ[ℚ] ℂ) (side : Bool) (t : ℂ) (pt : V.α → ℂ) (δ : V.α → PowerSeries ℂ)
    (r : ℝ) : Prop :=
  let v := playbackShrink B k
  let room := 1 / 2 * (v * r)
  ∃ (M : ℝ) (g : V.α → (Unit → ℂ) → ℂ),
    (side = true → 0 < v ∧ v < 1 ∧ 0 < v ^ 2 ∧ ‖t‖ + v ^ 2 ≤ room) ∧
    (side = true → ∀ l, w∞.HasSeries (fun _ : Unit => room) (g l)
      (PowerSeries.map e.toRingHom (x l))) ∧
    (side = true → ∀ l, w∞.HasSeriesAt (g l) (fun _ => t)
      (δ l + algebraMap ℂ (PowerSeries ℂ) (pt l))) ∧
    (side = true → ∀ l, w∞.CoeffBound (fun _ : Unit => r)
      (PowerSeries.map e.toRingHom (arc (R := R) a x l)) M) ∧
    (side = true → ∀ l, w∞.CoeffBound (fun _ : Unit => r)
      (PowerSeries.map e.toRingHom (Z.quotient l)) M) ∧
    (side = true → ∀ l : ℕ, l < R →
      let tail := M * v ^ (⌊ramp B k⌋₊ + 1) * 2
      tail ≤ playbackError B k * (v ^ 2) ^ l ∧
        (room + ‖e θ‖) ^ (2 * R - 1) * tail ≤ playbackError B k * (v ^ 2) ^ l)

end SectionConjecture.LogBound.Coding.SmallColumns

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
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {l : o.Charts f.π.toProjector}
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
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {K₀ : IntermediateField ℚ k} {R : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}

attribute [local instance] FixedField.number

open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
open OAI.NumberTheory.RankCircuits.EC ComplexGraph Scales PriceBounds

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {ν : Parameters l.T.origin u} {m₀ : ℕ}

open PriceChange.RoleSlots (BeltAxes time)
open OAI.Analysis.Harmonic

set_option maxHeartbeats 400000 in
/-- Evaluate the uniform table bound on the issued axes and the actual
sample. The comparison location can be chosen after the sample. -/
theorem eventually_sampled_table_germs (A : OnTower Q.ground hv hw z ν m₀)
    (c₀ : ℕ) (r : Stages f C₁) (L : RationalRows.ListBound H (P.slots ρ f.π.a))
    (E₀ : RationalRows.Extra (P.slots ρ f.π.a)) (hK : K ⊔ E₀.ground.field ≤ K₀)
    (he : α.exponent ≤ C₁) {charge : ℝ} (hc : 0 < charge) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ᶠ i in atTop,
      let κ := (r.round.k i : ℝ)
      let B := r.window.toBand
      ∀ {a₁ s₁ : ℝ}, B.admits a₁ s₁ →
      ∀ {Δ : Type} {o₁ n₁ r₁ : ℕ} (belt : BeltAxes Δ o₁ n₁ r₁ a₁ charge)
        (ω : UnitAddTorus (Fin o₁)) {s' : l.Multiple} {d' : LocalData A₀ z I s'}
        (Y : Interpolation A c₀ d') (n : ℕ) (ψ : k →+* ℂ),
      let ord := belt.ord.arc (Δ := Δ)
      let depth := belt.dep.arc (Δ := Δ) κ s₁
      let ξ := belt.layout.phase belt.wind belt.shift ω
      let τ₀ : Unit → ℂ := fun _ => tint ord depth ξ time ^ (ord time : ℕ)
      let β := ψ.comp Q.ground.F.val.toRingHom
      let X := Y.arc n
      ∀ {h : ℕ} {slots : (Fin h ⊕ Fin h) ↪ (Slots σ ρ f.π.a ⊕ τ)} (b : Reserved.Sample slots),
        b.time = τ₀ () →
        (∀ j, b.point j = w∞.sum (PowerSeries.map β (X j)) τ₀) →
        b.delta = shift (displacement β X) τ₀ →
      ∀ {W : FI} {d : ℕ} {hR : 1 < R} {sel vert : Fin h → Slots σ ρ f.π.a ⊕ τ}
        {anchor : Fin h} {m : ℕ} {C : ℝ}
        (Z : SmallColumns.Table Q.ground.F.val.toRingHom Q.pair Q.polys
          (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
          W d hR sel vert anchor A.den B m C κ (reservedRows (L.scaled A.pos) (r.level i) R) X)
        (side : Bool) (t : ℂ) (pt : Slots σ ρ f.π.a ⊕ τ → ℂ)
        (δ : Slots σ ρ f.π.a ⊕ τ → PowerSeries ℂ),
        (side = true → t = b.time) → (side = true → pt = b.point) →
        (side = true → δ = b.delta) → Z.Germs β.toRatAlgHom side t pt δ radius := by
  obtain ⟨radius, hr, all⟩ :=
    eventually_issued_arc_playback (Q := Q) A c₀ r L E₀ hK he hc
  refine ⟨radius, hr, ?_⟩
  filter_upwards [all] with i get
  intro κ B a₁ s₁ adm Δ o₁ n₁ r₁ belt ω s' d' Y n ψ ord depth ξ τ₀ β X
    h slots b clock point delta W d hR sel vert anchor m C Z side t pt δ ht hp hd
  have valid : B.admits belt.dep.a s₁ := by
    rw [belt.exponent]
    exact adm
  have cost : depth time = charge * κ ^ belt.dep.a :=
    congrArg (fun x : ℝ => x * κ ^ belt.dep.a) belt.time
  exact get valid ord depth ξ time cost.ge Y n Z β.toRatAlgHom side t pt δ
    (fun hs => (ht hs).trans clock) (fun hs j => (congrFun (hp hs) j).trans (point j))
    (fun hs => (hd hs).trans delta)

end SectionConjecture.LogBound.TorusExpansion
