import SectionConjecture.LogBound.TorusExpansion.ReservedTableBridge
import SectionConjecture.LogBound.JointPlan.Centres.JointSampledColumns
import SectionConjecture.LogBound.PhysicalRatios.Tables
import SectionConjecture.LogBound.TorusSamples.InstalledShutter

/-!
# A single physical table on the retained stages

Choose the constant for the physical code, the inverse exponent and
the coefficient radius before the schedule. At a retained index the
same arc yields the nonarchimedean truncation bound and the two
complex estimates, including at all later choices of a belt sample.
The equation list in both comparisons uses the interpolant denominator.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Scales JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components

variable {F K : Type} [Field F] [NumberField F] [Field K] {V : FI}
    {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Coding.OutputJets.Pair V p θ R}
    {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
    {sel vert : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
    {E E' : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
    {x : V.α → PowerSeries F}

/-- Neither coefficient estimate changes under the column identification. -/
theorem Table.onRows_germs (Z : Table ι q b T W d hR sel vert anchor a B m c k E x)
    (eq : E' = E) (e : F →ₐ[ℚ] ℂ) (side : Bool) (t : ℂ)
    (pt : V.α → ℂ) (δ : V.α → PowerSeries ℂ) (r : ℝ) :
    (Z.onRows eq).Germs e side t pt δ r ↔ Z.Germs e side t pt δ r := Iff.rfl

end SectionConjecture.LogBound.Coding.SmallColumns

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

variable {ν : Parameters l.T.origin u} {m₀ c₀ : ℕ}
  {A : OnTower Q.ground hv hw z ν m₀} (Y : Interpolation A c₀ b₀)

open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
open OAI.NumberTheory.RankCircuits.EC ComplexGraph Scales PriceBounds MarkedSystems
open PriceChange.RoleSlots (BeltAxes time)
open OAI.Analysis.Harmonic

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

set_option maxHeartbeats 400000 in
/-- The conclusion at a stage is indexed separately by its packet index
and its scale. This allows transport to the genuine scheduled subsequence. -/
def Interpolation.TableAt (r : Stages f C₁) (L : RationalRows.ListBound H (P.slots ρ f.π.a))
    (W : FI) {h : ℕ} (d : ℕ) (hR : 1 < R)
    (sel v : Fin h → (Reserved.points (Slots σ ρ f.π.a) τ).α) (anchor : Fin h)
    {G₁ H₁ : Hall} (pass : Pass G₁ H₁) (logs : Fin h → C(H₁.Mark, ℂ)) (window : Set G₁.Mark)
    (charge T₀ ε η bound radius cost moving : ℝ) (n i scale : ℕ) : Prop :=
  let X := Y.arc (r.level i)
  let κ := (scale : ℝ)
  let B := r.window.toBand
  WireSide.JointSampledAt B (Reserved.points (Slots σ ρ f.π.a) τ)
    (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
    W h d (R + L.size) A.den Q.pair Q.polys hR bound T₀ η cost moving pass logs window n scale ∧
  (∀ (φ : k →+* ℂ) j, PolynomialSize (κ ^ (B.τ₁ / 2))
    (MvPolynomial.map φ (reservedRows (L.scaled A.pos) (r.level i) R j))) ∧
  (∀ j, ‖completion k p (input hv hw b₀ (r.level i) j) -
      (PowerSeries.trunc (⌊κ ^ 2⌋₊ + 1) (X j)).eval₂
        ((algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom)
        (algebraMap k ℂ_[p] Q.rule.t.val)‖ ≤ Real.exp (-(κ ^ (1 + ε)))) ∧
  ∃ Z : SmallColumns.Table Q.ground.F.val.toRingHom Q.pair Q.polys
      (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
      W d hR sel v anchor A.den B (R + L.size) bound κ (reservedRows (L.scaled A.pos) (r.level i) R) X,
    ∀ {a₁ s₁ : ℝ}, B.admits a₁ s₁ →
    ∀ {Δ : Type} {o₁ n₁ r₁ : ℕ} (belt : BeltAxes Δ o₁ n₁ r₁ a₁ charge)
      (ω : UnitAddTorus (Fin o₁)) (ψ : k →+* ℂ),
    let ord := belt.ord.arc (Δ := Δ)
    let depth := belt.dep.arc (Δ := Δ) κ s₁
    let ξ := belt.layout.phase belt.wind belt.shift ω
    let τ₀ : Unit → ℂ := fun _ => tint ord depth ξ time ^ (ord time : ℕ)
    let β := ψ.comp Q.ground.F.val.toRingHom
    ∀ {slots : (Fin h ⊕ Fin h) ↪ (Slots σ ρ f.π.a ⊕ τ)} (samp : Reserved.Sample slots),
      samp.time = τ₀ () →
      (∀ j, samp.point j = w∞.sum (PowerSeries.map β (X j)) τ₀) →
      samp.delta = shift (displacement β X) τ₀ →
      ∀ (side : Bool) (t : ℂ) (pt : Slots σ ρ f.π.a ⊕ τ → ℂ)
        (δ : Slots σ ρ f.π.a ⊕ τ → PowerSeries ℂ),
        (side = true → t = samp.time) → (side = true → pt = samp.point) →
        (side = true → δ = samp.delta) → Z.Germs β.toRatAlgHom side t pt δ radius

set_option maxHeartbeats 400000 in
/-- Choose the table constants before the moving bounds and the schedule.
Each retained table comes with both comparisons, the coefficient bound
for the scaled list and the germs for all the later angular choices. -/
theorem Interpolation.retained_tables (r : Stages f C₁)
    (L : RationalRows.ListBound H (P.slots ρ f.π.a))
    (E₀ : RationalRows.Extra (P.slots ρ f.π.a)) (hK : K ⊔ E₀.ground.field ≤ K₀)
    (he : α.exponent ≤ C₁) (W : FI) {h : ℕ} (d : ℕ) (hR : 1 < R)
    (sel v : Fin h → (Reserved.points (Slots σ ρ f.π.a) τ).α) (anchor : Fin h)
    {G₁ H₁ : Hall} (pass : Pass G₁ H₁) (logs : Fin h → C(H₁.Mark, ℂ))
    {window : Set G₁.Mark} (comp : IsCompact window)
    {charge : ℝ} (hc : 0 < charge) (T₀ : ℝ) {ε η : ℝ} (hε : ε < 1)
    (hη : 0 ≤ η) (small : η < r.window.toBand.lower / 5) :
    ∃ (bound radius : ℝ) (n : ℕ), 0 ≤ bound ∧ 0 < radius ∧
    ∀ cost moving : ℝ, 0 ≤ moving →
    ∀ {survey : Flags.Survey} (u₀ : survey.Schedule) {idx : ℕ → ℕ → ℕ},
      (∀ j, idx (u₀.index j) (u₀.depth j) = u₀.index j) →
      ∀ᶠ j in atTop,
        Y.TableAt r L W d hR sel v anchor pass logs window charge T₀ ε η bound radius cost moving n
          (idx (u₀.index (j + 2)) (u₀.depth (j + 2))) ((Register.retained u₀ r.round).k j) := by
  obtain ⟨bound, hb, tables⟩ := Y.table r L E₀ hK he W d hR sel v anchor hε
  obtain ⟨radius, hr, germs⟩ :=
    eventually_sampled_table_germs (Q := Q) A c₀ r L E₀ hK he hc
  obtain ⟨n, pairs⟩ := WireSide.eventually_sampled_paid_pair r.window.toBand _
    (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count) W h d (R + L.size)
    Q.pair Q.polys hR Q.basis_nonzero bound T₀ hη small pass logs comp
  refine ⟨bound, radius, n, hb, hr, ?_⟩
  intro cost moving hmov survey u₀ idx genuine
  have joint := WireSide.eventually_joint_of_sampled_pair r.window.toBand _
    (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count) W h d (R + L.size)
    Q.pair hR Q.basis_nonzero A.pos T₀ cost moving hmov pass logs comp
  apply Register.eventually_retained_stage u₀ r.round genuine
    (test := Y.TableAt r L W d hR sel v anchor pass logs window charge T₀ ε η bound radius cost moving n)
  filter_upwards [tables, germs, r.round.increasing.tendsto_atTop.eventually pairs,
    r.round.increasing.tendsto_atTop.eventually joint,
    eventually_reserved_size r he (L.scaled A.pos) R] with i table germ pair full size
  obtain ⟨⟨Z⟩, trunc⟩ := table
  refine ⟨full pair, size, trunc, Z, ?_⟩
  intro a₁ s₁ adm Δ o₁ n₁ r₁ belt ω ψ ord depth ξ τ₀ β slots samp clock point delta
  exact germ adm belt ω Y (r.level i) ψ samp clock point delta Z

end
end SectionConjecture.LogBound.TorusExpansion
