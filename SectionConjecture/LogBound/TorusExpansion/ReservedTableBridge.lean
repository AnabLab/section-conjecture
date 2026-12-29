import SectionConjecture.LogBound.JointPlan.Centres.BasisOutput
import SectionConjecture.LogBound.JointPlan.Centres.SampledLocations
import SectionConjecture.LogBound.Register.Labels
import SectionConjecture.LogBound.PhysicalRatios.Witness
import SectionConjecture.LogBound.JointPlan.Centres.ReservedPolynomialSize
import SectionConjecture.LogBound.TorusExpansion.BranchSamples
import SectionConjecture.LogBound.TorusSamples.ReservedGeometry

/-!
# The reserved equations and the timed comparison locations

Use the same cleared list in the retained chart and the table.
Reindexing its generators by the identity inserts no new rows.
Transporting the table leaves its tape and quotient series unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Register

open Filter Scales Flags

/-- Pull an eventual assertion about the original level and scale back to
the actual packet indices. The index identity is `RowAssembly.Lists.genuine`. -/
theorem eventually_retained_stage {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop} {s : Survey}
    (u : s.Schedule) (r : Rounded K α P) {idx : ℕ → ℕ → ℕ}
    (genuine : ∀ j, idx (u.index j) (u.depth j) = u.index j)
    {test : ℕ → ℕ → Prop} (h : ∀ᶠ i in atTop, test i (r.k i)) :
    ∀ᶠ j in atTop, test (idx (u.index (j + 2)) (u.depth (j + 2))) ((retained u r).k j) := by
  have asc : StrictMono (fun j => u.index (j + 2)) :=
    u.asc.comp (show StrictMono (fun j : ℕ => j + 2) from
      fun _ _ h => Nat.add_lt_add_right h 2)
  filter_upwards [asc.tendsto_atTop.eventually h] with j hj
  rw [genuine]
  exact hj

end SectionConjecture.LogBound.Register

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

/-- Present the same physical table using a provably equal equation column. -/
def Table.onRows (Z : Table ι q b T W d hR sel vert anchor a B m c k E x)
    (eq : E' = E) : Table ι q b T W d hR sel vert anchor a B m c k E' x where
  tape := Z.tape
  coord := Z.coord
  positive := Z.positive
  coprime := Z.coprime
  price := Z.price
  equation := Z.equation
  quotient := Z.quotient
  descends j := (Z.descends j).trans (congrFun eq j).symm
  divides := Z.divides
  shared j := by
    rw [eq]
    exact Z.shared j
  first := Z.first
  second := Z.second

end SectionConjecture.LogBound.Coding.SmallColumns

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence.Groups Equations.Jet FactorialColumns

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {S : MarkedWires.Shape} {A : HodgeData S H}

/-- Padding the entire generator list by the identity preserves its equations. -/
theorem FactorialColumns.ordinary_refl (A : HodgeData S H) (W : FI) :
    let cols := onColumns A.jets.equationGenerators W A (Function.Embedding.refl _)
    cols.jets.ordinaryEquationColumn = equations R A.jets.generators := by
  intro cols
  have eq : pad (Function.Embedding.refl _) A.jets.generators = A.jets.generators :=
    funext fun j => pad_at (Function.Embedding.refl _) A.jets.generators j
  exact congrArg (equations R) eq

/-- The clock and all determinations of the logarithm survive the change of
columns. Write the input scales at their new labels. -/
def Location.forColumns {side : Bool} (p : Location A side) (T W : FI)
    (ι : A.jets.equationGenerators.α ↪ T.α) {a : ℕ} (ha : 0 < a) :
    Location (onColumns T W A ι) side where
  theta := p.theta
  theta_ne := p.theta_ne
  arcPoint := p.arcPoint
  log := p.log
  inversePeriods := p.inversePeriods
  inputScale := (onColumns T W A ι).scales a
  inputScale_ne := (onColumns T W A ι).scales_ne_zero ha
  graphlog := p.graphlog

/-- The original location supplies both readings, including on the common leg. -/
theorem Location.forColumns_read {side : Bool} (p : Location A side) (T W : FI)
    (ι : A.jets.equationGenerators.α ↪ T.α) {a : ℕ} (ha : 0 < a) :
    let z := p.forColumns T W ι ha
    z.theta = p.theta ∧ z.point = p.point ∧ z.inputScale = (onColumns T W A ι).scales a :=
  ⟨rfl, rfl, rfl⟩

end SectionConjecture.LogBound.JointPlan.Centres

namespace SectionConjecture.LogBound.TorusSamples

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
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

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres TorusCharts
attribute [local instance] Packet.ground Packet.tower

variable [Finite σ] [Finite ρ] [Algebra.IsAlgebraic ℚ k]
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i q : ℕ}
  {P : Packet r E D B W t i q} {a : P.Label}
  {τ : Type} [Finite τ] {V : Values l.T τ} {F : V.Presentation u}
  (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
  (graph : RationalJets.ExtendsChange) (smooth : H.Smooth) (C : Centre P a H)
  (w : qbar →+* ℂ) (M : FI) (d R : ℕ)
  (η : Fin (2 * f.π.a) ↪ τ) (ι : Fin (2 * f.π.a) ↪ Slots σ ρ f.π.a)
  (sample : Reserved.Sample (Reserved.select η ι))
  (ev : Even (2 * f.π.a)) (path : Reserved.Paths (2 * f.π.a))

set_option maxHeartbeats 400000 in
/-- The target is the lift underlying the marked retained row. Choosing the
reference changes the jet coordinates but preserves the original embedding,
the selectors, the full sampled displacement and the ordered equations.
Use the list scaled by the interpolant denominator on both sides. -/
theorem reserved_table_columns :
    let V₀ := Reserved.points (Slots σ ρ f.π.a) τ
    let T₀ := Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count
    let target := (reservedGeometry L hv graph smooth C w M d R η ι
      sample.delta sample.delta_zero ev path).withBasis
    ∀ {v : JointPlan.Centres.Place}
      (ref : LiftGeometry (FactorialColumns.systems V₀ T₀ M (2 * f.π.a) d R).shape ev R v)
      (rank : ref.chart.SameRanks target.chart) (omitEq : target.omitted d = ref.omitted d)
      (hR : 0 < R),
      let A := ref.data target d 0 0 0 0 0 rank omitEq hR
      let cols := FactorialColumns.onColumns T₀ M A (Function.Embedding.refl _)
      cols.jets.ordinaryEquationColumn = reservedRows L (r.level i) R ∧
        A.jets.embedding = w.comp C.ext.toQ ∧
        A.jets.torusAndLie = Reserved.select η ι ∧ A.jets.displacement = sample.delta := by
  intro V₀ T₀ target v ref rank omitEq hR A cols
  exact ⟨(FactorialColumns.ordinary_refl A M).trans
    (equations_reservedGenerators L (r.level i) R), rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
/-- A coefficient bound on the chosen rows works before and after the
installation. The bound can be supplied by `eventually_reserved_size`
before the reference basis, path, or lift is selected. -/
theorem reserved_table_sizes {Q : ℝ} (hQ : 0 ≤ Q)
    (hs : ∀ (φ : k →+* ℂ) j, PolynomialSize Q
      (MvPolynomial.map φ (reservedRows L (r.level i) R j))) :
    let V₀ := Reserved.points (Slots σ ρ f.π.a) τ
    let T₀ := Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count
    let target := (reservedGeometry L hv graph smooth C w M d R η ι
      sample.delta sample.delta_zero ev path).withBasis
    ∀ {v : JointPlan.Centres.Place}
      (ref : LiftGeometry (FactorialColumns.systems V₀ T₀ M (2 * f.π.a) d R).shape ev R v)
      (rank : ref.chart.SameRanks target.chart) (omitEq : target.omitted d = ref.omitted d)
      (hR : 0 < R),
      let A := ref.data target d 0 0 0 0 0 rank omitEq hR
      let cols := FactorialColumns.onColumns T₀ M A (Function.Embedding.refl _)
      A.jets.EquationSize Q ∧ cols.jets.EquationSize Q := by
  intro V₀ T₀ target v ref rank omitEq hR A cols
  have chart : target.chart.EquationSize Q :=
    reservedChart_size L hv graph smooth C w M d R η ι sample.delta sample.delta_zero hs
  have size := ref.equationSize_data target d 0 0 0 0 0 rank omitEq hR chart
  exact ⟨size, FactorialColumns.equationSize_onColumns T₀ M A
    (Function.Embedding.refl _) size hQ⟩

end SectionConjecture.LogBound.TorusSamples
