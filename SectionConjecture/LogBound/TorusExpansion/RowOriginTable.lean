import SectionConjecture.LogBound.TorusExpansion.RetainedTables
import SectionConjecture.LogBound.TorusSamples.InstalledRowsBridge

/-!
# The retained table at the installed pair

Use the row witness before forgetting either nominated extension. The
comparison at each end then needs only a physical marking, its nearby
point and a depth. Both ends use a single table and the original logs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds MarkedSystems DigitWindows
open PadicSchanuel Encoding EncodingParameters Scales Coding PriceBounds MovingGates.Radial
open OutputJets Components FactorialColumns MarkedWires
open scoped Alphabet

variable {F : Type} [Field F] [NumberField F] {P : Nat.Primes} {θ : F} {R : ℕ}

section Reading

variable {V T W : FI} {h d m a n k N : ℕ} {B : Band} {hR : 1 < R}
    {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} {A : HodgeData S J}
    {ι : A.jets.equationGenerators.α ↪ T.α} {α : F →+* A.jets.field}
    {anchor : Fin h} {f : A.jets.pointVariables.α → PowerSeries F}
    {c T₀ s ε C K : ℝ} {side : Bool} {u t value : ℂˣ}

/-- The incoming extension is the ideal one in the comparison, with its
given logarithm. The physical approximation is supplied afterwards. -/
def HeldReading {q : Coding.OutputJets.Pair A.jets.pointVariables P θ R}
    {b : Polynomials A.jets.pointVariables q.β R}
    (U : SmallColumns.Table α q b T W d hR (fun i => A.jets.torusAndLie (.inl i))
      (fun i => A.jets.torusAndLie (.inr i)) anchor a B m c k
      (onColumns T W A ι).jets.ordinaryEquationColumn f)
    (p : Location (onColumns T W A ι) side) (E : Extension p) {clock : ℂ}
    (loc : PaidLocationBounds p B k s T₀ clock a N u t) (value : ℂˣ)
    (logs : Fin h → ℂ) (n : ℕ) (ε C K : ℝ) : Prop :=
  let z := terminalValues (V := A.jets.pointVariables) side
    (sampledValues (A := onColumns T W A ι) B P m k p loc.units value (u ^ N))
  let Z := (onColumns T W A ι).chosenOutputLog z logs
  E = torusAt (A := onColumns T W A ι) p tatePeriodUnit z Z (.inr 2) (.inr 5) ∧
    ∀ {L : Type} [Field L] [CharZero L] [NeZero N] {β θ' : L}
      (M : ShutterRoots.Marking N (multiplier P ⌊ramp B k⌋₊ ^ m) (code B true R R k) β θ')
      (hb : β ≠ 0) (σ : L →+* completedAt none), σ β = value.val →
    ∀ {I : Type} [Fintype I] {w : I → completedAt none} {l : I → ℕ+} {g : I → ℝ}
      (X : PointRoots.Sample A.jets.pointVariables.α N σ w l g) {D : ℝ},
      1 ≤ D → D ≤ (k : ℝ) ^ ε →
      let x := D * k
      (∀ i, ‖X.value i - p.point i‖ ≤ Real.exp (-(x + k))) →
      let y := terminalValues (V := A.jets.pointVariables) side
        (M.values (V := A.jets.pointVariables) hb σ (X.roots (RingHom.id ℂ)) u t)
      let Y := nearbyOutputLog z y Z
      ∀ j : Fin R, j.val + 1 = R →
        (∀ i, ‖Y i - Z i‖ ≤ Real.exp (-x)) ∧
        PaidTablePair (A := A) (ι := ι) U p j y Y n x ∧
        SampledDisplayAt (A := onColumns T W A ι) p j y z Y Z (.inr 2) (.inr 5) hR anchor
          (playbackScale R (q.a * b.a)) k x C K

set_option maxHeartbeats 400000 in
/-- Discharge the geometric and logarithmic hypotheses at the installed
point before choosing a physical point or a moving display. -/
theorem JointSampledAt.hold {q : Coding.OutputJets.Pair V P θ R}
    {b : Polynomials V q.β R} {G H : Hall} {r : Pass G H} {logs : Fin h → C(H.Mark, ℂ)}
    {window : Set G.Mark} {v : G.Mark} {e : ℝ}
    (joint : JointSampledAt B V T W h d m a q b hR c T₀ ε C K r logs window n k)
    (adm : B.admits e s) (hv : v ∈ window) (fixed : A.jets.pointVariables = V)
    (U : SmallColumns.Table α (tableCodingAt fixed q b).1 (tableCodingAt fixed q b).2
      T W d hR (fun i => A.jets.torusAndLie (.inl i)) (fun i => A.jets.torusAndLie (.inr i))
      anchor a B m c k (onColumns T W A ι).jets.ordinaryEquationColumn f)
    (p : Location (onColumns T W A ι) side) (E : Extension p) (τ : F →ₐ[ℚ] ℂ)
    (agree : τ.toRingHom = A.jets.embedding.comp α) (basis : value.val = τ q.β)
    (loc : PaidLocationBounds p B k s T₀ (τ θ) a N u t)
    (size : A.jets.EquationSize ((k : ℝ) ^ (B.τ₁ / 2))) {radius : ℝ}
    (germ : U.Germs τ side p.theta p.point A.jets.displacement radius) :
    let z := terminalValues (V := A.jets.pointVariables) side
      (sampledValues (A := onColumns T W A ι) B P m k p loc.units value (u ^ N))
    let Z := (onColumns T W A ι).chosenOutputLog z (fun j => logs j (r.lift v))
    E = torusAt (A := onColumns T W A ι) p tatePeriodUnit z Z (.inr 2) (.inr 5) →
    (∀ i, Complex.exp (logs i (r.lift v)) = (z ((onColumns T W A ι).endpointSlot i)).val) →
    HeldReading (A := A) (ι := ι) U p E loc value (fun j => logs j (r.lift v)) n ε C K := by
  intro z Z installed exp
  refine ⟨installed, ?_⟩
  intro L _ _ _ β θ' M hb σ hs I _ w l g X D hlo hhi x near y Y j last
  have compare := joint e s adm v hv A fixed ι U p M hb σ τ (hs.trans basis) agree
    X u t loc size hlo hhi near
  have eq : Units.mk0 (σ β) ((map_ne_zero σ).mpr hb) = value := Units.ext hs
  rw [eq] at compare
  exact compare exp j last germ

end Reading

/-- A single unpadded datum, column map and table witness the two
readings. The indices keep both extensions of the installed test. -/
inductive HeldTable (B : Band) (V T W : FI) (h d m a n k N : ℕ) (anchor : Fin h)
    (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R)
    (c T₀ s ε C K : ℝ) (clock : ℂ) (value u tb ta : ℂˣ) (zb za : Fin h → ℂ) :
    ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A : HodgeData S J)
      (main : Location A false) (arc : Location A true),
      Extension main → Extension arc → Prop where
  | pair {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A : HodgeData S J)
      (fixed : A.jets.pointVariables = V) (ι : A.jets.equationGenerators.α ↪ T.α)
      {α : F →+* A.jets.field} {f : A.jets.pointVariables.α → PowerSeries F}
      (U : SmallColumns.Table α (tableCodingAt fixed q b).1 (tableCodingAt fixed q b).2
        T W d hR (fun i => A.jets.torusAndLie (.inl i)) (fun i => A.jets.torusAndLie (.inr i))
        anchor a B m c k (onColumns T W A ι).jets.ordinaryEquationColumn f)
      (main : Location (onColumns T W A ι) false) (arc : Location (onColumns T W A ι) true)
      (X : Extension main) (Y : Extension arc)
      (hl : PaidLocationBounds main B k s T₀ clock a N u tb)
      (hr : PaidLocationBounds arc B k s T₀ clock a N u ta)
      (left : HeldReading (A := A) (ι := ι) U main X hl value zb n ε C K)
      (right : HeldReading (A := A) (ι := ι) U arc Y hr value za n ε C K) :
      HeldTable B V T W h d m a n k N anchor q b hR c T₀ s ε C K clock value u tb ta zb za
        (onColumns T W A ι) main arc X Y

section InstalledPair

variable {V T W : FI} {h d m a n k N : ℕ} {B : Band} {hR : 1 < R}
    {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} {A : HodgeData S J}
    {ι : A.jets.equationGenerators.α ↪ T.α} {α : F →+* A.jets.field}
    {anchor : Fin h} {f : A.jets.pointVariables.α → PowerSeries F}
    {c T₀ s ε C K : ℝ} {u tb ta value : ℂˣ}

set_option maxHeartbeats 400000 in
/-- Install both extensions while the Hodge datum and equation columns
are abstract. Only the common side removes the terminal operation. -/
private theorem JointSampledAt.hold_installed_pair {q : Coding.OutputJets.Pair V P θ R}
    {b : Polynomials V q.β R} {G H : Hall} {r : Pass G H} {logs : Fin h → C(H.Mark, ℂ)}
    {window : Set G.Mark} {vb va : G.Mark} {e : ℝ}
    (joint : JointSampledAt B V T W h d m a q b hR c T₀ ε C K r logs window n k)
    (adm : B.admits e s) (mb : vb ∈ window) (ma : va ∈ window) (fixed : A.jets.pointVariables = V)
    (U : SmallColumns.Table α (tableCodingAt fixed q b).1 (tableCodingAt fixed q b).2
      T W d hR (fun i => A.jets.torusAndLie (.inl i)) (fun i => A.jets.torusAndLie (.inr i))
      anchor a B m c k (onColumns T W A ι).jets.ordinaryEquationColumn f)
    (left : Location (onColumns T W A ι) false) (right : Location (onColumns T W A ι) true)
    (τ : F →ₐ[ℚ] ℂ) (agree : τ.toRingHom = A.jets.embedding.comp α) (basis : value.val = τ q.β)
    (lb : PaidLocationBounds left B k s T₀ (τ θ) a N u tb)
    (la : PaidLocationBounds right B k s T₀ (τ θ) a N u ta)
    (size : A.jets.EquationSize ((k : ℝ) ^ (B.τ₁ / 2))) {radius : ℝ}
    (gb : U.Germs τ false left.theta left.point A.jets.displacement radius)
    (ga : U.Germs τ true right.theta right.point A.jets.displacement radius) :
    let D := onColumns T W A ι
    let zb := fun j => logs j (r.lift vb)
    let za := fun j => logs j (r.lift va)
    let yb := chosenValues (A := D) B P m k left lb.units value (u ^ N)
    let ya := terminalValues true (sampledValues (A := D) B P m k right la.units value (u ^ N))
    (∀ j, Complex.exp (zb j) = (yb (D.endpointSlot j)).val) →
    (∀ j, Complex.exp (za j) = (ya (D.endpointSlot j)).val) →
    HeldTable B V T W h d m a n k N anchor q b hR c T₀ s ε C K (τ θ) value u tb ta zb za
      D left right
      (torusAt (A := D) left tatePeriodUnit yb (D.chosenOutputLog yb zb) (.inr 2) (.inr 5))
      (torusAt (A := D) right tatePeriodUnit ya (D.chosenOutputLog ya za) (.inr 2) (.inr 5)) := by
  intro D zb za yb ya eb ea
  have base : yb = terminalValues (V := A.jets.pointVariables) false
      (sampledValues (A := D) B P m k left lb.units value (u ^ N)) :=
    (terminalValues_false (V := A.jets.pointVariables)
      (sampledValues (A := D) B P m k left lb.units value (u ^ N))).symm
  refine HeldTable.pair A fixed ι U left right _ _ lb la ?_ ?_
  · refine joint.hold (A := A) (ι := ι) (value := value) adm mb fixed U left _
      τ agree basis lb size (radius := radius) gb ?_ ?_
    · exact congrArg (fun y : D.outputVariables.α → ℂˣ =>
        torusAt (A := D) left tatePeriodUnit y (D.chosenOutputLog y zb) (.inr 2) (.inr 5)) base
    · exact fun i => (eb i).trans (congrArg
        (fun y : D.outputVariables.α → ℂˣ => (y (D.endpointSlot i)).val) base)
  · exact joint.hold (A := A) (ι := ι) (value := value) adm ma fixed U right _
      τ agree basis la size (radius := radius) ga rfl ea

end InstalledPair

end SectionConjecture.LogBound.JointPlan.Centres.WireSide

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
    (sample : Reserved.Sample (Reserved.select axis vertical))

/-- This is the chart of the retained row when selection is made with
the enlarged clearing denominator. The table itself is priced using L. -/
def tableRow (A : OnTower Q.ground hv hw z ν m₀) :
    Reserved.Row (FactorialColumns.systems (Reserved.points (Slots σ ρ f.π.a) τ)
      (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count) W (2 * f.π.a) d R).shape
      (2 * f.π.a) R (Place.ofEmbedding (w.comp centre.ext.toQ)) :=
  let J := reservedChart (L.scaled A.pos) hv graph smooth centre w W d R axis vertical
    sample.delta sample.delta_zero
  { chart := J.withOutput _
    outputVariables := FactorialColumns.outputSpace (Reserved.points (Slots σ ρ f.π.a) τ)
    outputCoordinates := FactorialColumns.coordinates (Reserved.points (Slots σ ρ f.π.a) τ)
    outputColumns := Equiv.refl _ }

set_option maxHeartbeats 400000 in
/-- Apply the table at the same packet, stage and belt that issued the
sample. No independent choice of a location, reference or table is made. -/
theorem Interpolation.TableAt.hold_row {hR : 1 < R} {anchor : Fin (2 * f.π.a)}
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
    let row := tableRow L graph smooth centre w W d axis vertical sample A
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
    row.chart.ReadOrdinary B κ →
    (tb ^ N).val = τ₁ Q.rule.t →
    sample.Clocked κ s₁ (rampRoot ^ N) (ta ^ N).val →
    ‖sample.time‖ < T₀ →
    (∀ j, ‖sample.point j‖ ≤ Real.exp (κ ^ (B.α + 10 * B.upper)) ∧
      ‖(sample.point j)⁻¹‖ ≤ Real.exp κ) →
    sample.time = τ₀ () →
    (∀ j, sample.point j = w∞.sum (PowerSeries.map β (Y.arc (r.level i) j)) τ₀) →
    sample.delta = shift (displacement β (Y.arc (r.level i))) τ₀ →
    ∀ {cb ca : Fin (2 * f.π.a) → ℂ}
      {S : MarkedWires.Shape} {J : Ranks.Hodge (2 * f.π.a) d R} {data : HodgeData S J}
      {main : Location data false} {arc : Location data true}
      {X : Extension main} {Z : Extension arc},
    RowOutputs V₁ T₁ W (2 * f.π.a) d R
      (fun a ι => Reserved.RowOrigin row (T := T₁) (Function.Embedding.refl _) d a ι)
      B ⟨p, Fact.out⟩ (R + L.size) scale s₁ value (rampRoot ^ N) A.den
      (τ₁ Q.rule.t) (ta ^ N).val sample.point cb ca zb za data main arc X Z →
    (∀ j, Complex.exp (zb j) = cb j) → (∀ j, Complex.exp (za j) = ca j) →
    HeldTable B V₁ T₁ W (2 * f.π.a) d (R + L.size) A.den n scale N anchor Q.pair Q.polys
      hR bound T₀ s₁ η cost moving (τ₁ Q.rule.t) value rampRoot tb ta zb za
      data main arc X Z := by
  intro B κ V₁ T₁ row ψ β τ₁ value ord depth ξ τ₀ zb za
    ordinary root clocked small sharp timeEq pointEq deltaEq cb ca S J data main arc X Z
    installed expb expa
  obtain ⟨joint, coeff, _, table, germs⟩ := tables
  have chartSize : row.chart.EquationSize (κ ^ (B.τ₁ / 2)) :=
    reservedChart_size (L.scaled A.pos) hv graph smooth centre w W d R axis vertical
      sample.delta sample.delta_zero coeff
  have atSample := germs adm belt ω ψ sample timeEq pointEq deltaEq
  cases installed with
  | pair original ι fixed kept left right hl _ scales scaleEq tl tr _ point _ eb ea _ _ =>
    obtain ⟨size, read, locb, loca⟩ :=
      Reserved.RowOrigin.paid_locations (row := row) (T := T₁) (W := W) rfl kept
        sample left right hk adm ordinary chartSize hl scales scaleEq tl tr point
        root clocked small sharp
    cases kept with
    | @sampled _ _ source path marking ranks omitted pos =>
      let original := source.data (row.sampled path marking) d 0 0 0 0 0 ranks omitted pos
      let emb : original.jets.equationGenerators.α ↪ T₁.α := Function.Embedding.refl _
      have cols := row.sampled_columns path marking source d W ranks omitted pos
      have eq := cols.1.trans (equations_reservedGenerators (L.scaled A.pos) (r.level i) R)
      let U := table.onRows eq
      have mainGerm := atSample false left.theta left.point sample.delta
        (by simp) (by simp) (by simp)
      have arcGerm := atSample true right.theta right.point sample.delta
        (fun _ => read) (fun _ => eq_of_heq point) (fun _ => rfl)
      exact joint.hold_installed_pair (A := original) (ι := emb) (value := value)
        adm mb ma fixed U left right τ₁ rfl rfl locb loca size (radius := radius)
        mainGerm arcGerm (fun j => (expb j).trans (eb j)) (fun j => (expa j).trans (ea j))

end SectionConjecture.LogBound.TorusExpansion
