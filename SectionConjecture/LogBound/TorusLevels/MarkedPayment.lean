import SectionConjecture.LogBound.TorusLevels.MarkedArc
import SectionConjecture.LogBound.SeedEstimates.PreparedIssue

/-!
# The paired measurement at the original mark of an issued H arc

Trchoice 348–425 and 371–425, trmark 189–220 and 298–332, trcal 114–189. The payment
`MarkedArcPayment` at the original seat of a registered arc ticket follows from the issues
of the H occurrences of the issued order, exactly as the ordinary paid charts follow from
the issues of the ordinary occurrences (`SeedEstimates.M5.PreparedIssue.pair`). The pair
and its two programs are fixed by the issue before any chart change. The chart change of
the marking is an automorphism of the marked columns, so the band map of the issue is the
chart of the marking followed by a unique chart change.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels
noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
attribute [local instance] ordinaryDayLaws

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] ordinaryDayDigit
attribute [local instance] ordinaryDayArena

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PriceSequence
variable {ha : r.Affine} {z₀ : Regime}

  {U₁ : Type} [CommRing U₁] [IsDomain U₁] {mult : ℕ+}
  {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}
  {V₀ : IntermediateField ℚ qbar} [FiniteDimensional ℚ V₀]
  (design₀ : GateSequence.CommonDesign r E B t d Y H w z₀ U₁ mult Δ r₀ charge V₀)
  (origin : design₀.Origins)
  (φ₀ : design₀.direct.framed.issue.PhysicalMatching L hv place pair he)

open SeedEstimates.ArchSlice
open scoped Classical
open JointPlan.Centres Groups MarkedWires MeasuredFlags ProbeProducts
open OAI.NumberTheory.Transcendence PeriodBounds NominatedFrames Restriction
attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second
local notation "seq₀" => design₀.direct.framed.issue
set_option quotPrecheck false in
local notation "prices₀" => (seq₀).priced L hv place pair he ((seq₀).toMatching φ₀)
set_option quotPrecheck false in
local notation "tables₀" => (seq₀).registers φ₀

local notation "RQ" => Request (2 * f.π.a) d

variable (q : Selected (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)).data) {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)).modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {systems : MarkedWires.Systems} {width δ Bc : ℝ} {R₀ t₀ : ℕ}
  {slope : ℕ → ℝ} {fr : JointPlan.Frame systems.shape (2 * f.π.a) d}
  {D₀ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ slope t₀}

variable (book : ∀ i, (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)).Receipt q u₀ i (M i))
  (α σ : ℕ → ℚ) (mode : ℕ → ℕ)
  (refineAtIndex : ∀ i, Request (2 * f.π.a) d → Fin (design₀.lists (u₀.depth (i + 2))).plan.extra)
  {Z : Type}

local notation "keys" => termsAt (prices₀) (tables₀) q u₀ M book
open scoped Classical

variable (raw : Tags (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)) (design₀.direct.framed.issue.registers φ₀)
    q u₀ M book Z)

open HodgeBounds HodgeBounds.DiagramBounds
open OAI.AlgebraicGeometry.ZilberPink
open Grid ValuedLattice DigitWindows
open scoped Grid Alphabet

attribute [local instance] daySlotInterpolation
attribute [local instance] daySlotRecentering
attribute [local instance] Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L ready a₁ s₁)
  {D₁ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ (fun i => (v.σ i : ℝ)) t₀}
  {A₁ : Z → Type} [∀ j, Fintype (A₁ j)] {ι : ∀ j, A₁ j → Type} [∀ j b, Finite (ι j b)]
  {J H₁ : ℝ} {η : ℕ → ℝ} {size : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  {entry : ∀ i ν (j : Test), fr.Γ i → Fin (n i ν (decide (j = .H))) → Z}

local notation "address" => slot (prices₀) (tables₀) q u₀ M book v.α v.σ mode refineAtIndex fr.Γ
local notation "acc" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count (2 * f.π.a) d)

variable {vT : SeedEstimates.TourFormats} {sF : SeedEstimates.ScalarFormats}
  {bd : Scales.Band} {L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  {Rv : vT.Reservation (2 * f.π.a) d bd hδ hB L₀}
  (pB : SeedEstimates.TourFormats.ScalarBills Rv sF)

local notation "Day" => IssuedDay (prices₀) (tables₀) q u₀ M y book mode refineAtIndex raw v
  (n := n)
  (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) (pB := pB)


set_option quotPrecheck false in
local notation "base₀" i:max => (retained u₀ i).basePoint (thin u₀ i) (result u₀ i)
set_option quotPrecheck false in
local notation "original" i:max => design₀.common (u₀.depth (i + 2))
  (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
  (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres

set_option quotPrecheck false in
local notation "k₀" i:max => ((((Register.schedule u₀ r.round).scale i) ^ 2 : ℕ) : ℝ)
open PreparedPlan.DirectCommon

set_option quotPrecheck false in
local notation "alt₀" i:max => (design₀.lists (u₀.depth (i + 2))).plan.Active
set_option quotPrecheck false in
local notation "seat₀" i:max =>
  Seat systems (fr.arc.band ((Register.schedule u₀ r.round).scale i)) (2 * f.π.a) d

/-- **The phases of a reading, carried to an equal occurrence.** In the premise of
`MarkedArcPayment`, once that definition is unfolded, the number field of the format and the
finiteness of the columns are auxiliary proofs of the definition. So `nf` and `sm` are
variables in `h`, and `h` meets that premise exactly as it is written there. The conclusion
has the form that `ReadAt`, `PreparedIssue.exists_read` and
`OccurrenceTicket.original_programs` use. The seven equations hold by `rfl` where this is
applied: they compare the formats, occurrences, branches and readings themselves, and never
the wire of a chart applied to its arguments, a comparison that takes minutes here. -/
private theorem phases_cast {F F' : OccurrenceFormat} {k k' J' ε ε' : ℝ} {nf : NumberField F.L}
    {x : @ResetEntry k J' ε F.η F.n F.M F.day F.m F.m' F.R F.r F.Y F.L F.fin F.field nf}
    {sm : ∀ z, Finite (x.data.ι z)} {x' : F'.Entry k' J' ε'}
    {ℓ ℓ' : HodgeBounds.FourierGates.PrescribedBranch ℂ} {S : F.Y → ℝ} {S' : F'.Y → ℝ}
    {ρ₀ : @ReadAt F k J' ε x ℓ S} {ρ' : ReadAt x' ℓ' S'}
    (h : ∀ (j) (z : (@Moving.r x.data.B x.data.fin x.data.ι sm k J' ε x.data.moving j).A),
      ρ₀.phase j z = ρ₀.ψ (@Moving.Chart.wire x.data.B x.data.fin x.data.ι sm k J' ε
        x.data.moving F.Y x.chart j z))
    (hF : F = F' := by rfl) (hk : k = k' := by rfl) (hε : ε = ε' := by rfl)
    (hx : HEq x x' := by exact HEq.rfl) (hℓ : ℓ = ℓ' := by rfl)
    (hS : HEq S S' := by exact HEq.rfl) (hρ : HEq ρ₀ ρ' := by exact HEq.rfl) :
    ∀ j z, ρ'.phase j z = ρ'.ψ (x'.chart.wire j z) := by
  subst hF hk hε hℓ
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hS
  obtain rfl := eq_of_heq hρ
  exact h

namespace Admissible

variable (radius : ℕ) (left right : ∀ i, fr.Γ i → LongBlocks systems)
  (chosen : ∀ i, DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF i)

local notation "ValidDay" => Admissible design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v (ι := ι) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
  (η := η) (pB := pB) radius left right D₁

open DigitWindows ActiveRegister

local notation "tol₀" => PassiveWindows.allowance (δ / 100) Bc
set_option quotPrecheck false in
local notation "steps" => (systems.shape.format width).levels r.window.lambda₀
local notation "slope₀" => (fun j => (v.σ j : ℝ))
set_option quotPrecheck false in
local notation "rounded" => (Register.retained u₀ r.round).k
local notation "sched" => Register.schedule u₀ r.round
local notation "input₀" => ThermalSamples.input u₀ y.V y.free


set_option quotPrecheck false in
/- The moving band register of the arc family at a slot. -/
local notation "bandA" i:max => (ProbeProducts.bandWireAt (sch := sched) fr.arc steps
  systems.moving i).X
set_option quotPrecheck false in
/- The scalar band register of the arc family at a slot. -/
local notation "scalarA" i:max => (ProbeProducts.bandWireAt (sch := sched) fr.arc steps
  (ActiveRegister.scalar systems) i).X
set_option quotPrecheck false in
/- The nominated moving point of the arc band of a slot, before the chart change
(`movingTarget`). -/
local notation "nominated" i:max B₀:max =>
  ((input₀).engine i).arena.shift
    (LongBlocks.movingPoint B₀ (y.g.sheet i) radius (rounded i) (v.σ i : ℝ)
      ((fr.arc.labels steps (sched).scale).region i)) (-ScaleCap.l)
set_option quotPrecheck false in
/- The constants of the pair at a mark of tag `tag`. -/
local notation "fixed" K:max i:max tag:max =>
  SeedEstimates.M5.PairConstants.fix K (v.σ i : ℝ) (η i) H₁ (size tag) tol₀

attribute [local instance] OAI.AlgebraicGeometry.ZilberPink.Tangent.Edge.current

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
/-- At a valid day, the entry at an arc block of an original H seat is the raw tag of
the ordinal of that seat. -/
private theorem entry_eq_raw {i : ℕ} (dd : Day i) (hvd : ValidDay (chosen i) dd) (νd : RQ)
    (xd : fr.Γ i) (bq : Fin (n i νd true)) :
    entry i νd .H xd bq =
      raw i νd (dd.alt νd) .H ((address dd.layout.choose νd .H 0).symm (xd, bq)) := by
  have e₀ := (hvd.seats.2 νd .H ((address dd.layout.choose νd .H 0).symm (xd, bq))).1
  have hz : address dd.layout.choose νd .H 0 ((address dd.layout.choose νd .H 0).symm
      (xd, bq)) = (xd, bq) := Equiv.apply_symm_apply _ _
  rw [hz] at e₀
  exact e₀

/-! The result below is a `def` rather than a `theorem`, as in `TorusSelection/PlanArrows.lean`:
writing the `.olean` scans the type of every public theorem, and on this statement the scan
did not end within ten minutes; definitions are not scanned. -/

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
/-- **The marked payment from the issues of the H occurrences** (trchoice 348–425 and
371–425, trmark 189–220 and 298–332, trcal 114–189). For every H row `j` of the issued
order `orders i ν alt`, assume its issue `issue` (prepared page, ticket table, chart and
both band maps of the arc family), constants `consts`, issue-time bounds `adm` and sample
estimates `smp` at the grid `grid` (stated for every tag equal to the raw tag of the
row), and, at the original seat of every admissible day, the measured inputs `meas` of each
reading of that row at the nominated point of the arc blocks `right i x`. Then
`MarkedArcPayment` holds. The chart change of the payment is the band map of the issue
preceded by the inverse chart change of the marking. -/
def markedArcPayment_of_issues
    {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
    {levels : ∀ i, RQ → (alt₀ i) → Sd → ℕ}
    (orders : ∀ i ν y, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν y) (k₀ i) J acc ((original i).table.marks 0 ν y) (seat₀ i))
    (hday : ∀ i, Day i → Prop)
    (issue : ∀ i ν alt (j : Fin ((original i).table.marks 0 ν alt)),
      SeedEstimates.M5.PreparedIssue ((orders i ν alt (base₀ i).2.1).issued.2.1 j)
        (bandA i) (scalarA i))
    (consts : ∀ i (ν : RQ) alt, Fin ((original i).table.marks 0 ν alt) →
      SeedEstimates.M5.PairConstants)
    (grid : ∀ i, letI := (y.V i).c.fuel.regular
      letI := (y.V i).laws
      OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.GridW
        (SeedEstimates.retained (y.V i)) GridInputs.cap)
    (adm : ∀ᶠ i in y.L.toFilter, ∀ ν alt (j : Fin ((original i).table.marks 0 ν alt))
      (l₁ : Fin ((keys i).marks 0 ν alt)) tag, j.val = l₁.val → tag = raw i ν alt .H l₁ →
      SeedEstimates.M5.PairAdmission (issue i ν alt j) z₀ (fixed (consts i ν alt j) i tag))
    (smp : ∀ᶠ i in y.L.toFilter, letI := (y.V i).c.fuel.regular
      letI := (y.V i).laws
      ∀ ν alt (j : Fin ((original i).table.marks 0 ν alt))
        (l₁ : Fin ((keys i).marks 0 ν alt)) tag, j.val = l₁.val → tag = raw i ν alt .H l₁ →
        SeedEstimates.M5.PairSample (issue i ν alt j) (y.V i) (grid i)
          (fixed (consts i ν alt j) i tag))
    (meas : ∀ᶠ i in y.L.toFilter, ∀ (s : Day i), ValidDay (chosen i) s → hday i s →
      seedDomain (u := u₀) (z := z₀) i → ∀ (ν : RQ) (x : fr.Γ i) (b : Fin (n i ν true)),
        letI := (y.V i).c.fuel.regular
        letI := (y.V i).laws
        let l := (address s.layout.choose ν .H 0).symm (x, b)
        let a := orders i ν (s.alt ν) (base₀ i).2.1
        let τ := (base₀ i).2.2.1
        let ℓ := issuedBranch τ (s.orders ν .H) s.depths (k₀ i) (v.σ i)
        ∀ j : Fin ((original i).table.marks 0 ν (s.alt ν)), j.val = l.val →
          let m := a.seat j
          (chosen i).arc ν .H x b = m →
          FullLift.Original y.g fr.arc steps radius rounded slope₀ i (fr.arcFlags i x)
            (right i x) m.marking m.ω
            (fr.splitArc y.g radius rounded slope₀ width r.window.lambda₀ right i x) →
          ∀ ρ : ReadAt (a.issued.2.1 j) ℓ a.issued.2.2.S, HEq ρ (s.read ν .H l) →
            (∀ t z, ρ.phase t z = ρ.ψ ((a.issued.2.1 j).chart.wire t z)) →
            ∀ rd : (issue i ν (s.alt ν) j).Read ℓ τ a.issued.2.2.S,
              rd.ψ = ρ.ψ → HEq rd.W ρ.W → HEq rd.phase ρ.phase →
              Nonempty (SeedEstimates.M5.PairMeasured (issue i ν (s.alt ν) j)
                (y.V i) (y.V i).c.fuel.ink (grid i)
                (fixed (consts i ν (s.alt ν) j) i (entry i ν .H x b)) rd
                (nominated i (right i x)))) :
    MarkedArcPayment design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v
      (pB := pB) (D₁ := D₁) (ι := ι) (entry := entry) (H₁ := H₁) (η := η) (size := size)
      radius left right chosen orders hday := by
  refine (adm.and (smp.and meas)).mono fun i h => ?_
  -- The day is introduced with its type in `meas`, not with the one in the unfolded payment,
  -- so that the terms written below are those of `meas`.
  refine fun (s : Day i) valid hs dom ν x b => ?_
  refine fun j hj hseat horig hB hι ρ hρ phases _ => ?_
  have hent : entry i ν .H x b =
      raw i ν (s.alt ν) .H ((address s.layout.choose ν .H 0).symm (x, b)) :=
    entry_eq_raw (A₁ := A₁) (ι := ι) (dd := s) (hvd := valid) (νd := ν) (xd := x) (bq := b) ..
  have adm' := h.1 ν (s.alt ν) j _ _ hj hent
  have smp' := h.2.1 ν (s.alt ν) j _ _ hj hent
  refine ((issue i ν (s.alt ν) j).exists_read ρ (phases_cast phases) (base₀ i).2.2.1).elim
    fun rd hrd => ?_
  refine (h.2.2 s valid hs dom ν x b j hj hseat horig ρ hρ (phases_cast phases) rd hrd.1
    hrd.2.1 hrd.2.2.1).elim fun mm => ?_
  let regular := (y.V i).c.fuel.regular
  let laws := (y.V i).laws
  refine (SeedEstimates.M5.PreparedIssue.pair adm' smp' mm
      ((issue i ν (s.alt ν) j).blocks_eq.symm.trans hB)
      ((issue i ν (s.alt ν) j).columns_heq.symm.trans hι)).elim fun p hp => ?_
  refine hp.2.elim fun eM₀ hM => hM.elim fun eA₀ hA => ?_
  have progs := ((orders i ν (s.alt ν) (base₀ i).2.1).belt.ticket j).original_programs ρ
    (base₀ i).2.2.1 ((orders i ν (s.alt ν) (base₀ i).2.1).belt.fixed j) (phases_cast phases)
  refine ⟨p, hp.1.trans (hrd.2.2.2.symm.trans progs.symm),
    (((orders i ν (s.alt ν) (base₀ i).2.1).seat j).marking.moving
      ((orders i ν (s.alt ν) (base₀ i).2.1).seat j).ω).symm.trans eM₀,
    (((orders i ν (s.alt ν) (base₀ i).2.1).seat j).marking.scalarChange
      ((orders i ν (s.alt ν) (base₀ i).2.1).seat j).ω).symm.trans eA₀,
    hA.2.2.1, hA.2.2.2.1, ?_⟩
  intro e
  have he : e.1 = eM₀ :=
    AddEquiv.ext fun z => congrArg eM₀
      ((((orders i ν (s.alt ν) (base₀ i).2.1).seat j).marking.moving
        ((orders i ν (s.alt ν) (base₀ i).2.1).seat j).ω).symm_apply_apply z)
  exact (congrArg (fun f => dist (p.y 0)
    (Schanuel.Circuit.run (AddEquiv.toEquiv f) (nominated i (right i x)))) he).le.trans
      hA.2.2.2.2

end Admissible
end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
