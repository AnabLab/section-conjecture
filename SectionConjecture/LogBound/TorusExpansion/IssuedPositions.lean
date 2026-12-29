import SectionConjecture.LogBound.TraceCharts.OnTicket
import SectionConjecture.LogBound.TorusExpansion.PairedIndex

/-!
# The tag comparison on the registered H rows

The two rows are the ones at a common position and its image in the arc
order. Only the translations at those two tickets need to agree. The common
lift uses the reference point of the packet even when the permutation of
the success witness comes from a different pairing.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux
open MovingGates MarkedCharts Specialize LocalSplitting
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}

attribute [local instance] PairPatch.ring PairPatch.alg

open TraceCharts LevelTorsors

variable [IsAlgClosed k]
  {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ} {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ Lᵣ}
  {Sd : Type} {Jᵣ Iᵣ Hᵣ : Sd → Type} {D : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ι : Type} {zᵣ : ι → l.T.R}
  {C : (Centre.Paths.jointPaths D).OnCover sᵣ zᵣ σᵣ}
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  (lines : SeedLines C) [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]

variable {B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord} {right : ν.J → B.A}
  {Y : Interpolation A c₀ d} {n : ℕ} {v : l.T.R →ₐ[k] k} {χ : k →+* qbar}
  {ξ : qbar →+* PadicAlgCl p} {h : ℝ}
  {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
  {hE : ∀ x, Q.ground.φ x ∈ E₀} {eJ : J → ℕ+} {eL : L → ℕ+} {t : J} {err : ν.J ↪ J}
  {Δ : ν.J → L} {hd : ∀ i, Δ i ∈ b'.free} {E₁ : IntermediateField ℚ qbar}
  {z' : J → ℂ_[p]} {hdv : IsUnit (v C.P.d)}
local notation "cover" => C.P.Cover Bᵣ.ring
local notation "arcSol" => Sol C.P.zeroPoint cover
local notation "commonSol" => Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover
attribute [local instance] TraceCharts.SpreadSheets.domain JointPlan.Centres.fibreFintype
  JointPlan.Centres.LiftPairing.fibreNonempty

open SpreadSheets JointPlan.Centres OperandLetters

variable {hq dq : ℕ} {Alt : Type} [Fintype Sd] [Fintype Alt]
    (F : ∀ (_ : Request hq dq) (_ : Alt) t, SeedFrames (lines.line t).cage.W)
    (levels : Request hq dq → Alt → Sd → ℕ) (e : Request hq dq → Alt → ℕ+)
    (he : ∀ rq y t, Nat.card (GL (F rq y t).I (ZMod (2 ^ levels rq y t))) ∣ (e rq y).val)
    (five : Request hq dq → Alt → Five)
    (ξc : (C.P.Cover Bᵣ.ring) →+* ℂ) (rq : Request hq dq) (alt : Alt)
    [IsDomain Bᵣ.ring] [Nontrivial (C.P.Cover Bᵣ.ring)]
    [Module.Free (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
    [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
    (Z : LiftPairing (S := Localization.Away C.P.d) (C.P.Cover Bᵣ.ring) k)
    (delay : ℕ → ℕ) {κ : ℝ}
    (hk : 1 < κ) (iz windows : ℕ) (lifts : ℕ+)
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)) (mq : ℕ)
    (baseA : Z.Γ iz ≃ (Sol C.P.zeroPoint (C.P.Cover Bᵣ.ring)))
    (baseB : Z.Γ iz ≃ (Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) (C.P.Cover Bᵣ.ring)))
    {lower : ℕ} (positive : 1 ≤ lower) (hb : ∀ t, lower ≤ levels rq alt t)
    (q₀ : ∀ t, (lines.line t).M.D.R →+* qbar)
    (pair : Sol C.P.zeroPoint (C.P.Cover Bᵣ.ring) ≃
      Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) (C.P.Cover Bᵣ.ring))
    (href : CommonPointsAt B v χ hdv)
    (inputs : SeedInputsAt lines B (F rq alt) (levels rq alt) (e rq alt) (he rq alt)
      (fun _ => lower) (fun _ => positive) hb right Y n v χ ξ h hE eJ eL t err Δ hd E₁ z' hdv pair)
    (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t ^ (eJ t : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t → z' y ^ (eJ y : ℕ) = actual y - trunc y)
    (g : qbar →+* qbar) (φ : k →+* qbar) (hφ : φ = g.comp χ)
    (ω : qbar →+* ℂ_[p]) (hω : place ξ = ω.comp g)
    (het : (MvPolynomial.aeval (R := k) (Sum.elim (B.left ∘ u ∘ ν.index) right)).toRingHom.Etale)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))

local notation "book" => SeedLines.AtOrder.issueFactors lines F levels e he five
local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table
  (SpreadFrames.generic (Family.spread (SeedFactors.family book) ξc)) lifts

local notation "received" => seedReception lines F levels e he five ξc rq alt Z delay hk
  iz windows lifts hlifts mq baseA baseB (fun _ => lower) (fun _ => positive) hb q₀ pair href
  inputs θ actual trunc
  pow_time pow_error g φ hφ ω hω het hopen
open SeedLines.AtOrder

local notation "cnt₁" => sheetCount lines (F rq alt) (levels rq alt) (e rq alt) (he rq alt) windows
local notation "tower₁" => joint lines (F rq alt) (levels rq alt) (e rq alt) (he rq alt)

open SeedEstimates.ArchSlice PriceChange.RoleSlots FullRows
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open OAI.AlgebraicGeometry.ZilberPink Transport
open Seating Arena SeedCompilation Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

attribute [local instance] pairedTicketSky

variable {Tags₀ : Type} [Fintype Tags₀] {atoms : Tags₀ → Type} [∀ i, Finite (atoms i)]
    {height width accuracy : ℝ} (program : Moving atoms height width accuracy)
    (gap : ℝ) (page rep : ℕ) {Ports : Type} [Fintype Ports] [DecidableEq Ports]
    (aa : J ≃ Option Ports) (bb : L ≃ Bool ⊕ Ports)
    (yA : Arc Ports → ℂ_[p]) (yC : Common Ports → ℂ_[p])
    (aRead cRead : HRead program)
    (qa : aRead.moving.Chart (Arc Ports)) (qc : cRead.moving.Chart (Common Ports))
    (tag : Tags₀ × Fin program.N)

local notation "ψa" => Function.Embedding.trans (Equiv.toEmbedding (Equiv.sumCongr aa bb)) arcWire
local notation "ψc" => bb.toEmbedding.trans wire

variable (f₁ : ∀ j, lines.BeltSource (F rq alt) (levels rq alt) lower
    (SeedEstimates.band atoms program.p j))
  (δ : lines.TicketShift (F rq alt) (levels rq alt) (e rq alt) (he rq alt))

local notation "arcOrd" => issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseA
local notation "comOrd" => issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseB
local notation "arcWin" =>
  issueWindows lines F levels e he five ξc rq alt Z delay hk iz windows baseA
local notation "comWin" =>
  issueWindows lines F levels e he five ξc rq alt Z delay hk iz windows baseB

set_option maxHeartbeats 400000 in
/-- Both positions read the issued rows, at their own substitutions. The
change of deck is compared at the raw ordered sheets before any tags are
evaluated. -/
def IssuedPositions
    (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (idx apos : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows)) : Prop :=
  let posA := (arcWin) (finCongr hs apos)
  let posC := (comWin) (finCongr hs idx)
  let x := orderedSheet (D := tower₁) (N := cover) _ φ (arcOrd) posA.1
  let y := orderedSheet (D := tower₁) (N := cover) _ φ (comOrd) posC.1
  let := coverAlgebra B cover right
  let incl := fromCover B.plus.toRingHom cover
  let o := baseB ((comOrd).lift posC.1)
  δ.raw x = δ.raw y ∧
    SeedLines.OnTicket program f₁ δ x positive
      (arcLift (B := B) het φ (baseA ((arcOrd).lift posA.1))) incl
      ((arcInputs Y n h hE eJ eL t err Δ hd).transport g) (ψa) ω yA ⟨aRead, qa⟩ tag page rep ∧
    SeedLines.OnTicket program f₁ δ y positive
      (commonLift (B := B) het (g.comp (href.choose o))) incl
      (Axes.common E₁ eL Δ hd) (ψc) ω yC ⟨cRead, qc⟩ tag page rep

/-- The number of issued positions: the marks of the issued terms at `mq`, `rq` and `alt`,
times the number of windows. An abbreviation, so that the binder types of `MatchedPositions`
and `IssuedAtPairs` stay short: writing the `.olean` scans the type of every public theorem,
projections included, and this count is very large once unfolded. -/
abbrev issuedCount : ℕ := (((issued).terms delay hk).marks mq rq alt : ℕ) * windows

local notation "count₁" =>
  issuedCount lines F levels e he five ξc rq alt delay hk windows lifts mq

set_option maxHeartbeats 400000 in
/-- The proposition of `MatchedPositions.at_pair`: at every paired index, and for every
moving tag, both positions read the issued rows, at the index and at its forward position in
the lists of the reception. It is a definition so that the type of the projection stays short:
writing the `.olean` scans the type of every public theorem, projections included. -/
def IssuedAtPairs
    (hs : (count₁) = (cnt₁))
    (arc common : Fin (count₁) → HRead program)
    (qa : ∀ j, (arc j).moving.Chart (Arc Ports))
    (qc : ∀ j, (common j).moving.Chart (Common Ports)) : Prop :=
  ∀ idx,
    let pos := (received).lists.forward idx
    ∀ tag, IssuedPositions (Y := Y) (n := n) (h := h) (hE := hE) (eJ := eJ) (eL := eL)
      (t := t) (err := err) (Δ := Δ) (hd := hd) (E₁ := E₁)
      lines F levels e he five ξc rq alt Z delay hk iz windows lifts mq
      baseA baseB positive href g φ ω het program page rep aa bb yA yC
      (arc pos) (common idx) (qa pos) (qc idx) tag f₁ δ hs idx pos

set_option maxHeartbeats 400000 in
/-- Producer for the receiver. Specialize the recorded arc and common
orders by `OrderedReading.onTicket` at every paired index, using the
common roots from the reception. The idempotent comparison on the matched
tickets supplies equality of the instructions. The port choices, inputs,
page and representative are fixed across the list and all moving tags. -/
structure MatchedPositions
    (hs : (count₁) = (cnt₁))
    (arc common : Fin (count₁) → HRead program)
    (qa : ∀ j, (arc j).moving.Chart (Arc Ports))
    (qc : ∀ j, (common j).moving.Chart (Common Ports)) : Prop where
  at_pair : IssuedAtPairs lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq
    baseA baseB positive hb q₀ pair href inputs θ actual trunc pow_time pow_error g φ hφ ω hω het
    hopen program page rep aa bb yA yC f₁ δ hs arc common qa qc

set_option linter.unusedVariables false in
set_option maxHeartbeats 400000 in
/-- The statement of `presents_of_positions`: the receiver visits the two gates of the given
tag in the matched positions. It is a definition so that the type of the theorem stays short:
writing the `.olean` scans the type of every public theorem. The hypotheses `hp` and `rows`
are used only by the proof. -/
def PresentsOfPositions : Prop :=
  ∀ (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (idx apos : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows))
    (hp : apos = (received).lists.forward idx)
    (rows : IssuedPositions (Y := Y) (n := n) (h := h) (hE := hE) (eJ := eJ) (eL := eL)
      (t := t) (err := err) (Δ := Δ) (hd := hd) (E₁ := E₁)
      lines F levels e he five ξc rq alt Z delay hk iz windows lifts mq
      baseA baseB positive href g φ ω het program page rep aa bb yA yC aRead cRead qa qc
      tag f₁ δ hs idx apos),
    PresentsTicket program gap page rep (received) aa bb yA yC aRead cRead qa qc tag idx

set_option maxHeartbeats 400000 in
/-- The receiver visits the two gates of the given tag in the matched
positions. Both visits use the very same projected walk and shears. -/
theorem presents_of_positions :
    PresentsOfPositions lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq
      baseA baseB positive hb q₀ pair href inputs θ actual trunc pow_time pow_error g φ hφ ω hω
      het hopen program gap page rep aa bb yA yC aRead cRead qa qc tag f₁ δ := by
  intro hs idx apos hp rows
  have use := paired_ticket_at lines F levels e he five ξc rq alt Z delay hk iz windows
    lifts hlifts mq baseA baseB (fun _ => lower) (fun _ => positive) hb q₀ pair href inputs
    θ actual trunc pow_time pow_error g φ hφ ω hω het hopen
    program gap page rep aa bb yA yC aRead cRead qa qc tag
  unfold PositionPair bottomMap at use
  let := coverAlgebra B cover right
  obtain ⟨same, arc, common⟩ := rows
  let shot := f₁ tag
  let pos := (arcWin) (finCongr hs apos)
  let x := orderedSheet (D := tower₁) (N := cover) _ φ (arcOrd) pos.1
  let da := fun j => shot.g j * δ.raw x shot.i j
  have hA := arc.gate gap (q₀ shot.i) da rfl
  have hC := common.gate gap (q₀ shot.i) da (by
    exact congrArg (fun d : lines.VertexChanges (F rq alt) (levels rq alt) =>
      fun j => shot.g j * d shot.i j) same.symm)
  with_reducible
    exact use hs idx apos hp shot.i (r := shot.l) shot.jets shot.pr da
      (shot.act (TensorBand.span page) rep) (shot.sh (TensorBand.span page) rep) hA hC

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
