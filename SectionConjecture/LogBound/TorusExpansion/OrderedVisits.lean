import SectionConjecture.LogBound.TorusExpansion.TicketRows

/-!
# Tags from the selected pair of ordered sheets

Trmark 397–425. The tests below are on the original seed charts and
ordered tickets. The two substitutions in the success witness are recovered
from them. Translations need agree only at the selected positions.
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
    (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t) (hb : ∀ t, b₀ t ≤ levels rq alt t)
    (q₀ : ∀ t, (lines.line t).M.D.R →+* qbar)
    (pair : (Sol C.P.zeroPoint (C.P.Cover Bᵣ.ring)) ≃ (Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) (C.P.Cover Bᵣ.ring)))
    (href : CommonPointsAt B v χ hdv)
    (inputs : SeedInputsAt lines B (F rq alt) (levels rq alt) (e rq alt) (he rq alt)
      b₀ h₀ hb right Y n v χ ξ h hE eJ eL t err Δ hd E₁ z' hdv pair)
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
  iz windows lifts hlifts mq baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc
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

local instance directTicketSky : InterpolationSystem := recovery.sky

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
local notation "ga" => Moving.chartTags (HRead.moving aRead) gap (Moving.Chart.wire qa) page rep tag
local notation "gc" => Moving.chartTags (HRead.moving cRead) gap (Moving.Chart.wire qc) page rep tag
local notation "D₁" => TensorBand.tone height gap page rep
local notation "Labels₁" => TensorBand.area (SeedEstimates.band atoms program.p tag) (TensorBand.span page) rep

section
variable {n₁ : ℕ} (wit : SuccessWitness p n₁)
    (ax₁ : wit.R.A ≃ Option Ports) (bx₁ : wit.R.B ≃ Bool ⊕ Ports)

set_option maxHeartbeats 400000 in
/-- Gate on the arc walk at a single position, before applying the permutation. -/
def ArcVisit (idx : Fin n₁) (sd : wit.Λ) {r : ℕ} (jets : ℕ)
    (pr : ∀ o, Fin (r + 1) → (wit.level o sd).V)
    (d : ∀ o, (wit.level o sd).V → (wit.level o sd).M.G)
    (act : ∀ o, (wit.level o sd).M.G → Equiv.Perm (Labels₁))
    (sh : Fin (r + 1) → Equiv.Perm (Labels₁)) : Prop :=
      let u := (wit.ob idx).1
      let o := wit.pair u.1
      let w := wit.level o sd
      GateAt w.M (act o) D₁ (jets * D₁) sh
        ((Equiv.sumCongr ax₁ bx₁).toEmbedding.trans arcWire)
        wit.R.σ yA w.s (w.arcWalk (pr o) (d o) (u.2 sd)) (ga)

set_option maxHeartbeats 400000 in
/-- Gate on the common walk at a single position, before applying the permutation. -/
def CommonVisit (idx : Fin n₁) (sd : wit.Λ) {r : ℕ} (jets : ℕ)
    (pr : ∀ o, Fin (r + 1) → (wit.level o sd).V)
    (d : ∀ o, (wit.level o sd).V → (wit.level o sd).M.G)
    (act : ∀ o, (wit.level o sd).M.G → Equiv.Perm (Labels₁))
    (sh : Fin (r + 1) → Equiv.Perm (Labels₁)) : Prop :=
      let u := (wit.oa idx).1
      let o := u.1
      let w := wit.level o sd
      GateAt w.M (act o) D₁ (jets * D₁) sh (bx₁.toEmbedding.trans wire)
        wit.R.σ yC w.s' (w.commonWalk (pr o) (d o) (u.2 sd)) (gc)

set_option maxHeartbeats 400000 in
/-- Gate readings on the actual level walks produce precisely the
ticket comparison, with no need to unfold the covered orders. -/
theorem visits_ticket (idx : Fin n₁) (sd : wit.Λ) {r : ℕ} (jets : ℕ)
    (pr : ∀ o, Fin (r + 1) → (wit.level o sd).V)
    (d : ∀ o, (wit.level o sd).V → (wit.level o sd).M.G)
    (act : ∀ o, (wit.level o sd).M.G → Equiv.Perm (Labels₁))
    (sh : Fin (r + 1) → Equiv.Perm (Labels₁))
    (ha : ArcVisit program gap page rep yA aRead qa tag wit ax₁ bx₁ (wit.lists.forward idx)
      sd jets pr d act sh)
    (hc : CommonVisit program gap page rep yC cRead qc tag wit bx₁ idx sd jets pr d act sh) :
    PresentsTicket program gap page rep wit ax₁ bx₁ yA yC aRead cRead qa qc tag idx :=
  walk_ticket program gap page rep yA yC aRead cRead qa qc tag wit ax₁ bx₁ idx sd jets pr d act sh ha hc

end

set_option maxHeartbeats 400000 in
/-- The ordered arc gate is read on the corresponding level walk. -/
def OrderedArc : Prop :=
  ∀ (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (idx : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows))
    (sd : Sd) {r : ℕ} (jets : ℕ)
    (pr : Fin (r + 1) → Jᵣ sd)
    (da : Jᵣ sd → GL (F rq alt sd).I (ZMod (2 ^ levels rq alt sd)))
    (act : GL (F rq alt sd).I (ZMod (2 ^ levels rq alt sd)) → Equiv.Perm (Labels₁))
    (sh : Fin (r + 1) → Equiv.Perm (Labels₁)),
    (let pos := idx
      let z₀ := (issueWindows lines F levels e he five ξc rq alt Z delay hk iz windows baseA) (finCongr hs pos)
      let sheet := orderedSheet (D := tower₁) (N := cover) _ φ (issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseA) z₀.1
      letI := coverAlgebra B cover right
      let input := fun e₀ : arcSol =>
        ((arcInputs Y n h hE eJ eL t err Δ hd).transport g).plug
          ((arcLift (B := B) het φ e₀).increments
            ((lines.line sd).seedCoords (F rq alt sd) (b₀ sd))
            (bottomMap B cover (lines.coverBase sd)))
      let action := input (baseA ((issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseA).lift z₀.1))
      GateAt ((lines.line sd).seedMarked (he rq alt sd) (h₀ sd) (hb sd) (q₀ sd))
        act D₁ (jets * D₁) sh (ψa) ω yA action (fun j =>
          (lines.sampledRoute (F rq alt) (levels rq alt) (e rq alt) (he rq alt) sheet sd
            (h₀ sd) (hb sd) pr da sh j).1) (ga)) →
    ArcVisit program gap page rep yA aRead qa tag (received) aa bb idx sd jets
      (fun _ => pr) (fun _ => da) (fun _ => act) sh

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
/-- Use the issued arc lift and its literal path at this position. -/
theorem ordered_arc :
    OrderedArc lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq
      baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc pow_time pow_error
      g φ hφ ω hω het hopen program gap page rep aa bb yA aRead qa tag := by
  intro hs idx sd r jets pr da act sh gate₀
  have hw := (arc_ticket_walks lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq
      baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc pow_time pow_error
      g φ hφ ω hω het hopen hs idx).2 sd
  have h := GateAt.reindex gate₀ hw.1 (hw.2 pr da sh)
  exact h

set_option maxHeartbeats 400000 in
/-- The ordered common gate is read on the corresponding level walk. -/
def OrderedCommon : Prop :=
  ∀ (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (idx : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows))
    (sd : Sd) {r : ℕ} (jets : ℕ)
    (pr : Fin (r + 1) → Jᵣ sd)
    (da : Jᵣ sd → GL (F rq alt sd).I (ZMod (2 ^ levels rq alt sd)))
    (act : GL (F rq alt sd).I (ZMod (2 ^ levels rq alt sd)) → Equiv.Perm (Labels₁))
    (sh : Fin (r + 1) → Equiv.Perm (Labels₁)),
    (let pos := idx
      let z₀ := (issueWindows lines F levels e he five ξc rq alt Z delay hk iz windows baseB) (finCongr hs pos)
      let sheet := orderedSheet (D := tower₁) (N := cover) _ φ (issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseB) z₀.1
      letI := coverAlgebra B cover right
      let input := fun e₀ : commonSol =>
        (Axes.common E₁ eL Δ hd).plug
          ((commonLift (B := B) het (g.comp (href.choose e₀))).increments
            ((lines.line sd).seedCoords (F rq alt sd) (b₀ sd))
            (bottomMap B cover (lines.coverBase sd)))
      let action := input (baseB ((issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseB).lift z₀.1))
      GateAt ((lines.line sd).seedMarked (he rq alt sd) (h₀ sd) (hb sd) (q₀ sd))
        act D₁ (jets * D₁) sh (ψc) ω yC action (fun j =>
          (lines.sampledRoute (F rq alt) (levels rq alt) (e rq alt) (he rq alt) sheet sd
            (h₀ sd) (hb sd) pr da sh j).1) (gc)) →
    CommonVisit program gap page rep yC cRead qc tag (received) bb idx sd jets
      (fun _ => pr) (fun _ => da) (fun _ => act) sh

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
/-- Use the common point chosen on the reference fibre at this position. -/
theorem ordered_common :
    OrderedCommon lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq
      baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc pow_time pow_error
      g φ hφ ω hω het hopen program gap page rep bb yC cRead qc tag := by
  intro hs idx sd r jets pr da act sh gate₀
  have hw := (common_ticket_walks lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq
      baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc pow_time pow_error
      g φ hφ ω hω het hopen hs idx).2 sd
  have h := GateAt.reindex gate₀ hw.1 (hw.2 pr da sh)
  exact h

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
