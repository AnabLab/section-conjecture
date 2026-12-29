import SectionConjecture.LogBound.TorusExpansion.TicketWalks
import SectionConjecture.LogBound.TraceCharts.JointFace

/-!
# The paired receiver tickets have the same raw shift

Trmark 397–425. At a common position `idx` of the receiver, the arc ticket is the ordered
sheet of the arc order at `forward idx` and the common ticket is the ordered sheet of the common
order at `idx` (`arc_ticket_walks`, `common_ticket_walks`). Both read the level witnesses of the
same arc lift, matched vertex by vertex (`SuccessWitness.forward_eq`). So the reads at every
vertex hold with the arc and common substitutions of these witnesses (`LevelWitness.hconv₀`,
`LevelWitness.spec_ρ`). On the cover take the arc read of the shared packet lift, cut to right
degree zero; it agrees with the arc run of every base series in right degree zero
(`ReceiverFace.slice_base`). If every seed has a vertex, `SeedLines.raw_eq_of_reads` gives the
same raw shift for every ticket instruction (`paired_raw`).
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
    (pair : (Sol C.P.zeroPoint (C.P.Cover Bᵣ.ring)) ≃
      (Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) (C.P.Cover Bᵣ.ring)))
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


section

set_option maxHeartbeats 400000 in
/-- **The paired tickets have the same raw shift.** At a common position `idx`, take the arc
ticket at `forward idx` and the common ticket at `idx`, both ordered sheets of the issued joint
algebra read through `φ`. Every ticket instruction gives them the same raw shift. -/
def PairedRaw : Prop :=
  ∀ (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (idx : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows))
    (instr : SeedLines.TicketInstruction lines (F rq alt) (levels rq alt) (e rq alt)
      (he rq alt)),
    let za := (issueWindows lines F levels e he five ξc rq alt Z delay hk iz windows baseA)
      (finCongr hs ((received).lists.forward idx))
    let zc := (issueWindows lines F levels e he five ξc rq alt Z delay hk iz windows baseB)
      (finCongr hs idx)
    instr.shift.raw (orderedSheet (D := tower₁) (N := cover) _ φ
        (issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseA) za.1) =
      instr.shift.raw (orderedSheet (D := tower₁) (N := cover) _ φ
        (issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseB) zc.1)

/-- At an element of the common list, the matched arc element is the one read at `forward`. -/
private theorem ρ_forward {m : ℕ} (w : SuccessWitness p m) (i : Fin m) :
    w.ρ (w.ob (w.lists.forward i)).1 = (w.oa i).1 :=
  w.forward_eq (fun q => w.ρ q.1) Prod.fst (fun _ _ => rfl) i

-- Read both ordered lists at the same embedding of the issued joint algebra.
local notation "rA" => SeedLines.AtOrder.receiverOrder lines F levels e he five ξc rq alt Z delay
  hk iz windows lifts hlifts mq baseA (fun o => pair.symm (pair o)) pair.symm_apply_apply
set_option quotPrecheck false in
local notation "TA[" hs ", " j "]" => orderedSheet (D := tower₁) (N := cover) _ φ
  (issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseA)
  (issueWindows lines F levels e he five ξc rq alt Z delay hk iz windows baseA (finCongr hs j)).1
set_option quotPrecheck false in
local notation "TB[" hs ", " j "]" => orderedSheet (D := tower₁) (N := cover) _ φ
  (issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseB)
  (issueWindows lines F levels e he five ξc rq alt Z delay hk iz windows baseB (finCongr hs j)).1
set_option quotPrecheck false in
local notation "VX[" x ", " sd ", " j "]" => ((lines.line sd).seedSampledVertex (he rq alt sd) j
  (h₀ sd) (hb sd) (SeedLines.AtOrder.base lines (F rq alt) (levels rq alt) (e rq alt) (he rq alt) x)
  (SeedLines.AtOrder.point lines (F rq alt) (levels rq alt) (e rq alt) (he rq alt) x ⟨sd, j⟩)).1

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
private theorem arc_sheet_read (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (j₀ : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows)) (sd : Sd) (j : Jᵣ sd) :
    VX[TA[hs, j₀], sd, j] = (((received).level ((received).pair ((received).ob j₀).1.1) sd).Fa j).γ
      (((received).ob j₀).1.2 sd j) 0 :=
  (receiver_readings lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq baseA
    (fun o => pair.symm (pair o)) pair.symm_apply_apply hs j₀ φ).2.2.2 sd j (h₀ sd) (hb sd)
    (q₀ sd)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
private theorem common_sheet_read (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (i : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows))
    (uc : (received).Common) (hu : ((received).oa i).1 = uc) (sd : Sd) (j : Jᵣ sd) :
    VX[TB[hs, i], sd, j] = (((received).level uc.1 sd).Fb j).γ (uc.2 sd j) 0 := by
  subst hu
  exact (receiver_readings lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq
    baseB (fun o => pair (pair.symm o)) pair.apply_symm_apply hs i φ).2.2.2 sd j (h₀ sd) (hb sd)
    (q₀ sd)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
private theorem arc_sheet_base (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (j₀ : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows)) :
    SeedLines.AtOrder.base lines (F rq alt) (levels rq alt) (e rq alt) (he rq alt) (TA[hs, j₀]) =
      φ.comp (pair.symm (pair ((rA) j₀).1.1)).toRingHom :=
  (receiver_readings lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq baseA
    (fun o => pair.symm (pair o)) pair.symm_apply_apply hs j₀ φ).2.2.1

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
private theorem cut_cover_read (a₀ : arcSol) :
    letI := coverAlgebra B cover right
    ∃ Φ : cover →+* Puiseux (J ⊕ L) qbar, ∀ y (i : J ⊕ L → ℤ),
      (Φ y).coeff i = if ∀ j : L, i (.inr j) = 0 then
        (((arcLift (B := B) het φ a₀).read
          ((arcInputs Y n h hE eJ eL t err Δ hd).transport g)).comp
            (fromCover B.plus.toRingHom cover) y).coeff i else 0 := by
  letI := coverAlgebra B cover right
  exact TraceCharts.RightFace.exists_cut _
    (fun y => (arcLift (B := B) het φ a₀).read_nonneg _ _)

set_option quotPrecheck false in
local notation "UA[" idx "]" => ((received).ob ((received).lists.forward idx)).1
set_option quotPrecheck false in
local notation "A₀[" idx "]" => pair.symm (pair ((rA) ((received).lists.forward idx)).1.1)

set_option quotPrecheck false in
local notation "LV[" idx ", " sd "]" => (received).level ((received).pair (UA[idx]).1) sd
set_option quotPrecheck false in
local notation "WJ[" j₀ ", " sd "]" => (received).level ((received).pair ((received).ob j₀).1.1) sd

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
private theorem common_sheet_at_arc (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (i : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows))
    (x : (received).Arc) (hx : (received).ρ x = ((received).oa i).1) (sd : Sd) (j : Jᵣ sd) :
    VX[TB[hs, i], sd, j] = ((((received).level ((received).pair x.1) sd).Fb j).γ
      (((received).level ((received).pair x.1) sd).ρ j (x.2 sd j)) 0) :=
  common_sheet_read (hs := hs) (i := i) (hu := hx.symm) (sd := sd) (j := j) ..

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
private theorem arc_sheet_converges (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (j₀ : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows)) (sd : Sd) (j : Jᵣ sd)
    (f : ((WJ[j₀, sd]).M.F.A)) :
    RunConv (WJ[j₀, sd]).s ω (Sum.elim z' (WJ[j₀, sd]).b₀) (VX[TA[hs, j₀], sd, j] f) := by
  have hc := (WJ[j₀, sd]).hconv₀ j (((received).ob j₀).1.2 sd j) 0 f
  rw [← arc_sheet_read (hs := hs) (j₀ := j₀) (sd := sd) (j := j) ..] at hc
  exact hc

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
-- The common element is the image of this particular arc element under ρ.
private theorem matched_sheet_reads (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (idx : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows)) (sd : Sd) (j : Jᵣ sd)
    (f : (LV[idx, sd]).M.F.A) :
    spec ω z' ((LV[idx, sd]).s.run (VX[TA[hs, (received).lists.forward idx], sd, j] f)) =
      up ω ((LV[idx, sd]).s'.run (VX[TB[hs, idx], sd, j] f)) := by
  have hc := (LV[idx, sd]).spec_ρ j ((UA[idx]).2 sd j) 0 f
  have hb := common_sheet_at_arc (hs := hs) (i := idx) (x := UA[idx]) (hx := ρ_forward (received) idx) (sd := sd)
    (j := j) ..
  rw [substMarking_apply, substMarking_apply, ← arc_sheet_read (hs := hs)
    (j₀ := (received).lists.forward idx) (sd := sd) (j := j) ..,
    ← hb] at hc
  exact hc

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
private theorem cover_cut_on_base (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁))
    (j₀ : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows))
    (Φ : cover →+* Puiseux (J ⊕ L) qbar)
    (hΦ : letI := coverAlgebra B cover right
      ∀ y (i : J ⊕ L → ℤ), (Φ y).coeff i = if ∀ j : L, i (.inr j) = 0 then
        (((arcLift (B := B) het φ (pair.symm (pair ((rA) j₀).1.1))).read
          ((arcInputs Y n h hE eJ eL t err Δ hd).transport g)).comp
            (fromCover B.plus.toRingHom cover) y).coeff i else 0)
    (sd : Sd) (c : (lines.line sd).M.D.R) (m : J → ℤ) :
    (Φ (lines.coverBase sd c)).coeff (Sum.elim m 0) =
      ((WJ[j₀, sd]).s.run (((lines.line sd).seedCoords (F rq alt sd) (b₀ sd)).baseSeries
        ((SeedLines.AtOrder.base lines (F rq alt) (levels rq alt) (e rq alt) (he rq alt)
          (TA[hs, j₀])).comp (lines.coverBase sd)) c)).coeff (Sum.elim m 0) := by
  letI := coverAlgebra B cover right
  have hz : ∀ j : L, (Sum.elim m 0 : J ⊕ L → ℤ) (.inr j) = 0 := fun _ => rfl
  refine ((hΦ (lines.coverBase sd c) (Sum.elim m 0)).trans (if_pos hz)).trans ?_
  have hb₀ := congrArg (fun a : cover →+* qbar => a.comp (lines.coverBase sd))
    (arc_sheet_base (lines := lines) (F := F) (levels := levels) (e := e) (he := he)
      (five := five) (ξc := ξc) (rq := rq) (alt := alt) (Z := Z) (delay := delay)
      (hk := hk) (iz := iz) (windows := windows) (lifts := lifts) (hlifts := hlifts)
      (mq := mq) (baseA := baseA) (pair := pair) (φ := φ) (hs := hs) (j₀ := j₀) ..)
  have hbase := hb₀.trans (Pullback.origin_comp B.plus.toRingHom B.atOrigin φ
    (lines.coverBase sd) (OverSpread.pair_zero (C := C) B) (pair.symm (pair ((rA) j₀).1.1))).symm
  refine Eq.trans ?_ (congrArg (fun a =>
    ((WJ[j₀, sd]).s.run (((lines.line sd).seedCoords (F rq alt sd) (b₀ sd)).baseSeries
      a c)).coeff (Sum.elim m 0)) hbase.symm)
  have hπ : (bottomMap B cover (lines.coverBase sd))
      (((lines.line sd).seedCoords (F rq alt sd) (b₀ sd)).u 0) = 0 := by
    rw [bottomMap, RingHom.comp_apply, seed_base_sigma, map_zero]
  exact (congrArg (fun P => (sliceAt 0 P).coeff m)
    (slice_base ((lines.line sd).seedCoords (F rq alt sd) (b₀ sd))
      (arcLift (B := B) het φ (pair.symm (pair ((rA) j₀).1.1)))
      ((arcInputs Y n h hE eJ eL t err Δ hd).transport g)
      (bottomMap B cover (lines.coverBase sd)) hπ c)).symm

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
/-- If every seed has a vertex, the paired tickets have the same raw shift: the bridge of
`SeedLines.raw_eq_of_reads`, with the arc and common substitutions of the level witnesses of
the receiver, and on the cover the arc read of the shared packet lift, cut to right degree zero
(`ReceiverFace.slice_base`). -/
theorem paired_raw (hJ : ∀ sd, Nonempty (Jᵣ sd)) :
    PairedRaw lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq baseA
      baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc pow_time pow_error g φ hφ ω hω het
      hopen := by
  intro hs idx instr
  have hcut := cut_cover_read (Y := Y) (n := n) (h := h) (hE := hE) (eJ := eJ) (eL := eL) (t := t)
    (err := err) (Δ := Δ) (hd := hd) (g := g) (φ := φ) (het := het) (a₀ := A₀[idx])
  obtain ⟨ΦN, hΦN⟩ := hcut
  exact SeedLines.raw_eq_of_reads lines (F rq alt) (levels rq alt) (e rq alt) (he rq alt)
    (pl := some ⟨p, Fact.out⟩) ω z' TA[hs, (received).lists.forward idx] TB[hs, idx]
    b₀ h₀ hb (fun sd => (LV[idx, sd]).s) (fun sd => (LV[idx, sd]).s')
    (fun sd => (LV[idx, sd]).b₀) hJ (fun sd => (LV[idx, sd]).hb₀) (fun sd => (LV[idx, sd]).hm)
    (fun sd => (LV[idx, sd]).hι) (fun sd => (LV[idx, sd]).hnone)
    (fun sd j f => arc_sheet_converges (hs := hs) (j₀ := (received).lists.forward idx) (sd := sd) (j := j) (f := f) ..)
    (fun sd j f => matched_sheet_reads (hs := hs) (idx := idx) (sd := sd) (j := j) (f := f) ..) ΦN
    (fun y i hi => TraceCharts.RightFace.coeff_cut_eq_zero (hΦN y i) hi)
    (fun sd c m => cover_cut_on_base (hs := hs) (j₀ := (received).lists.forward idx) (Φ := ΦN) (hΦ := hΦN)
      (sd := sd) (c := c) (m := m) ..) instr

end

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
