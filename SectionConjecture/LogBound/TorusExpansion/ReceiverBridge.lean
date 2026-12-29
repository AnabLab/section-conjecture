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

/-- Read a relation at each pair picked by this receiver, retaining
the full positions before either list is projected to a mark. -/
def AtForwardPositions {m : ℕ} (w : SuccessWitness p m) (P : Fin m → Fin m → Prop) : Prop :=
  ∀ i, P i (w.lists.forward i)

set_option maxHeartbeats 400000 in
/-- **The paired tickets have the same raw shift.** At a common position `idx`, take the arc
ticket at `forward idx` and the common ticket at `idx`, both ordered sheets of the issued joint
algebra read through `φ`. Every ticket instruction gives them the same raw shift. -/
def PairedRaw : Prop :=
  ∀ (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁)),
    AtForwardPositions (received) fun idx j₀ =>
      ∀ instr : SeedLines.TicketInstruction lines (F rq alt) (levels rq alt) (e rq alt)
        (he rq alt),
      let za := (issueWindows lines F levels e he five ξc rq alt Z delay hk iz windows baseA)
        (finCongr hs j₀)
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


private theorem at_forward {m : ℕ} {w : SuccessWitness p m} {P : Fin m → Fin m → Prop}
    (read : ∀ i j, w.ρ (w.ob j).1 = (w.oa i).1 → P i j) :
    AtForwardPositions w P :=
  fun i => read i _ (ρ_forward w i)

-- Compare markings in one level before substituting the full receiver data.
private theorem rays_agree {R : RootData p} (w : LevelWitness R) (v : w.V) (x : w.La v)
    (a b : w.M.F.A →+* Puiseux w.U.Var qbar)
    (ha : a = (w.Fa v).γ x 0)
    (hb : b = (w.Fb v).γ (w.ρ v x) 0) :
    (∀ f, RunConv w.s R.σ (Sum.elim R.a w.b₀) (a f)) ∧
    (∀ f, spec R.σ R.a (w.s.run (a f)) = up R.σ (w.s'.run (b f))) := by
  subst a
  subst b
  refine ⟨w.hconv₀ v x 0, fun f => ?_⟩
  have h := w.spec_ρ v x 0 f
  rw [substMarking_apply, substMarking_apply] at h
  exact h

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
  intro hs
  refine at_forward ?_
  intro idx j₀ paired instr za zc
  let wit := received
  let u₁ := (wit.ob j₀).1
  let lvl := wit.level (wit.pair u₁.1)
  let arc := orderedSheet (D := tower₁) (N := cover) C.P.zeroPoint φ
    (issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseA) za.1
  let inside := orderedSheet (D := tower₁) (N := cover)
    (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) φ
    (issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseB) zc.1
  let vertex := fun (x : tower₁ →+* qbar) (sd : Sd) (j : Jᵣ sd) =>
    ((lines.line sd).seedSampledVertex (he rq alt sd) j (h₀ sd) (hb sd)
      (SeedLines.AtOrder.base lines (F rq alt) (levels rq alt) (e rq alt) (he rq alt) x)
      (SeedLines.AtOrder.point lines (F rq alt) (levels rq alt) (e rq alt) (he rq alt) x ⟨sd, j⟩)).1
  have hr := receiver_readings lines F levels e he five ξc rq alt Z delay hk iz windows
    lifts hlifts mq baseA (fun o => pair.symm (pair o)) pair.symm_apply_apply hs j₀ φ
  have arcWalk := arc_ticket_walks lines F levels e he five ξc rq alt Z delay hk iz windows
    lifts hlifts mq baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc pow_time pow_error
    g φ hφ ω hω het hopen hs j₀
  have commonWalk := common_ticket_walks lines F levels e he five ξc rq alt Z delay hk iz windows
    lifts hlifts mq baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc pow_time pow_error
    g φ hφ ω hω het hopen hs idx
  -- Move the entire common element once, before projecting any of its vertices.
  have right_at (uc : wit.Common) (hu : (wit.oa idx).1 = uc) (sd : Sd) (j : Jᵣ sd) :
      (vertex inside sd j) = ((wit.level uc.1 sd).Fb j).γ (uc.2 sd j) 0 := by
    subst uc
    have h₁ := (commonWalk.2 sd).2 (fun _ : Fin (0 + 1) => j) (fun _ => 1)
      (fun _ => Equiv.refl Unit) 0
    let T := (lines.line sd).seedLevel (F rq alt sd) (levels rq alt sd)
    have end₁ := Torsor.push_one (wit.level (wit.oa idx).1.1 sd).M.F
      (((wit.level (wit.oa idx).1.1 sd).Fb j).γ ((wit.oa idx).1.2 sd j) 0)
    exact (Torsor.push_one T (vertex inside sd j)).symm.trans (h₁.trans end₁)
  have right_match := right_at _ paired.symm
  have agree (sd : Sd) (j : Jᵣ sd) :
      (∀ f, RunConv (lvl sd).s ω (Sum.elim z' (lvl sd).b₀) ((vertex arc sd j) f)) ∧
      (∀ f, spec ω z' ((lvl sd).s.run ((vertex arc sd j) f)) =
        up ω ((lvl sd).s'.run ((vertex inside sd j) f))) := by
    have h₂ := (arcWalk.2 sd).2 (fun _ : Fin (0 + 1) => j) (fun _ => 1)
      (fun _ => Equiv.refl Unit) 0
    let T := (lines.line sd).seedLevel (F rq alt sd) (levels rq alt sd)
    have end₂ := Torsor.push_one (lvl sd).M.F (((lvl sd).Fa j).γ (u₁.2 sd j) 0)
    have left₀ := (Torsor.push_one T (vertex arc sd j)).symm
    have left₁ := h₂.trans end₂
    have ha := left₀.trans left₁
    have hb' := right_match sd j
    exact rays_agree (lvl sd) j (u₁.2 sd j) (vertex arc sd j) (vertex inside sd j) ha hb'
  let opening := pair.symm (pair u₁.1)
  have hcut := cut_cover_read (Y := Y) (n := n) (h := h) (hE := hE) (eJ := eJ) (eL := eL) (t := t)
    (err := err) (Δ := Δ) (hd := hd) (g := g) (φ := φ) (het := het) (a₀ := opening)
  obtain ⟨ΦN, hΦN⟩ := hcut
  refine SeedLines.raw_eq_of_reads lines (F rq alt) (levels rq alt) (e rq alt) (he rq alt)
    (pl := some ⟨p, Fact.out⟩) ω z' arc inside
    b₀ h₀ hb (fun sd => (lvl sd).s) (fun sd => (lvl sd).s')
    (fun sd => (lvl sd).b₀) hJ (fun sd => (lvl sd).hb₀) (fun sd => (lvl sd).hm)
    (fun sd => (lvl sd).hι) (fun sd => (lvl sd).hnone)
    (fun sd j => (agree sd j).1) (fun sd j => (agree sd j).2) ΦN
    (fun y i hi => TraceCharts.RightFace.coeff_cut_eq_zero (hΦN y i) hi) ?_ instr
  intro sd c m
  letI := coverAlgebra B cover right
  have hz : ∀ j : L, (Sum.elim m 0 : J ⊕ L → ℤ) (.inr j) = 0 := fun _ => rfl
  refine ((hΦN (lines.coverBase sd c) (Sum.elim m 0)).trans (if_pos hz)).trans ?_
  have ha : SeedLines.AtOrder.base lines (F rq alt) (levels rq alt) (e rq alt)
      (he rq alt) arc = φ.comp opening.toRingHom := hr.2.2.1
  have hb₀ := congrArg (fun a : cover →+* qbar => a.comp (lines.coverBase sd)) ha
  have hbase := hb₀.trans (Pullback.origin_comp B.plus.toRingHom B.atOrigin φ
    (lines.coverBase sd) (OverSpread.pair_zero (C := C) B) opening).symm
  refine Eq.trans ?_ (congrArg (fun a =>
    ((lvl sd).s.run (((lines.line sd).seedCoords (F rq alt sd) (b₀ sd)).baseSeries
      a c)).coeff (Sum.elim m 0)) hbase.symm)
  have hπ : (bottomMap B cover (lines.coverBase sd))
      (((lines.line sd).seedCoords (F rq alt sd) (b₀ sd)).u 0) = 0 := by
    have lifted := congrArg (fromCover B.plus.toRingHom cover)
      (seed_base_sigma lines (F rq alt) sd (b₀ sd))
    exact lifted.trans (map_zero _)
  have slice :=
    (slice_base ((lines.line sd).seedCoords (F rq alt sd) (b₀ sd))
      (arcLift (B := B) het φ opening)
      ((arcInputs Y n h hE eJ eL t err Δ hd).transport g)
      (bottomMap B cover (lines.coverBase sd)) hπ c)
  exact congrArg (fun P : Puiseux J qbar => P.coeff m) slice.symm

end

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
