import SectionConjecture.LogBound.TorusExpansion.SeedReception
import SectionConjecture.LogBound.TraceCharts.SeedRoute

/-!
# Read both walks from the issued joint sheets

Trmark 397–405. At each physical position, read the ticket in the original
order with the conjugated coefficient map. The common order and the arc
order use opposite round trips on the lifts. Both keep every occurrence
of every vertex, including repetitions of a vertex along the path.
The substitution and the original walk are identified separately so
that convergence on the original series can be transported as well as
the gate itself. Deck translations are arbitrary at each ticket.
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

section

set_option maxHeartbeats 400000 in
/-- The issued arc ticket yields exactly the arc walk of this success witness. -/
def ArcTicketWalks : Prop :=
  ∀ (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁)) (pos : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows)),
    let wit := received
    let u₁ := (wit.ob pos).1
    let z₀ := (issueWindows lines F levels e he five ξc rq alt Z delay hk iz windows baseA) (finCongr hs pos)
    let sheet := orderedSheet (D := tower₁) (N := cover) _ φ (issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseA) z₀.1
    z₀.2 = (wit.ob pos).2 ∧
    ∀ (sd : Sd),
    let w₁ := wit.level (wit.pair u₁.1) sd
    letI := coverAlgebra B cover right
    let input := fun e₀ : arcSol =>
      ((arcInputs Y n h hE eJ eL t err Δ hd).transport g).plug
        ((arcLift (B := B) het φ e₀).increments
          ((lines.line sd).seedCoords (F rq alt sd) (b₀ sd))
          (bottomMap B cover (lines.coverBase sd)))
    let action := input (baseA ((issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseA).lift z₀.1))
    w₁.s = action ∧
    ∀ {r : ℕ} {Y₀ : Type} (pr : Fin (r + 1) → Jᵣ sd)
      (deck : Jᵣ sd → GL (F rq alt sd).I (ZMod (2 ^ levels rq alt sd)))
      (sh : Fin (r + 1) → Equiv.Perm Y₀) (j : Fin (r + 1)),
      (lines.sampledRoute (F rq alt) (levels rq alt) (e rq alt) (he rq alt) sheet sd
        (h₀ sd) (hb sd) pr deck sh j).1 =
        w₁.arcWalk pr deck (u₁.2 sd) j

set_option maxHeartbeats 400000 in
/-- The arc comparison holds before choosing a path or a shear. -/
theorem arc_ticket_walks :
    ArcTicketWalks lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts
      mq baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc pow_time pow_error
      g φ hφ ω hω het hopen := by
  intro hs pos wit u₁ z₀ sheet
  have hr := receiver_readings lines F levels e he five ξc rq alt Z delay hk iz windows
    lifts hlifts mq baseA (fun o => pair.symm (pair o)) pair.symm_apply_apply hs pos φ
  refine ⟨hr.2.1, ?_⟩
  have back : baseA ((issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseA).lift z₀.1) = u₁.1 := hr.1
  intro sd w₁ input action
  have act : w₁.s = action := congrArg input ((pair.symm_apply_apply u₁.1).trans back.symm)
  refine ⟨act, ?_⟩
  intro r Y₀ pr deck sh j
  have hv := hr.2.2.2 sd (pr j) (h₀ sd) (hb sd) (q₀ sd)
  exact congrArg (((lines.line sd).seedLevel (F rq alt sd) (levels rq alt sd)).push
      (deck (pr j))) hv

end

section

set_option maxHeartbeats 400000 in
/-- The issued common ticket yields exactly the common walk of this success witness. -/
def CommonTicketWalks : Prop :=
  ∀ (hs : ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) = (cnt₁)) (pos : Fin ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows)),
    let wit := received
    let u₁ := (wit.oa pos).1
    let z₀ := (issueWindows lines F levels e he five ξc rq alt Z delay hk iz windows baseB) (finCongr hs pos)
    let sheet := orderedSheet (D := tower₁) (N := cover) _ φ (issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseB) z₀.1
    z₀.2 = (wit.oa pos).2 ∧
    ∀ (sd : Sd),
    let w₁ := wit.level u₁.1 sd
    letI := coverAlgebra B cover right
    let input := fun e₀ : commonSol =>
      (Axes.common E₁ eL Δ hd).plug
        ((commonLift (B := B) het (g.comp (href.choose e₀))).increments
          ((lines.line sd).seedCoords (F rq alt sd) (b₀ sd))
          (bottomMap B cover (lines.coverBase sd)))
    let action := input (baseB ((issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseB).lift z₀.1))
    w₁.s' = action ∧
    ∀ {r : ℕ} {Y₀ : Type} (pr : Fin (r + 1) → Jᵣ sd)
      (deck : Jᵣ sd → GL (F rq alt sd).I (ZMod (2 ^ levels rq alt sd)))
      (sh : Fin (r + 1) → Equiv.Perm Y₀) (j : Fin (r + 1)),
      (lines.sampledRoute (F rq alt) (levels rq alt) (e rq alt) (he rq alt) sheet sd
        (h₀ sd) (hb sd) pr deck sh j).1 =
        w₁.commonWalk pr deck (u₁.2 sd) j

set_option maxHeartbeats 400000 in
/-- The common comparison holds before choosing a path or a shear. -/
theorem common_ticket_walks :
    CommonTicketWalks lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts
      mq baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc pow_time pow_error
      g φ hφ ω hω het hopen := by
  intro hs pos wit u₁ z₀ sheet
  have hr := receiver_readings lines F levels e he five ξc rq alt Z delay hk iz windows
    lifts hlifts mq baseB (fun o => pair (pair.symm o)) pair.apply_symm_apply hs pos φ
  refine ⟨hr.2.1, ?_⟩
  have back : baseB ((issueOrder lines F levels e he five ξc rq alt Z delay hk iz baseB).lift z₀.1) = u₁.1 := hr.1
  intro sd w₁ input action
  have act : w₁.s' = action := congrArg input (back.symm)
  refine ⟨act, ?_⟩
  intro r Y₀ pr deck sh j
  have hv := hr.2.2.2 sd (pr j) (h₀ sd) (hb sd) (q₀ sd)
  exact congrArg (((lines.line sd).seedLevel (F rq alt sd) (levels rq alt sd)).push
      (deck (pr j))) hv

end

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
