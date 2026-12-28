import SectionConjecture.LogBound.PriceChange.TicketTagsAt
import SectionConjecture.LogBound.TraceCharts.GateAt
import SectionConjecture.LogBound.TorusExpansion.TicketWalks

/-!
# Tags from the selected pair of ordered sheets

Trmark 397–425. The controls below are on the original seed charts and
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

local instance ticketPositionSky : InterpolationSystem := recovery.sky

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
/-- Gate readings on the actual level walks produce precisely the
ticket comparison, with no need to unfold the covered orders. -/
theorem walk_ticket (idx : Fin n₁) (sd : wit.Λ) {r : ℕ} (jets : ℕ)
    (pr : ∀ o, Fin (r + 1) → (wit.level o sd).V)
    (d : ∀ o, (wit.level o sd).V → (wit.level o sd).M.G)
    (act : ∀ o, (wit.level o sd).M.G → Equiv.Perm (Labels₁))
    (sh : Fin (r + 1) → Equiv.Perm (Labels₁))
    (ha :
      let u := (wit.ob (wit.lists.forward idx)).1
      let o := wit.pair u.1
      let w := wit.level o sd
      GateAt w.M (act o) D₁ (jets * D₁) sh
        ((Equiv.sumCongr ax₁ bx₁).toEmbedding.trans arcWire)
        wit.R.σ yA w.s (w.arcWalk (pr o) (d o) (u.2 sd)) (ga))
    (hc :
      let u := (wit.oa idx).1
      let o := u.1
      let w := wit.level o sd
      GateAt w.M (act o) D₁ (jets * D₁) sh (bx₁.toEmbedding.trans wire)
        wit.R.σ yC w.s' (w.commonWalk (pr o) (d o) (u.2 sd)) (gc)) :
    PresentsTicket program gap page rep wit ax₁ bx₁ yA yC aRead cRead qa qc tag idx := by
  exact ⟨sd, r, jets, pr, d, act, sh, ha.choose_spec.1, hc.choose_spec.1,
    ha.choose_spec.2, hc.choose_spec.2⟩
end

set_option maxHeartbeats 400000 in
/-- Order the two lifts independently. Both place the window last. -/
def ReceptionWindows : Prop :=
  let w := received
  ∀ i, (w.ob i).2.val = i.val % windows ∧ (w.oa i).2.val = i.val % windows

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
/-- Both physical row orders have the window needed by
`ticket_tags_at_forward`, with the identity map on windows. -/
theorem reception_windows :
    ReceptionWindows lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq
      baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc pow_time pow_error
      g φ hφ ω hω het hopen := by
  intro i
  exact ⟨rfl, rfl⟩

open VolumeComparison.Puiseux Groups
open PadicSchanuel.LocalWeights

section
variable {n₁ : ℕ} (w : SuccessWitness p n₁) (ax₁ : w.R.A ≃ Option Ports) (bx₁ : w.R.B ≃ Bool ⊕ Ports)

set_option maxHeartbeats 400000 in
/-- Compare the tags using the moduli of the original two positions. -/
theorem paired_rows
    {A₁ C₁ : Type}
    (arc : A₁ → HRead program) (common : C₁ → HRead program)
    (chartA : ∀ x, (arc x).moving.Chart (Arc Ports))
    (chartC : ∀ x, (common x).moving.Chart (Common Ports))
    (oa : Fin n₁ ≃ A₁ × Fin w.windows) (oc : Fin n₁ ≃ C₁ × Fin w.windows)
    (idx : Fin n₁)
    {size : ℕ} [NeZero size] {root : ℂ_[p]} (hroot : IsPrimitiveRoot root size)
    (ha : ∀ j, yA (.inl (ax₁ j)) = w.R.a j)
    (hc : ∀ j, yA (shared j) = yC j)
    (ax : ∀ u, (chartA u).axis = PriceChange.RoleSlots.moving.trans shared)
    (cx : ∀ u, (chartC u).axis = PriceChange.RoleSlots.moving)
    (lastA : ∀ i, (oa i).2.val = i.val % w.windows)
    (lastC : ∀ i, (oc i).2.val = i.val % w.windows)
    (hw : ∀ i, (w.ob i).2.val = i.val % w.windows ∧ (w.oa i).2.val = i.val % w.windows) :
    let a := (oa (w.lists.forward idx)).1
    let c := (oc idx).1
    (∀ t, PresentsTicket program gap page rep w ax₁ bx₁ yA yC
      (arc a) (common c) (chartA a) (chartC c) t idx) →
    (oa (w.lists.forward idx)).2 = (oc idx).2 ∧
    yA ∘ (scalar.trans shared) = yC ∘ scalar ∧
    ∀ t,
      AbsoluteM w.R.σ yA (((arc a).moving.chartTags gap (chartA a).wire page rep) t).val ∧
      AbsoluteM w.R.σ yC (((common c).moving.chartTags gap (chartC c).wire page rep) t).val ∧
      ∀ j : Fin size,
        evalM w.R.σ (FourierPump.phase ((chartA a).axis true) ((chartA a).axis false)
          size 1 root 1 yA j 0) (((arc a).moving.chartTags gap (chartA a).wire page rep) t).val =
        evalM w.R.σ (FourierPump.phase ((chartC c).axis true) ((chartC c).axis false)
          size 1 root 1 yC j 0) (((common c).moving.chartTags gap (chartC c).wire page rep) t).val := by
  intro a c shots
  exact ticket_tags_at_forward program gap page rep w ax₁ bx₁ yA yC arc common
    chartA chartC oa oc idx hroot ha hc ax cx id
    (fun i => Fin.ext ((lastA i).trans (hw i).1.symm))
    (fun i => Fin.ext ((lastC i).trans (hw i).2.symm)) shots
end

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
