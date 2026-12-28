import SectionConjecture.LogBound.TorusExpansion.SeedAssembly
import SectionConjecture.LogBound.TraceCharts.SeedPhysical

/-!
# From a corrected event to the issued receiver positions

Use the reference common point fixed for the label. The outer pairing and
the corrected roots come from this event. The two orders count exactly the
positions issued for this request, before schedule replication.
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

local notation "ringC" => Pullback.Cover B.plus.toRingHom cover
local notation "inc" => algebraMap B.A ringC

omit [CharZero k] [Finite σ] [IsAlgClosed k]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)] [∀ t, Fintype (Jᵣ t)]
  [∀ t, DecidableEq (Jᵣ t)] in
/-- The common point agrees with the issued point, even when the event's
pairing differs from the reference bijection at zero. -/
theorem CommonPointsAt.at_ref (href : CommonPointsAt B v χ hdv)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (ref : arcSol ≃ commonSol) (qb : arcSol → ringC →+* qbar)
    (hl : ∀ x, (qb x).comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : ∀ x, (qb x).comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : ∀ x, (qb x).comp (fromCover B.plus.toRingHom cover) = χ.comp (ref x).toRingHom)
    (o : commonSol) :
    href.choose o = qb (ref.symm o) := by
  have hc := href.choose_spec
  exact B.eq_of_restrictions cover χ hopen v (hc.1 o) (hl (ref.symm o)) (hc.2.1 o) (hr (ref.symm o))
    ((hc.2.2 o).trans (ref_point (B := B) ref qb hi o).symm)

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

set_option maxHeartbeats 400000 in
/-- The shared event data supply the entire witness, including the formal lifts
at the two algebraic centres. The choice from `href` depends on the label's
common fibre, with no event pairing as argument. -/
abbrev seedReception : SuccessWitness p ((((issued).terms delay hk).marks mq rq alt : ℕ) * windows) :=
  let haux := inputs.choose_spec.choose_spec
  let hc := href.choose_spec
  issuedSuccessAt lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq
    baseA baseB b₀ h₀ hb q₀ pair (w := inputs.choose) (aux := inputs.choose_spec.choose)
    haux.2.1 haux.2.2 haux.1 θ actual trunc pow_time pow_error g φ hφ ω hω het hopen
    href.choose hc.1 hc.2.1 hc.2.2
    (fun a => arcLift (B := B) het φ a)
    (fun o => commonLift (B := B) het (g.comp (href.choose o)))

local notation "received" => seedReception lines F levels e he five ξc rq alt Z delay hk
  iz windows lifts hlifts mq baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc
  pow_time pow_error g φ hφ ω hω het hopen

/-- These are the embedding of the observation, the original matching of lifts
and the two permutations actually used by the receiver. -/
def ReceptionOrder : Prop :=
  let r := received
  r.R.σ = ω ∧ r.pair = pair ∧
    r.oa = SeedLines.AtOrder.receiverOrder lines F levels e he five ξc rq alt Z delay hk
      iz windows lifts hlifts mq baseB (fun o => pair (pair.symm o)) pair.apply_symm_apply ∧
    r.ob = SeedLines.AtOrder.receiverOrder lines F levels e he five ξc rq alt Z delay hk
      iz windows lifts hlifts mq baseA (fun o => pair.symm (pair o)) pair.symm_apply_apply

set_option maxHeartbeats 400000 in
/-- Pin the physical order before the gate comparison. -/
theorem reception_order :
    ReceptionOrder lines F levels e he five ξc rq alt Z delay hk iz windows lifts hlifts mq
      baseA baseB b₀ h₀ hb q₀ pair href inputs θ actual trunc pow_time pow_error
      g φ hφ ω hω het hopen := by
  unfold ReceptionOrder
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> unfold SeedLines.AtOrder.receiverOrder <;> with_reducible rfl

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
