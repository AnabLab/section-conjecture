import SectionConjecture.LogBound.MarkedSelection.AcceptedCompact
import SectionConjecture.LogBound.TorusCharts.Marked
import SectionConjecture.LogBound.TorusExpansion.CapturedCommonReadings

/-!
# The common comparison at an accepted packet label

Trperiod 981–1013 and trmark 119–141. Undo the change of coefficients
on the paired sheet before applying the compact estimate. The ordinary
powers are then exact at the same embedding. Use the actual ordinary
addresses also for the independent perturbations of the inverse.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter Topology AV SmallDivision Vertical Division Complexity
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres Marking AGp.Mark JointPlan PeriodBoxes Sampling
open AffinePackets.Graph.Extensions AlgebraicGeometry
open Arith VolumeComparison Puiseux MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver Receiver.Pullback MovingGates TraceCharts PriceChange.RoleSlots
open scoped Classical

attribute [local instance] PairPatch.ring PairPatch.alg Packet.ground Packet.tower

variable [Algebra f.π.F ℂ] {σ τ : Type} [Finite τ] {u : σ → l.T.R}
  {V : TorusCharts.Values l.T τ} (ν : InverseChart.Parameters l.T.origin u)
  (patch : PairPatch l.T V.den (u ∘ ν.index) ν.coord)
  (right : patch.RightData) (A : Type) [CommRing A] [Algebra (Localization.Away V.den) A]
  [Module.Finite (Localization.Away V.den) A] [Algebra.Etale (Localization.Away V.den) A]

local notation "baseR" => Localization.Away V.den
local notation "ringC" => Cover patch.plus.toRingHom A
local notation "inc" => algebraMap patch.A ringC
local notation "incl" => fromCover patch.plus.toRingHom A

/-- Reading all roots at fixed physical addresses, including the ordinary
ones. Keep the ordinary tuple abstract while estimating the endpoint. -/
def CommonLegAt (M κ : ℝ) (common : ringC →+* qbar) (ι : qbar →+* ℂ)
    (fieldMap : k →+* qbar) (v : l.T.R →ₐ[k] k) (unit : IsUnit (v V.den))
    {ρ : Type} {d : ℕ} (ordinary : Slots σ ρ d → k) : Prop :=
    letI := coordinates (k := k) patch.plus.toRingHom A right.args
    let entry : τ → ringC := fun j => incl (algebraMap baseR A (V.coord j).val)
    ∀ (lift : Receiver.Lift k common (freeze : ν.J ⊕ ν.J → Option ν.J))
      {a₁ charge : ℝ} {Δ : Type} [Fintype Δ] {o₁ n₁ r₁ : ℕ}
      (belt : BeltAxes Δ o₁ n₁ r₁ a₁ charge) (s₁ : ℝ) (idx : Slots σ ρ d ↪ Δ)
      (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      belt.dep.Sm.val ≤ M * κ → M + 4 ≤ belt.dep.delta.val →
    ∀ E₀ : IntermediateField ℚ qbar,
    let j₀ : ν.J ↪ Δ := (⟨ν.index, ν.injective⟩ : ν.J ↪ σ).trans
      (Function.Embedding.inl.trans idx)
    let e := belt.ord.common (Δ := Δ)
    let depth := belt.dep.common (Δ := Δ) κ s₁
    let F := Axes.common E₀ e (fun i => perturb (j₀ i)) (fun i => perturb_free (j₀ i))
    ∀ {L : Type} [Field L] {φ : L →+* qbar} {N : ℕ}
      (chart : PointEndpoint.Chart τ φ F.subst N), (∀ b, chart.f b = lift.series (entry b)) →
    ∀ (roots : Slots σ ρ d ⊕ τ → L) (hr : ∀ b, roots b ≠ 0),
      (∀ b, φ (roots (.inl b) ^ N) = fieldMap (ordinary b)) →
      (∀ j, chart.P j = roots (.inr j)) →
    let β := (Emb.ofCompleted none ι).cHom.comp φ
    let w := holdSample axes σ₀ κ₀ (tint e depth (ξ ∘ shared))
    ∃ (g : Common Δ → ℝ) (price : chart.Prices (Emb.ofCompleted none ι) e g)
      (hz : ∀ b, ‖w b‖ < rad e g b),
      (∀ a, g (perturb (j₀ a)) ≤ 2 * κ) ∧
      let X := PointArc.join
        (PointArc.constant (fun b => roots (.inl b)) (fun b => hr (.inl b)) hz N β)
        (PointEndpoint.Chart.sample price hz)
      X.P = roots ∧ ∀ b, ‖X.value b -
        (ι.comp fieldMap) (Sum.elim ordinary (V.atPoint v unit) b)‖ ≤
          Real.exp (-(belt.dep.Sm.val / κ * κ + κ))

set_option maxHeartbeats 400000 in
/-- Estimate the joined tuple on a fixed compact set of pair points. -/
theorem eventually_captured_common_leg [Algebra f.π.F patch.A]
    {Q : Set (Sol (algebraMap f.π.F ℂ) patch.A)} (hQ : IsCompact Q) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ κ : ℝ in atTop, ∀ (common : ringC →+* qbar) (ι : qbar →+* ℂ),
      (∃ b ∈ Q, (ι.comp common).comp (algebraMap patch.A ringC) = b.toRingHom) →
    ∀ (fieldMap : k →+* qbar) (v : l.T.R →ₐ[k] k) (unit : IsUnit (v V.den))
      (x : Sol (Fractions.lift V.den v unit).toRingHom A),
      common.comp incl = fieldMap.comp x.toRingHom →
    ∀ {ρ : Type} {d : ℕ} (ordinary : Slots σ ρ d → k),
      CommonLegAt (V := V) ν patch right A M κ common ι fieldMap v unit ordinary := by
  let := coordinates (k := k) patch.plus.toRingHom A right.args
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_captured_common (V := V) ν patch right A (algebraMap f.π.F ℂ) hQ
      (show 0 ≤ M + 1 by positivity)] with κ hk ready
  intro common ι here fieldMap v unit x paired ρ d ordinary
  unfold CommonLegAt
  intro entry lift a₁ charge Δ _ o₁ n₁ r₁ belt s₁ idx ξ σ₀ κ₀
    cap hδ E₀ j₀ e depth F L _ φ N chart hf roots hn power keep β w
  obtain ⟨g, price, hz, paid, endpoint⟩ :=
    ready common lift ι here fieldMap (ι.comp fieldMap) v unit x paired rfl
      belt s₁ j₀ ξ σ₀ κ₀ (by linarith only [hδ]) E₀ chart hf
  refine ⟨g, price, hz, paid, ?_⟩
  intro X
  refine ⟨?_, ?_⟩
  · funext i
    cases i with
    | inl i => rfl
    | inr j => exact keep j
  have fit : Real.exp (-((M + 1) * κ)) ≤ Real.exp (-(belt.dep.Sm.val / κ * κ + κ)) := by
    rw [div_mul_cancel₀ _ hk.ne', add_mul, one_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (add_le_add cap le_rfl))
  exact joined_belt_common (V := V) ι fieldMap (ι.comp fieldMap) rfl v unit
    ordinary (fun i => roots (.inl i)) (fun i => hn (.inl i)) power hz
    (PointEndpoint.Chart.sample price hz) endpoint fit

set_option maxHeartbeats 400000 in
/-- One acceptance neighbourhood and one cutoff work for every packet,
for all the paired sheets in their supplied order and every root order.
The target is the complete ordinary tuple of the marked chart. -/
theorem eventually_accepted_common_leg
    (hopen : IsOpenImmersion (pairMap l.T patch.left patch.right)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ U₀ ∈ 𝓝 (0 : (model f.π.A).pt (Vertical.base f.π.F ℂ)), ∀ᶠ κ : ℝ in atTop,
    ∀ W₀ ⊆ U₀, ∀ {C₁ : ℕ} {r : Stages f C₁} {E : IntermediateField f.π.F ℂ_[p]}
      {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
      {t i q : ℕ} {P : Packet r E D B W t i q} {a : P.Label}
      {ρ : Type} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
      {α : Rate T.forms} {K : IntermediateField ℚ k} {n : ℕ} {H : D.ListOnOpen z α K n}
      (hv : V.Fits B) (C : MarkedCentres.Centre P a H) (twist : qbar ≃ₐ[ℚ] qbar)
      (ι : qbar →+* ℂ),
      PeriodBoxes.accepted (W := W₀) P.point.Z.points P.point.C.sample.s P.readings.shift a
        (ι.comp (subq P.point.C.sample.s.L)) →
    let v := C.g.q (r.level i)
    let unit := TorusCharts.marked_unit hv C.g (r.level i)
    let χ := twist.symm.toRingEquiv.toRingHom.comp C.ext.toQ
    ∀ {Γ : Type} (qb : Γ → ringC →+* qbar)
      (points : Γ → Sol (Fractions.lift V.den v unit).toRingHom A),
      (∀ j, (qb j).comp ((inc).comp patch.left.toRingHom) = χ.comp v.toRingHom) →
      (∀ j, (qb j).comp ((inc).comp patch.right.toRingHom) = χ.comp l.T.origin.toRingHom) →
      (∀ j, (qb j).comp incl = χ.comp (points j).toRingHom) →
    ∀ j,
    let common := twist.toRingEquiv.toRingHom.comp (qb j)
    CommonLegAt (V := V) ν patch right A M κ common ι C.ext.toQ v unit
      (MarkedJets.entries C.g (r.level i)) := by
  have compact := compact_accepted (l := l) (f := f) patch.left patch.right
    patch.plus.toRingHom A patch.atOrigin patch.pointL patch.pointR hopen
  let : Algebra f.π.F patch.A := ((algebraMap k patch.A).comp f.π.incl).toAlgebra
  obtain ⟨Q, hQ, U₀, hU, capture⟩ := compact
  refine ⟨U₀, hU, ?_⟩
  filter_upwards [eventually_captured_common_leg (V := V) ν patch right A hQ hM]
    with κ ready
  intro W₀ hW C₁ r E s D B W t i q P a ρ z T α K n H hv C twist ι accepted v unit χ
    Γ qb points hl hr hb j common
  have here := capture W₀ hW C twist ι accepted qb hl hr j
  have paired : common.comp incl = C.ext.toQ.comp (points j).toRingHom := by
    change twist.toRingEquiv.toRingHom.comp ((qb j).comp incl) = _
    rw [hb]
    exact RingHom.ext fun b => twist.apply_symm_apply _
  exact ready common ι here C.ext.toQ v unit (points j) paired (MarkedJets.entries C.g (r.level i))

end SectionConjecture.LogBound.TorusExpansion
