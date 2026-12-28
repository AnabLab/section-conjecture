import SectionConjecture.LogBound.TraceCharts.ReceiverSegment
import SectionConjecture.LogBound.TraceCharts.EtaleLift
import SectionConjecture.LogBound.PointEndpoint.EndpointSample

/-!
# The receiver polygon on the original étale cover

Project the Taylor path to the finite neighbourhood used for lifting the
marked legs. Uniqueness on the whole interval identifies any lift from
the prescribed arithmetic sheet. At the middle and the end this gives
the readings on the full cover ring, including functions absent from the
finite neighbourhood test.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates Specialize
open Real (exp)
open scoped Classical

variable {S E R : Type} [CommRing S] [CommRing E] [CommRing R]
    [Algebra S E] [Algebra.Etale S E]

/-- The starting point is specified upstairs. Equality merely on the
base at the initial time would leave the sheet undetermined. -/
theorem EtaleLift.eq_of_projected_curve (incl : E →+* R)
    (χ : unitInterval → R →+* ℂ) (cont : ∀ a, Continuous fun v => χ v a)
    (p : unitInterval → E →+* ℂ) (cp : ∀ a, Continuous fun v => p v a)
    (start : p 0 = (χ 0).comp incl)
    (same : ∀ v, (p v).comp (algebraMap S E) =
      ((χ v).comp incl).comp (algebraMap S E)) :
    ∀ v, p v = (χ v).comp incl := by
  have eq := EtaleLift.eqOn_of_isPreconnected (P := S) (v := p)
    (v' := fun v => (χ v).comp incl) isPreconnected_univ
    (fun a => (cp a).continuousOn) (fun a => (cont (incl a)).continuousOn)
    (fun v _ a => RingHom.congr_fun (same v) a) (Set.mem_univ 0) start
  exact fun v => eq (Set.mem_univ v)

variable {k I Z J T : Type} [CommRing k] [Algebra (MvPolynomial I k) R]
    [Fintype Z] [Fintype J] {q : R →+* qbar} {η : I → Option Z}
    (l : Receiver.Lift k q η) {entry : T → R}
    (D : Receiver.Control l.map entry) (τ : qbar →+* ℂ)
    {d : Axes J} {K : IntermediateField ℚ qbar} (u : Axes.Inputs d K Z)

local notation "Pt" => Sol (algebraMap ℤ ℂ)

set_option maxHeartbeats 400000 in
/-- Supply the base tests before choosing the actual paired lift. The
control can also include the torus entries tested on the final segment.
The second estimate has exactly the direction of the marked tail. -/
theorem receiver_polygon_lift {B : ℝ} (hB : D.slope (Emb.ofCompleted none τ) ≤ B)
    {w : J → ℂ} (hw : Within (Emb.ofCompleted none τ) w u (chartDepth Z B 1))
    {ε δ : ℝ} (he : 0 ≤ ε) (hed : ε ≤ δ) (hd : δ < exp (-chartDepth Z B 1))
    (hx : ∀ j, ‖eval τ w (u.val j)‖ ≤ δ) (y : Z → ℂ)
    (hy : ∀ j, ‖eval τ w (u.val j) - y j‖ ≤ ε)
    (incl : E →+* R) {o : E →+* ℂ} (origin : (τ.comp q).comp incl = o)
    (F : Finset S) (hits : ∀ a ∈ F, ∃ j, entry j = incl (algebraMap S E a))
    {V : Set (Pt S)}
    (near : ∀ z : Pt S, (∀ a ∈ F,
      dist (z a) (o (algebraMap S E a)) ≤ 2 * inverseRate Z B * δ) → z ∈ V) :
    ∃ (g : C(unitInterval, V)) (χ : unitInterval → R →+* ℂ),
      (∀ a, Continuous fun v => χ v a) ∧ χ 0 = τ.comp q ∧
      (g 0).val.toRingHom = o.comp (algebraMap S E) ∧
      (∀ v, (g v).val.toRingHom = ((χ v).comp incl).comp (algebraMap S E)) ∧
      (∀ a, (g receiverHalf).val a = eval τ w (l.read u (incl (algebraMap S E a)))) ∧
      (∀ a, (g 1).val a = eval τ y (l.series (incl (algebraMap S E a)))) ∧
      (∀ v a j, entry j = incl (algebraMap S E a) →
        dist ((g v).val a) (o (algebraMap S E a)) ≤ 2 * inverseRate Z B * δ) ∧
      (∀ v, receiverHalf ≤ v → ∀ a j, entry j = incl (algebraMap S E a) →
        ‖(g v).val a - (g receiverHalf).val a‖ ≤ inverseRate Z B * ε) ∧
      ∀ p : unitInterval → E →+* ℂ, (∀ a, Continuous fun v => p v a) → p 0 = o →
        (∀ v, (p v).comp (algebraMap S E) = (g v).val.toRingHom) →
        (∀ v, p v = (χ v).comp incl) ∧
        (∀ a, p receiverHalf a = eval τ w (l.read u (incl a))) ∧
        ∀ a, p 1 a = eval τ y (l.series (incl a)) := by
  obtain ⟨χ, cont, start, mid, last, whole, tail⟩ :=
    receiver_polygon l D τ u hB hw he hed hd hx y hy
  let β : unitInterval → Pt S := fun v =>
    ⟨((χ v).comp incl).comp (algebraMap S E), fun _ => by simp⟩
  have cb : Continuous β := by
    apply Sol.isEmbedding.continuous_iff.mpr
    exact continuous_pi fun a => cont (incl (algebraMap S E a))
  have bound (v a j) (hj : entry j = incl (algebraMap S E a)) :
      dist (β v a) (o (algebraMap S E a)) ≤ 2 * inverseRate Z B * δ := by
    rw [dist_eq_norm, ← origin]
    change ‖χ v (incl (algebraMap S E a)) - τ (q (incl (algebraMap S E a)))‖ ≤ _
    rw [← hj]
    exact whole v j
  have inside (v) : β v ∈ V := by
    refine near (β v) fun a ha => ?_
    obtain ⟨j, hj⟩ := hits a ha
    exact bound v a j hj
  let g : C(unitInterval, V) := ⟨fun v => ⟨β v, inside v⟩, cb.subtype_mk _⟩
  have above (v) : (g v).val.toRingHom = ((χ v).comp incl).comp (algebraMap S E) := rfl
  refine ⟨g, χ, cont, start, ?_, above, fun a => mid (incl (algebraMap S E a)),
    fun a => last (incl (algebraMap S E a)), bound, ?_, ?_⟩
  · rw [above, start, origin]
  · intro v hv a j hj
    change 1 / 2 ≤ (v : ℝ) at hv
    change ‖χ v (incl (algebraMap S E a)) - χ receiverHalf (incl (algebraMap S E a))‖ ≤ _
    rw [← hj, norm_sub_rev]
    exact tail v hv j
  · intro p cp init proj
    have eq := EtaleLift.eq_of_projected_curve (S := S) incl χ cont p cp
      (by rw [init, start, origin]) (fun v => (proj v).trans (above v))
    refine ⟨eq, fun a => ?_, fun a => ?_⟩
    · rw [eq, RingHom.comp_apply, mid]
    · rw [eq, RingHom.comp_apply, last]

/-- A priced endpoint chart reads the same physical point as the marked
lift, even if the test control included many more functions. -/
theorem receiver_polygon_sample {L A : Type} [Field L] [dZ : DecidableEq Z] [dJ : DecidableEq J]
    {φ : L →+* qbar} {N : ℕ} {chart : PointEndpoint.Chart A φ u.subst N}
    (incl : E →+* R) (slot : A → E) (hf : ∀ j, chart.f j = l.series (incl (slot j)))
    {e : J → ℕ+} {cost : J → ℝ} {w : J → ℂ}
    (price : chart.Prices (Emb.ofCompleted none τ) e cost) (hz : ∀ j, ‖w j‖ < rad e cost j)
    (p : unitInterval → E →+* ℂ)
    (mid : ∀ a, p receiverHalf a = eval τ w (l.read u (incl a))) (j : A) :
    p receiverHalf (slot j) = (PointEndpoint.Chart.sample price hz).value j := by
  rw [mid]
  have hZ : dZ = Classical.typeDecidableEq Z := Subsingleton.elim _ _
  have hJ : dJ = Classical.typeDecidableEq J := Subsingleton.elim _ _
  subst dZ
  subst dJ
  exact (PointEndpoint.Chart.lift_value (A := chart) l u
    (fun i => incl (slot i)) hf τ price hz j).symm

end SectionConjecture.LogBound.TraceCharts
