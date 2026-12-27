import SectionConjecture.LogBound.SeedEstimates.RequestedPairs
import SectionConjecture.LogBound.SeedEstimates.TransportIndex
import SectionConjecture.LogBound.SeedCategory.DetectorLow
import SectionConjecture.LogBound.SeedCategory.PacketChart
import SectionConjecture.LogBound.SeedCategory.RayCharts
import SectionConjecture.LogBound.SeedCategory.BasisEvaluate
import SectionConjecture.LogBound.SeedCategory.Stage

/-!
# The two prescribed formal transports at the reference mark

For #2721. Choose the finite tests on the terminal desk before the
comparison world. At a tangent stage the detector of this occurrence
provides one frame, one cost and both transports. The small return bound
is needed only at the measured picks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid SeedCategory GenericArcs FlagRealization
open scoped Classical LaurentSeries

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace RefinementChain

/-- Image of a coefficient on the terminal desk, in the prescribed order. -/
def extend (l : RefinementChain D E) : D.1.A →+* E.1.A := by
  induction l with
  | nil => exact RingHom.id _
  | @step D E F i _ ih => exact ih.comp (Desk.arrow (show D.1 ≤ E.1 from i)).ψ

omit [Tangent.Current] in
theorem restrict_apply (l : RefinementChain D E) {A : Type} [CommRing A]
    (ψ : E.1.A →+* A) (a : D.1.A) : l.restrict ψ a = ψ (l.extend a) := by
  induction l with
  | nil => rfl
  | @step D E F i _ ih => exact ih ψ ((Desk.arrow (show D.1 ≤ E.1 from i)).ψ a)

omit [Tangent.Current] in
theorem back_apply (l : RefinementChain D E) (y : EmbeddingReturn E.1) (a : D.1.A) :
    D.1.eval (l.back y).y a = E.1.eval y.y (l.extend a) := by
  induction l with
  | nil => rfl
  | @step D E F i r ih =>
    let f := Desk.arrow (show D.1 ≤ E.1 from i)
    exact (DFunLike.congr_fun (Pass.eval_lift f (r.back y).y) a).trans (ih y (f.ψ a))

end RefinementChain

/-- The cost, ordinary gauge and regauged packets belong to the same order. -/
theorem Tests.Selected.witnesses {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {w : DetectorData X Y} {f : Pass D.1 X.X.H} {a : Y.ι} {c : D.1.A}
    {r : Detector.Ray w f a c} (h : B.Selected D r) :
    X.X.Good ∧ Y.V.Adapts Y.g Y.e ∧ IsUnit (f.ψ (Detector.denominator w)) ∧
    (∃ b, Y.Sharp b) ∧ ∃ m, PacketsOn w m h.cost := by
  cases h with
  | @mk X f x m D i a c r _ unit =>
    let b := (B X f x).test m
    exact ⟨(B X f x).good, b.bounded.good.adapts, unit, b.sharp, m, b.packets⟩

namespace PairRequest

variable (q : PairRequest B E)

section
variable [M : World] [Arith M] [BandRules M] [AutWorld M] [IndexWorld M]
    {S : Transport.Scale}

/-- Named output for the subsequent analytic chart. Both transports use
the same gauge, index equivalences and compatible frame. -/
structure Reference (u : Stage E.1.A (EmbeddingReturn E.1) S)
    (measured : Set S.Pick) (v : S.Pick → Jump ☆q.X) where
  [finite : Finite (Ix.E ☆q.n)]
  family : EstimateFamily ☆q.n
  [axes : Finite (Ax family)]
  detector : InternalDetector ☆q.X family
  gauge : Gauge q.Y
  labels : SeedCategory.Labels q.n
  regauged : ☆(family = regauge q.Y gauge labels)
  same : ☆(HEq detector (regaugeData q.w gauge labels))
  lift : PairLift u measured family q.Y q.mark q.active q.idle
  picked : lift.pick = detector.give ∘ v
  cost : lift.cost = q.selected.cost
  axis : q.Y.ι ≃ Ax family
  named (j : q.Y.ι) : ☆(HEq ⬡(axis j) j)
  first : lift.a = GeometricDetection.ray family (axis q.axis) (q.chain.restrict u.ψ q.slope)
  second : lift.b = GeometricDetection.ray family (axis q.axis) (q.chain.restrict u.ψ 0)

/-- Supply the displaced chart without changing the reference lifts. -/
def Reference.data {q : PairRequest B E} {u : Stage E.1.A (EmbeddingReturn E.1) S}
    {measured : Set S.Pick} {v : S.Pick → Jump ☆q.X} (r : q.Reference u measured v)
    {Ctr : Type*} {pk : Ctr → S.Pick} {L : Ctr → Type*} (t : letI := r.finite; PairChart r.lift pk L) :
    q.Data u measured pk L where
  i := ☆q.n
  finite := r.finite
  family := r.family
  lift := r.lift
  chart := t
  bound := r.cost.le

end

/-- One finite test on the final desk gives the reference pair. The jumps
are the prescribed restrictions of the terminal returns. Only the measured
picks need the low jump bound. The ordered equivalences from
#4141 are chosen for the very regauging used by the detector. -/
theorem of_stage [HodgeMetric.Rules]
    (orders : ∀ᵂ M, ∀ {X : EstimateFamily ☆q.n} (g : Gauge q.Y)
      (e : SeedCategory.Labels q.n), ☆(X = regauge q.Y g e) →
      ∃ (b : q.n.α ≃ Ix.E ☆q.n) (u : q.Y.ι ≃ Ax X), Coordinates q.n b ∧
        (∀ a : q.n, ☆(HEq ⬡(b a) a)) ∧ (∀ i : q.Y.ι, ☆(HEq ⬡(u i) i))) :
    ∃ U : Set E.1.A, U.Finite ∧
      ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [BandRules M] [IndexWorld M]
        {S : Transport.Scale} (u : Stage E.1.A (EmbeddingReturn E.1) S)
        (measured : Set S.Pick) {s : Head ☆q.X} {v : S.Pick → Jump ☆q.X}, Availability.Stage S ☆q.X s v →
        (∀ p, ☆((q.chain.back ⬡(u.mark p)).pass q.f = ⬡(v p))) →
        (∀ p ∈ measured, LowJump ☆q.X S.k (v p)) →
        ∀ p, (∀ a ∈ U, S.twist p (u.ψ a) = ☆(E.1.eval (⬡(u.mark p)).y a)) →
        Nonempty (q.Reference u measured v) := by
  obtain ⟨good, adapt, unit, ⟨b, sharp⟩, m, packets⟩ := q.selected.witnesses
  obtain ⟨c⟩ := Formula.nonempty (Detector.actualGauge (w := q.w) (f := q.f) adapt unit)
  unfold PacketsOn at packets
  refine ⟨q.chain.extend '' c.tests q.slope 0, (c.finite_tests _ _).image _, ?_⟩
  have ground (a : q.D.1.A) :
      ∀ᵂ M, ∀ y : ★(EmbeddingReturn E.1),
        ☆(q.D.1.eval (⬡(✧(q.chain.back ⬡y))).y a) = ☆(E.1.eval (⬡y).y (q.chain.extend a)) := by
    eventually M =>
    intro y
    transfer +merge
    exact q.chain.back_apply y a
  have read := (Filter.eventually_all_finite (c.finite_tests q.slope 0)).mpr fun a _ => ground a
  have chart := c.packet_chart (fun z => basis_evaluate z) q.slope 0
  eventually M =>
  intro _ _ _ _ S u measured s v st hv low p at_p
  have small := ‡(limitedSize_fixed q.X good)
  have := ‡finite_index small
  choose v₀ hv₀ using ‡exists_tempo st.place
  let ctx : JumpContext S ☆q.X := ⟨s, v, v₀, st, hv₀⟩
  obtain ⟨t, tg, -⟩ := ‡common_tests ctx small (by transfer; exact good)
  change TangentStage S ☆q.X s v t at tg
  obtain ⟨g, e, Y, w, hY, hw, sb, _⟩ := ‡packets s
  obtain ⟨fn, fax⟩ := ‡InternalDetector.rank sb
  have sealH := ‡InternalDetector.inverseClosedWorld
  have legal := ‡InternalDetector.frameDescentWorld
  have cy := ‡InternalDetector.cert sealH sb tg
  have cr := ‡costCriterion
  obtain ⟨r⟩ := ‡InternalDetector.compatibleFrame cr legal sealH sb tg
  obtain ⟨b₀, a₀, ordered, named, axes⟩ := ‡orders g e hY
  have hit (i) : ☆(HEq ⬡(w.give (v i)) (q.mark ⬡(u.mark i))) := by
    have at_i := hv i
    unfold InternalDetector.give mark
    transfer +merge [hY, hw, at_i]
    subst hY
    obtain rfl := eq_of_heq hw
    rw [at_i]
    rfl
  let ψ := q.chain.restrict u.ψ
  let y : ★(EmbeddingReturn q.D.1) := ✧(q.chain.back ⬡(u.mark p))
  have hy : ☆(HEq ⬡((w.give ∘ v) p) (q.w.give ((⬡y).pass q.f))) := by
    have hh := hit p
    unfold mark at hh
    dsimp only [Function.comp_apply, y]
    transfer +merge [hh]
    exact hh
  obtain ⟨chart₀⟩ := ‡chart r cy p y ψ a₀ b₀ g e hY hy axes named fun a ha => by
    unfold ψ
    rw [q.chain.restrict_apply, at_p _ (Set.mem_image_of_mem _ ha)]
    exact (‡read a ha (u.mark p)).symm
  have flags := ‡c.packet_flags r cy ψ b₀ a₀ chart₀ (transport_index b₀) q.axis
  obtain ⟨left, eq1⟩ := flags q.slope
  obtain ⟨right, eq2⟩ := flags 0
  refine ⟨⟨Y, w, g, e, hY, hw,
    ⟨b₀, ordered, w.give ∘ v, ?_, w.pass s, q.selected.cost, cy,
      ‡(Detector.sharp_regauge sharp) Y g e hY,
      fun i hi => ‡InternalDetector.low sb tg.stage.good (v i) (low i hi),
      _, _, _, _, left, right, ?_, ?_⟩, rfl, rfl, a₀, axes, rfl, rfl⟩⟩
  · intro i
    dsimp only [Function.comp_apply]
    have at_i := hv i
    unfold InternalDetector.give mark
    transfer +merge [hY, hw, at_i]
    subst hY
    obtain rfl := eq_of_heq hw
    rw [at_i]
    rfl
  · unfold active
    rw [q.ray.active_face adapt unit c]
    exact eq1
  · unfold idle
    rw [Detector.idle_face adapt unit c q.axis]
    exact eq2

end PairRequest
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
