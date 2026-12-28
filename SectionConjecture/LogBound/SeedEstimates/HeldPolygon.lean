import SectionConjecture.LogBound.SeedEstimates.PhysicalTail
import SectionConjecture.LogBound.TraceCharts.ReceiverPolygonLift

/-!
# Reading the marked desk on the receiver polygon

Over each base polygon every lift with the specified initial sheet
has the same reading at the midpoint. Restricting that lift gives the
short comparison with the final mark. Both facts can be kept with
the tape through the choice of the Hodge rank.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV Vertical TorusCharts PeriodFlags Division
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.RankCircuits.EC

open VolumeComparison Puiseux Arith HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates Specialize TraceCharts
open Real (exp)
open scoped Classical

/-- A reading on the entire desk, together with the short path
from that reading to the mark used by the tape. -/
def Held {K : IntermediateField ℚ ℂ} {D₀ : Desk K} {h d R : ℕ}
    {H : FlagData K h} {t : FrameData H d R}
    (c : JetChart t D₀) (V : Set D₀.Mark) (r x : ℝ) (ρ : D₀.A → ℂ)
    (m : C(unitInterval, D₀.Mark)) : Prop :=
  (∀ a, D₀.eval (m receiverHalf) a = ρ a) ∧
  ∃ leg : C(unitInterval, D₀.Mark), leg 0 = m receiverHalf ∧ leg 1 = m 1 ∧
    (∀ w, leg w ∈ V) ∧ (∀ w, ‖c.ordinarySlots (leg w) - c.ordinarySlots (leg 0)‖ < r) ∧
    ‖c.ordinarySlots (leg 1) - c.ordinarySlots (leg 0)‖ ≤ exp (-x)

/-- The table can use a smaller depth than the physical error estimate,
and the registered window can include the reference mark. -/
theorem Held.mono {K : IntermediateField ℚ ℂ} {D₀ : Desk K} {h d R : ℕ}
    {H : FlagData K h} {t : FrameData H d R} {c : JetChart t D₀}
    {V W : Set D₀.Mark} {r x y : ℝ} {ρ : D₀.A → ℂ} {m : C(unitInterval, D₀.Mark)}
    (p : c.Held V r x ρ m) (sub : V ⊆ W) (le : y ≤ x) : c.Held W r y ρ m := by
  obtain ⟨read, leg, start, last, inside, small, paid⟩ := p
  exact ⟨read, leg, start, last, fun w => sub (inside w), small,
    paid.trans (Real.exp_le_exp.mpr (neg_le_neg le))⟩

attribute [local instance] JetChart.atCentreAlgebra

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {O : OriginChart G} {n : ℕ} {W : Vertical.Universal G n}
    {s : W.family.Normalized O} {U : ScalarOpen W.family} {T : W.family.B k}
    (a : U.At T) {K : IntermediateField ℚ ℂ} {D₀ : Desk K} {h d R : ℕ}
    (dim : h = n + (Vertical.model G).dim)
    {H : FlagData K h} {t : FrameData H d R} (c : JetChart t D₀)
    (M : (U.atCentre a).Pullback s) {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    (ι : D₀.A →+* A)
    (entry_eq : ∀ j, ι (c.entry (.inl j)) =
      algebraMap (Localization.Away U.h) A ((U.atCentre a).y (finCongr dim j)).val)

include entry_eq

local notation "Pt" => Sol (algebraMap ℤ ℂ)

variable [Algebra.Etale (Localization.Away M.d) (M.Cover A)]
    {k₁ R₁ I Z J T₁ : Type} [CommRing k₁] [CommRing R₁] [Algebra (MvPolynomial I k₁) R₁]
    [Fintype Z] [Fintype J] {q₀ : R₁ →+* qbar} {η : I → Option Z}
    (l : Receiver.Lift k₁ q₀ η) {entry : T₁ → R₁}
    (ctl : Receiver.Control l.map entry) (τ : qbar →+* ℂ)
    {axes : Axes J} {K₁ : IntermediateField ℚ qbar} (u : Axes.Inputs axes K₁ Z)

set_option maxHeartbeats 400000 in
/-- Take the inverse on both portions of the path. The registered open
uses the first estimate. Only the second enters the frame bound. -/
theorem held_polygon [iS : Algebra ℤ (Localization.Away M.d)]
    {B : ℝ} (hB : ctl.slope (Emb.ofCompleted none τ) ≤ B)
    {w : J → ℂ} (hw : Within (Emb.ofCompleted none τ) w u (chartDepth Z B 1))
    {ε δ : ℝ} (he : 0 ≤ ε) (hed : ε ≤ δ) (hd : δ < exp (-chartDepth Z B 1))
    (hx : ∀ j, ‖eval τ w (u.val j)‖ ≤ δ) (y : Z → ℂ)
    (hy : ∀ j, ‖eval τ w (u.val j) - y j‖ ≤ ε)
    (incl : (M.Cover A) →+* R₁) {o : (M.Cover A) →+* ℂ} (origin : (τ.comp q₀).comp incl = o)
    (F : Finset (Localization.Away M.d))
    (hits : ∀ b ∈ F, ∃ j,
      entry j = incl (algebraMap (Localization.Away M.d) (M.Cover A) b))
    (slots : ∀ i, ∃ j,
      entry j = incl (algebraMap (Localization.Away M.d) (M.Cover A) ((M.values.reindex (finCongr dim)).coord i).val))
    {W₀ : Set (Pt (Localization.Away M.d))}
    (near : ∀ z : Pt (Localization.Away M.d), (∀ b ∈ F,
      dist (z b) (o (algebraMap (Localization.Away M.d) (M.Cover A) b)) ≤ 2 * inverseRate Z B * δ) → z ∈ W₀)
    (V : Set D₀.Mark) {r x : ℝ} (hr : 0 < r)
    (room : inverseRate Z B * ε < r) (paid : inverseRate Z B * ε ≤ exp (-x)) :
    ∃ g : C(unitInterval, W₀), (g 0).val.toRingHom = o.comp (algebraMap (Localization.Away M.d) (M.Cover A)) ∧
      (∀ v i, dist ((g v).val ((M.values.reindex (finCongr dim)).coord i).val)
          (o (algebraMap (Localization.Away M.d) (M.Cover A) ((M.values.reindex (finCongr dim)).coord i).val)) ≤
        2 * inverseRate Z B * δ) ∧
      (∀ b, (g 1).val b = eval τ y (l.series (incl (algebraMap (Localization.Away M.d) (M.Cover A) b)))) ∧
      ∀ (m : C(unitInterval, D₀.Mark)) (q : unitInterval → (M.Cover A) →+* ℂ),
        (∀ b, Continuous fun v => q v b) → q 0 = o →
        (∀ v, (q v).comp (algebraMap (Localization.Away M.d) (M.Cover A)) = (g v).val.toRingHom) →
        (∀ v, D₀.eval (m v) = (q v).comp ((M.fromSpread A).comp ι)) →
        (∀ v, m v ∈ V) →
        c.Held V r x (fun b => eval τ w (l.read u (incl (M.fromSpread A (ι b))))) m := by
  obtain rfl : Ring.toIntAlgebra (Localization.Away M.d) = iS := Subsingleton.elim _ _
  letI : Algebra ℤ (Localization.Away M.d) := Ring.toIntAlgebra _
  obtain ⟨g, χ, _, _, start, _, _, last, whole, tail, compare⟩ :=
    receiver_polygon_lift l ctl τ u hB hw he hed hd hx y hy incl origin F hits near
  refine ⟨g, start, ?_, last, ?_⟩
  · intro v i
    obtain ⟨j, hj⟩ := slots i
    exact whole v _ j hj
  intro m q cq first above read inside
  obtain ⟨_, mid, _⟩ := compare q cq first above
  -- Use the base homomorphisms already specified by the projection equation.
  refine ⟨?_, physical_tail a dim c M ι entry_eq m q _ read above receiverHalf inside hr ?_ ?_⟩
  · intro b
    rw [read, RingHom.comp_apply, RingHom.comp_apply, mid]
  · intro v hv i
    obtain ⟨j, hj⟩ := slots i
    exact (tail v hv _ j hj).trans_lt room
  · intro i
    obtain ⟨j, hj⟩ := slots i
    exact (tail 1 le_top _ j hj).trans paid

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
