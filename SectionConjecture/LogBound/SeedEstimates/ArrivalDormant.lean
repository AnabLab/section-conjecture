import SectionConjecture.LogBound.SeedEstimates.IssuedSector
import SectionConjecture.LogBound.SeedEstimates.GeometricLeaves

/-!
# The dormant comparison at one selected return

Use the displaced comparison at the centre, the variation from
the centre to the sampled point, and finally the active estimate
after the same spin. The exponent may decrease at the first step.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport OrdinaryTree MatrixApprox
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

variable [Tangent.Current]

section
variable [M : World] [Arith M] [BandRules M] {k β : ★ℝ} {b : ★Arena} {d : ℕ}
    {I : Type} [Fintype I] [DecidableEq I]

omit [Tangent.Current] in
/-- The comparison at the centre need only hold with some positive exponent. -/
theorem dormant_from_centre (o : OrientationData k β b d)
    {g : GL I (★ℂ)} (spin : Both (Poly k) g)
    {R D F H : ModuleFlag (★ℂ) I} {ε : ℝ} (pos : 0 < ε)
    (atCentre : NearFlags (vague k β ε) R D)
    (variation : NearFlags (vague k β 1) F D)
    (active : NearFlags (sharp k (d + 3)) (push g.val F) H) :
    ∃ δ : ℝ, 0 < δ ∧ NearFlags (vague k β δ) (push g.val R) H := by
  have := o.giant
  have := o.giant'
  let δ := min ε 1
  have pd : 0 < δ := lt_min pos one_pos
  have sub : BoundLE (Poly k) (Subpower (swell k β)) := o.jump.lift
  have : MulTo (vague k β δ) (Poly k) (vague k β δ) := sub.mul_right
  have drop : BoundLE (vague k β δ) (Poly k) :=
    ((BoundLE.drop o.meter.gap.upper (neg_neg_of_pos pd)).trans sub.mist).trans Mist.cheaper
  have centre : BoundLE (vague k β ε) (vague k β δ) := .cost (neg_le_neg (min_le_left _ _))
  have disc : BoundLE (vague k β 1) (vague k β δ) := .cost (neg_le_neg (min_le_right _ _))
  have first := (atCentre.relax centre).trans (variation.symm.relax disc) drop
  exact ⟨δ, pd, (first.act spin).trans (active.relax ((active_le_circle o).trans disc)) drop⟩
end

universe z v
variable {R P : Type} [CommRing R]
  {n : FI} {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
  {Ctr : Type z} {L : Ctr → Type v}

local instance : HodgeMetric.Rules := HodgeMetric.rules

/-- The reference value is compared with the displaced value at zero
before the common rotation. Both analytic frames have this same value. -/
theorem PairChart.quiet :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {pk : Ctr → S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : PairChart r pk L) (c : Ctr) (_l : L c)
      {β : ★ℝ} (h : S.Phase β) {b : ★Arena} {d : ℕ} (_o : OrientationData S.k β b d),
      β ∈ Set.Icc S.b₀ S.b₁ →
      let data := LeafData.pair r t
      let ν := data.ν
      let g := ν.Y.spin (pk c) h.sector
      Both (Poly S.k) g →
      ∀ Y : ModuleFlag (★ℂ) ν.J,
      NearFlags (K := ★ℂ) (sharp S.k (d + 3)) (push g.val (data.flag c h.s)) Y →
      ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague S.k β ε)
        (push g.val (quiescent (ν.Y.H (pk c)))) Y := by
  eventually M =>
  intro _ _ _ S u i _ X pk measured r t c l β h b d o w data ν g spin Y active
  have := o.giant
  have := o.giant'
  have sub : BoundLE (Poly S.k) (Subpower (swell S.k β)) := o.jump.lift
  have : MulTo (vague S.k β 1) (Poly S.k) (vague S.k β 1) := sub.mul_right
  have cost : Holds (vague S.k β 1) h.s := by
    have c0 : Cost (swell S.k β) (-1) (S.rs β) := by
      rw [Scale.rs, RealAPI.exp_neg]
      exact Transport.Scale.Good.inv_price o.meter.gap.upper
    exact c0.of_le h.radius.le
  have wet := ((BoundLE.drop o.meter.gap.upper (by norm_num : (-1 : ℝ) < 0)).trans
    sub.mist) (ComplexAPI.cnorm_nonneg _) cost
  have variation : NearFlags (K := ★ℂ) (vague S.k β 1) (data.flag c h.s) (data.flag c 0) :=
    ((t.first c).view_near wet cost).tens ((t.second c).view_near wet cost).dual
      (BoundLE.nonpos (by norm_num))
  obtain ⟨ε, pos, near⟩ := t.dormant c l w
  refine dormant_from_centre o spin pos ?_ variation active
  obtain ⟨cast, read⟩ := ‡EstimateFamily.Cert.casts r.cert (pk c)
  dsimp only [ν, data, LeafData.pair, ComparisonFamily.tensor, ComparisonFamily.dual]
  erw [cast.read_tensor cast.dual, cast.read_dual, read, t.first_pin c l _ (wet_zero _),
    t.second_pin c l _ (wet_zero _), ‡EstimateFamily.visit_zero, ‡EstimateFamily.visit_zero]
  exact near.tens near.dual (BoundLE.nonpos (neg_nonpos.mpr pos.le))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
