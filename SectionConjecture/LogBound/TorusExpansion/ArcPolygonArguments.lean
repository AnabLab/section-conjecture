import SectionConjecture.LogBound.LocalSplitting.ActualInputs
import SectionConjecture.LogBound.LocalSplitting.ReceiverArcLipschitz
import SectionConjecture.LogBound.TorusExpansion.AnalyticArcTail
import SectionConjecture.LogBound.TorusExpansion.SampleTime
import SectionConjecture.LogBound.TraceCharts.ArcInputs

/-!
# The two radii of the arc polygon

Bound the full held argument by its absolute majorant. For the second
segment compare the corrected slots to the analytic displacement at
the same powered time, keeping the independent perturbations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates
open OAI.NumberTheory.RankCircuits.EC InverseChart ComplexGraph
open VolumeComparison Puiseux LocalSplitting Receiver TraceCharts
open Real (exp)
open scoped Classical

attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]} {K : IntermediateField ℚ k}
  [Finite σ] [Finite ρ] [Finite τ] {R a : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {ν : Parameters l.T.origin u}

namespace Interpolation

set_option maxHeartbeats 400000 in
/-- The threshold precedes the choice of chart, radius, orders and
angles. The six conclusions are the argument tests of receiver_polygon. -/
theorem eventual_arc_polygon_arguments (A : OnTower Q.ground hv hw z ν a) (c : ℕ) (C : ℝ) :
    ∀ᶠ h : ℝ in atTop, ∀ {s : l.Multiple} {d : LocalData W z I s}
      (Y : Interpolation A c d) (α : Q.ground.F →+* ℂ) (n : ℕ)
      {J L : Type} [Fintype J] [Fintype L] {b : Axes L}
      {E : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E)
      (eJ : J → ℕ+) (e : L → ℕ+) (t : J) (err : ν.J ↪ J)
      (δ : ν.J → L) (hd : ∀ i, δ i ∈ b.free)
      (ι : qbar →+* ℂ) (χ : qbar →+* qbar), (ι.comp χ).comp Q.ground.φ = α →
      ∀ (weight : J ⊕ L → ℝ) (θ : J ⊕ L → Circle) (σ₀ κ₀ : ℂ) {M r : ℝ},
      1 ≤ r → chartDepth (ν.J ⊕ ν.J) M 1 < r → r ≤ C * h →
      arcDepth (complexRate Q A c) r ≤ weight (.inl t) →
      (∀ i, (C + 1) * h ≤ weight (.inl (err i))) →
      (∀ i, (C + 1) * h ≤ weight (.inr (δ i))) →
      let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun i => .inl (.inl (ν.index i))
      let F := (Axes.arc Q.rule (RationalRows.weight Complexity.lie) c A.expansion.chart
        (Y.targets n) E eJ e t err ⌊h ^ 2⌋₊ slot δ hE hd).transport χ
      let sample := tint (Sum.elim eJ e) weight θ
      let w := holdSample (b.right J) σ₀ κ₀ sample
      let target := value (displacement α (Y.arc n)) (fun _ => sample (.inl t) ^ (eJ t : ℕ)) ∘ slot
      Within (Emb.ofCompleted none ι) w F (chartDepth (ν.J ⊕ ν.J) M 1) ∧
      0 ≤ exp (-(C * h)) ∧ exp (-(C * h)) ≤ exp (-r) ∧
      exp (-r) < exp (-chartDepth (ν.J ⊕ ν.J) M 1) ∧
      (∀ j, ‖eval ι w (F.val j)‖ ≤ exp (-r)) ∧
      ∀ j, ‖eval ι w (F.val j) - Sum.elim target 0 j‖ ≤ exp (-(C * h)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (complexRate Q A c + Real.log 4),
    eventual_corrected_error A c (C + 1)] with h hh room error
  intro s d Y α n J L _ _ b E hE eJ e t err δ hd ι χ agree weight θ σ₀ κ₀ M r
    hr deep le ht he hδ slot F sample w target
  have wide : arcDepth (complexRate Q A c) r ≤ (C + 1) * h := by
    rw [arcDepth, max_eq_left (zero_le_one.trans hr)]
    linarith only [room, le]
  have inside : Within (Emb.ofCompleted none ι) w F r := by
    have hw := arc_within_tint Q.rule (RationalRows.weight Complexity.lie) c
      A.expansion.chart (Y.targets n) E hE eJ e t err ⌊h ^ 2⌋₊ slot δ hd A.growth_nonneg
      (ι.comp χ) r weight θ ht (fun i => wide.trans (he i)) (fun i => wide.trans (hδ i))
      σ₀ κ₀ (s := 1) (by simp)
    rw [one_smul] at hw
    exact Within.transport_arch ι χ hw
  refine ⟨inside.lower deep.le, (Real.exp_pos _).le, Real.exp_le_exp.mpr (neg_le_neg le),
    Real.exp_lt_exp.mpr (neg_lt_neg deep), within_norm ι inside, ?_⟩
  have power (j) (hj : j ∈ (b.right J).free) :
      ‖w j ^ ((Sum.elim eJ e j : ℕ+) : ℕ)‖ = exp (-(weight j)) := by
    rw [show w j = sample j from holdSample_free _ _ _ _ _ hj]
    exact norm_tint_time (Sum.elim eJ e) weight θ j
  have small : ‖w (.inl t) ^ (eJ t : ℕ)‖ ≤ exp (-1) * complexRadius Q A c := by
    refine (power _ (b.inl_free t)).le.trans ?_
    rw [complexRadius, ← Real.exp_add, Real.exp_le_exp]
    unfold arcDepth at ht
    linarith only [ht, hr, le_max_left r 0, Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have pay : 2 * exp (-((C + 1) * h)) ≤ exp (-(C * h)) := by
    have h₂ : 2 ≤ exp h := by linarith only [hh, Real.add_one_le_exp h]
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    exact congrArg exp (by ring)
  rintro (i | i)
  · have bound := error Y α n (slot i) (Sum.elim eJ e) (.inl t) (.inl (err i))
      (ι.comp χ) agree w small ((power _ (b.inl_free (err i))).le.trans
        (Real.exp_le_exp.mpr (neg_le_neg (he i))))
    dsimp only [Sum.elim_inl] at bound
    rw [show w (.inl t) = sample (.inl t) from holdSample_free _ _ _ _ _ (b.inl_free t)] at bound
    exact bound.trans pay
  · change ‖eval (ι.comp χ) w (Axes.power (Sum.elim eJ e) (.inr (δ i))) - 0‖ ≤ _
    rw [sub_zero]
    obtain ⟨ha, hm⟩ := power_norm (ι.comp χ) w (Sum.elim eJ e) (.inr (δ i))
    refine (norm_tsum_le_tsum_norm ha.summable).trans (hm.le.trans ?_)
    rw [← norm_pow, power _ (b.inr_free _ (hd i)), Real.exp_le_exp, neg_le_neg_iff]
    linarith only [hδ i, hh]

end Interpolation
end SectionConjecture.LogBound.TorusExpansion
