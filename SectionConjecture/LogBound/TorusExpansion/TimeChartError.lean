import SectionConjecture.LogBound.TorusExpansion.AnalyticArcTail
import SectionConjecture.LogBound.LocalSplitting.ReceiverArcLipschitz

/-!
# Time-only chart reading compared with the ordinary analytic inverse

The designated slots and powered time are those of the division comparison.
Only the fixed upper bound for the additional ordinary control is needed.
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

private theorem time_room (Z : Type) [Fintype Z] {K : ℝ} (hK : 0 ≤ K) (B : ℝ) :
    exp (-arcDepth B (chartDepth Z K 1)) ≤ exp (-1) * exp (-B) := by
  have hg := geo_nonneg (fun _ : Z => 1) (h := fun _ => 1) (fun _ => one_pos)
  have hn : 1 ≤ chartDepth Z K 1 := by unfold chartDepth; linarith only [hg, hK]
  rw [← Real.exp_add, Real.exp_le_exp, arcDepth]
  linarith only [hn, le_max_left (chartDepth Z K 1) 0,
    Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]

private theorem eventual_inverse_error (Z : Type) [Fintype Z] (K : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ h : ℝ in atTop,
      exp (-((C + 1) * h)) < exp (-chartDepth Z K 1) ∧
      inverseRate Z K * exp (-((C + 1) * h)) ≤ exp (-(C * h)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_gt_atTop (chartDepth Z K 1),
    eventually_ge_atTop (inverseRate Z K)] with h hh hd hr
  constructor
  · rw [Real.exp_lt_exp, neg_lt_neg_iff]
    linarith only [hd, mul_nonneg hC hh]
  · have hu : inverseRate Z K ≤ exp h := by linarith only [hr, Real.add_one_le_exp h]
    refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact (congrArg exp (by ring : h + -((C + 1) * h) = -(C * h))).le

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
theorem eventual_time_read (A : OnTower Q.ground hv hw z ν a) (c : ℕ) (K₀ : ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ h : ℝ in atTop, ∀ {s : l.Multiple} {d : LocalData W z I s}
      (Y : Interpolation A c d) (α : Q.ground.F →+* ℂ) (n : ℕ)
      {J L : Type} [Fintype J] [Fintype L] {b : Axes L}
      {E : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E)
      (eJ : J → ℕ+) (e : L → ℕ+) (t : J) (err : ν.J ↪ J) (_ : t ∉ Set.range err)
      (δ : ν.J → L) (hd : ∀ i, δ i ∈ b.free)
      (ι : qbar →+* ℂ) (χ : qbar →+* qbar), (ι.comp χ).comp Q.ground.φ = α →
      ∀ (z₀ : J ⊕ L → ℂ), (∀ j, j ≠ Sum.inl t → z₀ j = 0) →
      ‖z₀ (.inl t)‖ ^ (eJ t : ℕ) ≤
        exp (-arcDepth (complexRate Q A c) (chartDepth (ν.J ⊕ ν.J) K₀ 1)) →
      ∀ {R₀ T₀ : Type} [CommRing R₀] [Algebra (MvPolynomial (ν.J ⊕ ν.J) k) R₀]
        {q : R₀ →+* qbar} (f : Lift k q (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)))
        {entry : T₀ → R₀} (D : Control f.map entry), D.slope (Emb.ofCompleted none ι) ≤ K₀ →
      ∀ j : T₀,
      let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun i => .inl (.inl (ν.index i))
      let F := (Axes.arc Q.rule (RationalRows.weight Complexity.lie) c A.expansion.chart
        (Y.targets n) E eJ e t err ⌊h ^ 2⌋₊ slot δ hE hd).transport χ
      let target := value (displacement α (Y.arc n)) (fun _ => z₀ (.inl t) ^ (eJ t : ℕ)) ∘ slot
      ‖eval ι z₀ (f.read F (entry j)) -
        eval ι (Sum.elim target 0) (f.series (entry j))‖ ≤ exp (-(C * h)) := by
  filter_upwards [eventual_graph_tail A c (C + 1),
    eventual_inverse_error (ν.J ⊕ ν.J) K₀ hC] with h tail small
  intro s d Y α n J L _ _ b E hE eJ e t err hr δ hd ι χ hι z₀ clear ht
    R₀ T₀ _ _ q f entry D hK j slot F target
  have h₀ : 0 ≤ K₀ := (D.slope.nonneg _).trans hK
  have ht' : ‖z₀ (.inl t) ^ (eJ t : ℕ)‖ ≤ exp (-1) * complexRadius Q A c := by
    rw [norm_pow]
    exact ht.trans (time_room _ h₀ _)
  have hlt := ht'.trans_lt (mul_lt_of_lt_one_left
    (complexRadius_pos Q A c) (Real.exp_lt_one_iff.mpr (by norm_num)))
  refine (Control.time_arc_dist Q.rule (RationalRows.weight Complexity.lie) c
    A.expansion.chart (Y.targets n) E hE eJ e t err ⌊h ^ 2⌋₊ slot δ hd f D ι χ hK
    A.growth_nonneg z₀ clear hr ht (Real.exp_pos _).le small.1 target ?_ j).trans small.2
  intro i
  have eq := Y.corrected_sub_value α n (slot i) (Sum.elim eJ e) (.inl t) (.inl (err i))
    ⌊h ^ 2⌋₊ (ι.comp χ) hι z₀ hlt
  dsimp only [Sum.elim_inl] at eq
  have hz : z₀ (.inl (err i)) = 0 := clear _ (fun he => hr ⟨i, Sum.inl.inj he⟩)
  unfold target
  rw [Function.comp_apply, eq, hz, zero_pow (eJ (err i)).ne_zero, zero_sub, norm_neg]
  exact tail Y α n (slot i) ht'

end Interpolation
end SectionConjecture.LogBound.TorusExpansion
