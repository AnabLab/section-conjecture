import SectionConjecture.LogBound.TorusExpansion.TimeChartError
import SectionConjecture.LogBound.TorusExpansion.SampleTime
import SectionConjecture.LogBound.PointEndpoint.EndpointArchRead

/-!
# The perturbed arc read on the ordinary analytic inverse

First erase the deep slots, keeping the actual time root with its angle.
Then replace the truncated graph at that time by the analytic graph.
Both estimates hold for the same entry and for arbitrary held values.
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

open MarkedCharts HodgeBounds

private theorem two_endpoint_errors {h C : ℝ} (hh : 1 ≤ h) {u v w : ℂ}
    (a : ‖u - v‖ ≤ exp (-((C + 1) * h))) (b : ‖v - w‖ ≤ exp (-((C + 1) * h))) :
    ‖u - w‖ ≤ exp (-(C * h)) := by
  refine (norm_sub_le_norm_sub_add_norm_sub u v w).trans ((add_le_add a b).trans ?_)
  rw [← two_mul]
  have he : 2 ≤ exp h := by linarith only [hh, Real.add_one_le_exp h]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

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
theorem eventual_arc_endpoint (A : OnTower Q.ground hv hw z ν a) (c : ℕ) (K₀ : ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ h : ℝ in atTop, ∀ {s : l.Multiple} {d : LocalData W z I s}
      (Y : Interpolation A c d) (α : Q.ground.F →+* ℂ) (n : ℕ)
      {J L : Type} [Fintype J] [Fintype L] {b : Axes L}
      {E : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E)
      (eJ : J → ℕ+) (e : L → ℕ+) (t : J) (err : ν.J ↪ J) (hdisj : t ∉ Set.range err)
      (δ : ν.J → L) (hd : ∀ i, δ i ∈ b.free)
      (ι : qbar →+* ℂ) (χ : qbar →+* qbar), (ι.comp χ).comp Q.ground.φ = α →
      ∀ (weight : J ⊕ L → ℝ) (θ : J ⊕ L → Circle) (σ₀ κ₀ : ℂ),
      arcDepth (complexRate Q A c) (chartDepth (ν.J ⊕ ν.J) K₀ 1) ≤ weight (.inl t) →
      ∀ {R₀ T₀ : Type} [CommRing R₀] [Algebra (MvPolynomial (ν.J ⊕ ν.J) k) R₀]
        {q : R₀ →+* qbar} (f : Lift k q (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)))
        (entry : T₀ → R₀) (D : Control f.map entry), D.slope (Emb.ofCompleted none ι) ≤ K₀ →
      let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun i => .inl (.inl (ν.index i))
      let F := (Axes.arc Q.rule (RationalRows.weight Complexity.lie) c A.expansion.chart
        (Y.targets n) E eJ e t err ⌊h ^ 2⌋₊ slot δ hE hd).transport χ
      ∀ {F₀ : Type} [Field F₀] {φ : F₀ →+* qbar} {N : ℕ}
        (chart : PointEndpoint.Chart T₀ φ F.subst N), (∀ j, chart.f j = f.series (entry j)) →
      ∀ {S M : ℝ}, (∀ j, complexRate Q A c +
        (PointEndpoint.Chart.liftSlope f entry D ι N j + Real.log ((⌊h ^ 2⌋₊ : ℝ) + 2)) ≤ S) →
      0 < (C + 1) * h + M → S < weight (.inl t) →
      (∀ i, (C + 1) * h + M + S ≤ weight (.inl (err i))) →
      (∀ i, (C + 1) * h + M + S ≤ weight (.inr (δ i))) →
      ∀ j, ‖ι (q (entry j))‖ ≤ exp M →
      let sample := tint (Sum.elim eJ e) weight θ
      let target := value (displacement α (Y.arc n)) (fun _ => sample (.inl t) ^ (eJ t : ℕ)) ∘ slot
      ‖eval ι (holdSample (b.right J) σ₀ κ₀ sample) (f.read F (entry j)) -
        eval ι (Sum.elim target 0) (f.series (entry j))‖ ≤ exp (-(C * h)) := by
  filter_upwards [eventually_ge_atTop 1,
    eventual_time_read A c K₀ (C := C + 1) (by positivity)] with h hh time
  intro s d Y α n J L _ _ b E hE eJ e t err hdisj δ hd ι χ agree weight θ σ₀ κ₀
    deep R₀ T₀ _ _ q f entry D hK slot F F₀ _ φ N chart hf S M slope pos ht hr hδ j hx sample target
  let z₀ : J ⊕ L → ℂ := fun i => if i = Sum.inl t then sample (.inl t) else 0
  have same : z₀ (.inl t) = sample (.inl t) := if_pos rfl
  have clear (i) (hi : i ≠ Sum.inl t) : z₀ i = 0 := if_neg hi
  have small : ‖z₀ (.inl t)‖ ^ (eJ t : ℕ) ≤
      exp (-arcDepth (complexRate Q A c) (chartDepth (ν.J ⊕ ν.J) K₀ 1)) := by
    rw [same, ← norm_pow]
    exact (norm_tint_time (Sum.elim eJ e) weight θ (.inl t)).le.trans
      (Real.exp_le_exp.mpr (neg_le_neg deep))
  have tail := time Y α n hE eJ e t err hdisj δ hd ι χ agree z₀ clear small f D hK j
  change ‖eval ι z₀ (f.read F (entry j)) - eval ι (Sum.elim
    (value (displacement α (Y.arc n)) (fun _ => z₀ (.inl t) ^ (eJ t : ℕ)) ∘ slot) 0)
    (f.series (entry j))‖ ≤ exp (-((C + 1) * h)) at tail
  rw [same] at tail
  refine two_endpoint_errors hh ?_ tail
  exact PointEndpoint.Chart.transported_arc_read_le (C := (C + 1) * h) (M := M)
    f entry D ι χ chart hf A.growth_nonneg slope weight θ σ₀ κ₀ pos ht hr hδ j hx z₀ same clear

end Interpolation
end SectionConjecture.LogBound.TorusExpansion
