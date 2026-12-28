import SectionConjecture.LogBound.TorusExpansion.ArcPolygonArguments
import SectionConjecture.LogBound.TorusExpansion.PolygonBudget

/-!
# Arc polygon estimates on the issued belt

Choose one outer radius before the interpolation and the mesh.
The actual time, error slots and shared perturbations are those of
the issued belt. The final segment pays its moving depth plus one
mesh unit, while the whole path stays in the prescribed discs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates
open OAI.NumberTheory.RankCircuits.EC InverseChart ComplexGraph
open VolumeComparison Puiseux LocalSplitting Receiver TraceCharts PriceChange.RoleSlots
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
/-- Evaluate the two polygon arguments and pay for the inverse at the
same held sample, uniformly in the place, level, orders and phases. -/
theorem eventually_belt_polygon_arguments (A : OnTower Q.ground hv hw z ν a) (c : ℕ)
    (B₀ : ℝ) (band : Scales.Band) {charge M tol radius : ℝ}
    (hc : 0 < charge) (hM : 0 ≤ M) (ht : 0 < tol) (hr : 0 < radius)
    {T₀ : Type} [Finite T₀] {rad : T₀ → ℝ} (pos : ∀ i, 0 < rad i) :
    ∃ r : ℝ, ∀ᶠ κ : ℝ in atTop,
    ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
      (α : Q.ground.F →+* ℂ) (n : ℕ) {a₁ s₁ : ℝ}, band.admits a₁ s₁ →
    ∀ {Δ : Type} [Fintype Δ] {o₁ n₁ r₁ : ℕ} (belt : BeltAxes Δ o₁ n₁ r₁ a₁ charge)
      (idx : Slots σ ρ P.a ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      belt.dep.Sm.val ≤ M * κ → M + 4 ≤ belt.dep.delta.val → M + 4 ≤ belt.dep.error.val →
    ∀ (ι : qbar →+* ℂ) (χ : qbar →+* qbar), (ι.comp χ).comp Q.ground.φ = α →
    ∀ {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀),
    let j₀ : ν.J ↪ Δ := (⟨ν.index, ν.injective⟩ : ν.J ↪ σ).trans
      (Function.Embedding.inl.trans idx)
    let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun i => .inl (.inl (ν.index i))
    let F := (Axes.arc (d := axes (Δ := Δ)) Q.rule (RationalRows.weight Complexity.lie)
      c A.expansion.chart (Y.targets n) E₀ belt.ord.extra belt.ord.common none
      (j₀.trans Function.Embedding.some) ⌊κ ^ 2⌋₊ slot (fun i => perturb (j₀ i)) hE
      (fun i => perturb_free (j₀ i))).transport χ
    let e := belt.ord.arc (Δ := Δ)
    let weight := belt.dep.arc (Δ := Δ) κ s₁
    let sample := tint e weight ξ
    let w := holdSample (axes.right (Option Δ)) σ₀ κ₀ sample
    let θ : Unit → ℂ := fun _ => sample time ^ (e time : ℕ)
    let y := Sum.elim (value (displacement α (Y.arc n)) θ ∘ slot) (0 : ν.J → ℂ)
    let ε := exp (-((M + 2) * κ))
    let δ := exp (-r)
    let x := belt.dep.Sm.val + κ
    Within (Emb.ofCompleted none ι) w F (chartDepth (ν.J ⊕ ν.J) B₀ 1) ∧
      0 ≤ ε ∧ ε ≤ δ ∧ δ < exp (-chartDepth (ν.J ⊕ ν.J) B₀ 1) ∧
      (∀ j, ‖eval ι w (F.val j)‖ ≤ δ) ∧ (∀ j, ‖eval ι w (F.val j) - y j‖ ≤ ε) ∧
      inverseRate (ν.J ⊕ ν.J) B₀ * ε < radius ∧
      inverseRate (ν.J ⊕ ν.J) B₀ * ε ≤ exp (-x) ∧
      2 * inverseRate (ν.J ⊕ ν.J) B₀ * δ < tol ∧
      (∀ i, 2 * inverseRate (ν.J ⊕ ν.J) B₀ * δ < rad i) ∧
      exp (-x) < radius ∧ exp (-x) < tol / 2 ∧ charge * κ ^ a₁ ≤ weight time := by
  obtain ⟨r, one, depth, inside, disc, budget⟩ :=
    eventually_polygon_budget (ν.J ⊕ ν.J) B₀ (complexRate Q A c) band hc hM ht hr pos
  refine ⟨r, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), budget,
    eventual_arc_polygon_arguments A c (M + 2)] with κ hk fit arguments
  intro s d Y α n a₁ s₁ adm Δ _ o₁ n₁ r₁ belt idx ξ σ₀ κ₀ cap hδ he ι χ agree E₀ hE
    j₀ slot F e weight sample w θ y ε δ x
  obtain ⟨le, large, errors, perturbations, paid, small, tiny⟩ := fit adm belt cap hδ he
  rw [div_mul_cancel₀ _ hk.ne'] at paid small tiny
  obtain ⟨hw, hε, hed, hd, hx, hy⟩ :=
    arguments (J := Option Δ) (L := Common Δ) (b := axes (Δ := Δ)) Y α n hE
      belt.ord.extra belt.ord.common none (j₀.trans Function.Embedding.some)
      (fun i => perturb (j₀ i)) (fun i => perturb_free (j₀ i)) ι χ agree weight ξ σ₀ κ₀
      one depth le large (fun i => errors (j₀ i)) (fun i => perturbations (j₀ i))
  refine ⟨hw, hε, hed, hd, hx, hy, paid.trans_lt small, paid, inside, disc, small, tiny, ?_⟩
  change charge * κ ^ a₁ ≤ belt.dep.time.val * κ ^ belt.dep.a
  rw [belt.time, belt.exponent]

end Interpolation
end SectionConjecture.LogBound.TorusExpansion
