import SectionConjecture.LogBound.TraceCharts.ArcInputs
import SectionConjecture.LogBound.TraceCharts.UniformArc

/-!
# The uniform arc path on the full disk

Trperiod 981–1013 and trmean 316–323. The ordinary error, time
and displacement coordinates read the actual tape. Fix the chart
depth before the truncation, windings, phase point and conjugation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV Filter Topology Metric Vertical Trace TraceRows InverseChart
open Counterexample.Coordinates Projection.Geometry
open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Radial Ground LocalSplitting Specialize
open scoped Classical

variable {k : Type} [Field k] {p₀ : ℕ} [Fact p₀.Prime] [Algebra k (PadicAlgCl p₀)]
  {G : AbVar k} {P₀ : Projector G p₀} [Algebra P₀.F ℂ] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  (D₀ : Perturbation P₀) (T : OriginChart (target P₀)) {σ : Type} {u : σ → T.R}
  (ν : Parameters T.origin u)

/-- One threshold at all extensions of the ground embedding. Each resulting disk and
the left inverse on it work simultaneously for all phases. -/
theorem uniform_arc_tape_path {C : Set (Space P₀.a)} (hC : C ∈ 𝓝 0) :
    ∃ R : ℝ, ∀ {J F V D A : Type} [Fintype J] [Field F] [Fintype D] [Fintype A]
      {φ : F →+* qbar} {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
      {a : ℕ} {H L : ℝ} (w : V → ℕ) (c : ℕ) (P : Ground.Chart φ V D a H L)
      (y : D → Small φ v U.t b) {d : Axes J} (E : IntermediateField ℚ qbar)
      (hE : ∀ x, φ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+) (t : A) (r : ν.J → A)
      (n : ℕ) (slot : ν.J → V) (δ : ν.J → J) (hd : ∀ i, δ i ∈ d.free)
      (j : ν.J ≃ Fin P₀.a) (_ : 0 ≤ L) (S : A ⊕ J → ℝ),
      let K := arcDepth (archRate p c (U.rate D L)) R
      K < S (.inl t) → (∀ i, K < S (.inl (r i))) → (∀ i, K < S (.inr (δ i))) →
      let args := Axes.arc U w c P y E eA e t r n slot δ hE hd
      ∃ ρ > 1, ∀ [Algebra k ℂ]
        (hincl : (algebraMap k ℂ).comp P₀.incl = algebraMap P₀.F ℂ),
        ∀ τ : qbar →+* ℂ, ∀ θ : A ⊕ J → Circle,
        let x := tint (Sum.elim eA e) S θ
        let Δ := fun (z : ℂ) (i : Fin P₀.a) => eval τ (z • x) (args.val (.inr (j.symm i)))
        ∃ (f : ℂ → T.R →ₐ[k] ℂ) (l : ℂ → Space P₀.a),
          let path := fun z => l z + D₀.q.κ (Δ z)
          f 0 = T.atZero ℂ ∧ path 0 = 0 ∧
          DifferentiableOn ℂ path (ball 0 ρ) ∧ Set.MapsTo path (ball 0 ρ) C ∧
          (∀ a, ContinuousAt (fun z => f z a) 0) ∧
          ∀ z ∈ ball (0 : ℂ) ρ, T.point (f z) = pointAt hincl (targetCart P₀) D₀.q.lie (l z) ∧
            ∀ i, algebraMap k ℂ (T.origin (u (ν.index i))) +
              eval τ (z • x) (args.val (.inl i)) = f z (u (ν.index i)) := by
  obtain ⟨R, h₀⟩ := uniform_arc_period_margin D₀ T ν hC
  refine ⟨R, ?_⟩
  intro J F V D A _ _ _ _ φ v p b U a H L w c P y d E hE eA e t r n slot δ hd j hL S K
    ht hr hδ args
  obtain ⟨ρ, hρ, h₁⟩ :=
    arc_pair_disk U w c P y E hE eA e t r n slot δ hd j hL R S ht hr hδ
  refine ⟨ρ, hρ, ?_⟩
  intro inst hincl τ θ x Δ
  obtain ⟨f, l, hf, hl, h⟩ := h₀ hincl
  let m (z : ℂ) (i : ν.J) := eval τ (z • x) (args.val (.inl i))
  obtain ⟨hm, hΔ, hm₀, hΔ₀, h₂⟩ := h₁ τ θ
  obtain ⟨hdiff, hc, h₃⟩ := h (U := ball 0 ρ) m Δ hm.differentiableOn hΔ.differentiableOn
    (fun z hz => (h₂ z hz).1) (fun z hz => (h₂ z hz).2)
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (by linarith)
  refine ⟨f ∘ m, l ∘ m, ?_⟩
  intro path
  change m 0 = 0 at hm₀
  change Δ 0 = 0 at hΔ₀
  refine ⟨by rw [Function.comp_apply, hm₀, hf], ?_, hdiff, hc, ?_, ?_⟩
  · simp only [path, Function.comp_apply, hm₀, hΔ₀, hl, D₀.q.center, add_zero]
  · exact fun r => ((h₃ 0 hzero).2.1 r).continuousAt.comp (hm 0).continuousAt
  · exact fun z hz => ⟨(h₃ z hz).2.2.symm, fun i => ((h₃ z hz).1 i).symm⟩

end SectionConjecture.LogBound.TraceCharts
