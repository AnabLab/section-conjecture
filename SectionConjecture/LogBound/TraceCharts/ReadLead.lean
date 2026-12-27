import SectionConjecture.LogBound.TraceCharts.ReadArc
import SectionConjecture.LogBound.TraceCharts.UniformArcTape
import SectionConjecture.LogBound.TraceCharts.FreeInputs

/-!
# The physical arc at a lift of the sample

Trperiod 981–1013 and trmean 316–323. Choose a single threshold
before the input data, and a disk before the scalar embedding and
the phase. The same path works on every lift above the given point
of the paired chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.Perturbation

open SAV AV Filter Topology Metric Vertical Trace TraceRows InverseChart
open Counterexample.Coordinates Projection.Geometry
open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Radial Ground LocalSplitting Specialize
open scoped Classical

variable {k : Type} [Field k] {p₀ : ℕ} [Fact p₀.Prime] [Algebra k (PadicAlgCl p₀)]
  {G : AbVar k} {P₀ : Projector G p₀} [Algebra P₀.F ℂ] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  (D₀ : Perturbation P₀) (T : OriginChart (target P₀)) {σ : Type} [Finite σ] {u : σ → T.R}
  (ν : Parameters T.origin u)


open LocalSplitting.Receiver Pullback Vertical.Family
attribute [local instance] PairPatch.ring PairPatch.alg

variable (hu : Algebra.adjoin k (Set.range u) = ⊤) {den : T.R}
  (B : PairPatch T den (u ∘ ν.index) ν.coord)
  (v₀ : D₀.W.R →ₐ[k] B.A)
  (hpoint : (target P₀).map v₀ (chartPoint D₀.W) = (target P₀).map B.right (chartPoint T))
  (H₀ : B.RightData) (e₀ : ν.J ≃ Fin P₀.a)
  (he : ∀ i, H₀.args (.inr i) = v₀ (D₀.params (e₀ i)))
  (E₀ : Type) [CommRing E₀] [Algebra (Localization.Away den) E₀]
  [Algebra.Etale (Localization.Away den) E₀]

local notation "ringC" => Cover B.plus.toRingHom E₀
local notation "inc" => algebraMap B.A ringC
local notation "baseR" => Localization.Away den

include he hpoint hu in
set_option maxHeartbeats 400000 in
/-- The lead path lies in the specified neighbourhood even at one.
The Taylor identity is required only near zero. -/
theorem read_lead {C : Set (Space P₀.a)} (hC : C ∈ 𝓝 0) :
    ∃ R : ℝ, ∀ {J F V D A : Type} [Fintype J] [Field F] [Fintype D] [Fintype A]
      {φ : F →+* qbar} {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
      {a : ℕ} {H L : ℝ} (w : V → ℕ) (c : ℕ) (P : Ground.Chart φ V D a H L)
      (y : D → Small φ v U.t b) {d : Axes J} (E : IntermediateField ℚ qbar)
      (hE : ∀ x, φ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+) (t : A) (r : ν.J → A)
      (n : ℕ) (slot : ν.J → V) (δ : ν.J → J) (hd : ∀ i, δ i ∈ d.free)
      (_ : 0 ≤ L) (S : A ⊕ J → ℝ),
      let K := arcDepth (archRate p c (U.rate D L)) R
      K < S (.inl t) → (∀ i, K < S (.inl (r i))) → (∀ i, K < S (.inr (δ i))) →
      let args := Axes.arc U w c P y E eA e t r n slot δ hE hd
      ∃ ρ > 1, ∀ [Algebra k ℂ]
        (hincl : (algebraMap k ℂ).comp P₀.incl = algebraMap P₀.F ℂ),
        ∀ τ : qbar →+* ℂ, ∀ θ : A ⊕ J → Circle,
        let x := tint (Sum.elim eA e) S θ
        ∃ path : ℂ → Space P₀.a, path 0 = 0 ∧
          DifferentiableOn ℂ path (ball 0 ρ) ∧ Set.MapsTo path (ball 0 ρ) C ∧
          path 1 ∈ C ∧ (∀ i, (args.val i).support.Finite) ∧
          ∀ (q : ringC →+* qbar) (x₀ : B.A →ₐ[k] ℂ),
            (τ.comp q).comp inc = x₀.toRingHom →
            x₀.comp B.right = T.atZero ℂ → x₀.comp B.left = T.atZero ℂ →
            letI := Pullback.coordinates (k := k) B.plus.toRingHom E₀ H₀.args
            ∀ l : Receiver.Lift k q (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)), ∀ᶠ z : ℂ in 𝓝 0,
              (((readPoint l args τ (z • x)).comp (fromCover B.plus.toRingHom E₀)).comp
                (algebraMap baseR E₀)).comp (algebraMap T.R baseR) =
                chartValue T (pointAt hincl (targetCart P₀) D₀.q.lie (path z)) := by
  obtain ⟨R, hR⟩ := uniform_arc_tape_path D₀ T ν hC
  refine ⟨R, ?_⟩
  intro J F V D A _ _ _ _ φ v p b U a H L w c P y d E hE eA e t r n slot δ hd hL S
    K ht hr hδ args
  obtain ⟨ρ, hρ, h⟩ := hR U w c P y E hE eA e t r n slot δ hd e₀ hL S ht hr hδ
  refine ⟨ρ, hρ, ?_⟩
  intro _ hincl τ θ x
  obtain ⟨f, a₀, ha⟩ := h hincl τ θ
  let path := fun z : ℂ =>
    a₀ z + D₀.q.κ (fun i => eval τ (z • x) (args.val (.inr (e₀.symm i))))
  obtain ⟨hf, hp, hdiff, hmap, hc, hleft⟩ := ha
  have hmem : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hρ
  have hfin : ∀ i, (args.val i).support.Finite :=
    finite_arc E e δ hd U w c P y hE eA t r n slot
  refine ⟨path, hp, hdiff, hmap, hmap hmem, hfin, ?_⟩
  intro q x₀ hx hr hl
  exact read_arc hincl D₀ ν hu B v₀ hpoint H₀ e₀ he E₀ args τ hfin x₀ hx hr hl
    x f a₀ hf hc (Filter.eventually_of_mem (ball_mem_nhds _ (zero_lt_one.trans hρ)) hleft)

end SectionConjecture.LogBound.TraceCharts.Perturbation
