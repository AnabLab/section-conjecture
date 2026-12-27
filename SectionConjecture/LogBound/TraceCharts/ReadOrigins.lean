import SectionConjecture.LogBound.TraceCharts.ReadLead
import SectionConjecture.LogBound.TraceCharts.TransportReading
import SectionConjecture.LogBound.LocalSplitting.ArcReading

/-!
# The lead path on the arithmetic lifts of the origin

Trperiod 982–1013 and trmean 316–323. Apply the single change of
coefficients of the ordinary record to the actual input tuple.
The observed embedding and phases are unchanged. Every origin lift
uses the same path, with the same disk for all compatible readings.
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
local notation "baseR" => Localization.Away den

include he hpoint hu in
set_option maxHeartbeats 400000 in
/-- The lead Taylor comparisons in the coordinates of the marked packet. -/
theorem read_origins {C : Set (Space P₀.a)} (hC : C ∈ 𝓝 0) :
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
        ∀ (τ : qbar →+* ℂ) (χ : k →+* qbar), algebraMap k ℂ = τ.comp χ →
        ∀ (g : qbar ≃ₐ[ℚ] qbar) (θ : A ⊕ J → Circle),
        let x := tint (Sum.elim eA e) S θ
        let f := args.transport g.toRingEquiv.toRingHom
        ∃ path : ℂ → Space P₀.a, path 0 = 0 ∧
          DifferentiableOn ℂ path (ball 0 ρ) ∧ Set.MapsTo path (ball 0 ρ) C ∧
          path 1 ∈ C ∧ (∀ i, (f.val i).support.Finite) ∧
          ∀ a : Sol B.atOrigin.toRingHom ringC,
            let q := origin B.plus.toRingHom B.atOrigin χ a
            letI := Pullback.coordinates (k := k) B.plus.toRingHom E₀ H₀.args
            ∀ l : Receiver.Lift k q (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)), ∀ᶠ z : ℂ in 𝓝 0,
              (((readPoint l f τ (z • x)).comp (fromCover B.plus.toRingHom E₀)).comp
                (algebraMap baseR E₀)).comp (algebraMap T.R baseR) =
                chartValue T (pointAt hincl (targetCart P₀) D₀.q.lie (path z)) := by
  obtain ⟨R, hR⟩ := read_lead D₀ T ν hu B v₀ hpoint H₀ e₀ he E₀ hC
  refine ⟨R, ?_⟩
  intro J F V D A _ _ _ _ φ v p b U a H L w c P y d E hE eA e t r n slot δ hd hL S
    K ht hr hδ args
  obtain ⟨ρ, hρ, h⟩ := hR U w c P y E hE eA e t r n slot δ hd hL S ht hr hδ
  refine ⟨ρ, hρ, ?_⟩
  intro _ hincl τ χ hχ g θ x f
  obtain ⟨path, hp, hdif, hm, h₁, hf, hread⟩ := h hincl (τ.comp g.toRingEquiv.toRingHom) θ
  refine ⟨path, hp, hdif, hm, h₁, fun i => ?_, ?_⟩
  · change (up g.toRingEquiv.toRingHom (args.val i)).support.Finite
    rw [support_up]
    exact hf i
  obtain ⟨x₀, hx₀, hR₀, hL₀⟩ := B.arc_reading E₀ τ χ hχ g
  intro a₀ q
  let := Pullback.coordinates (k := k) B.plus.toRingHom E₀ H₀.args
  have := cover_etale B.plus.toRingHom E₀ H₀.args H₀.etale
  intro l
  let q₀ := origin B.plus.toRingHom B.atOrigin (g.symm.toRingEquiv.toRingHom.comp χ) a₀
  have hq : q = g.toRingEquiv.toRingHom.comp q₀ :=
    RingHom.ext fun w => (g.apply_symm_apply (χ (a₀ w))).symm
  obtain ⟨l₀⟩ := Receiver.exists_lift (k := k) q₀ (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J))
  filter_upwards [hread q₀ x₀ (hx₀ a₀) hR₀ hL₀ l₀] with z hz
  rw [readPoint_transport args g.toRingEquiv.toRingHom l₀ l hq]
  exact hz

end SectionConjecture.LogBound.TraceCharts.Perturbation
