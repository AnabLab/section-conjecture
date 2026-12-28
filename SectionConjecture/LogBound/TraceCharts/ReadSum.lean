import SectionConjecture.LogBound.TraceCharts.ReadPair
import SectionConjecture.LogBound.TraceCharts.SumGerm

/-!
# The displacement at the Taylor reading

Trperiod 981–1013. At the complex embedding of the tape, recover
the sum on the base of the translated cover, with the increments
that are actually substituted on the two sets of variables.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.Perturbation

open SAV AV Filter Topology Vertical Vertical.Family Trace TraceRows Projection.Geometry
open Counterexample.Coordinates LocalSplitting.Receiver InverseChart
open OAI.NumberTheory.Transcendence

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p} [Algebra P.F ℂ] [Algebra k ℂ]
  (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
  (D : Perturbation P) {T : OriginChart (target P)} {σ : Type} [Finite σ] {u : σ → T.R}
  (ν : Parameters T.origin u) (hu : Algebra.adjoin k (Set.range u) = ⊤)
  {den : T.R} (B : PairPatch T den (u ∘ ν.index) ν.coord)
  (v : D.W.R →ₐ[k] B.A)
  (hpoint : (target P).map v (chartPoint D.W) = (target P).map B.right (chartPoint T))

open MovingGates LocalSplitting Specialize VolumeComparison Puiseux
open LocalSplitting.Receiver.Pullback
open scoped Classical

variable (H : B.RightData) (e : ν.J ≃ Fin P.a)
  (he : ∀ i, H.args (.inr i) = v (D.params (e i)))
  (E : Type) [CommRing E] [Algebra (Localization.Away den) E]
  [Algebra.Etale (Localization.Away den) E]
  {Z J : Type} [Fintype Z] [Fintype J] {d : Axes J}
  {F : IntermediateField ℚ qbar} (U : Axes.Inputs d F Z) (τ : qbar →+* ℂ)

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC
local notation "baseR" => Localization.Away den

include he hu hpoint in
/-- One reference lift suffices. On each side, the slot equations
are the ordinary increments with the actual powered readings. -/
theorem read_sum {q : ringC →+* qbar} {η : ν.J ⊕ ν.J → Option Z}
    (hf : ∀ i, (U.val i).support.Finite) (x : B.A →ₐ[k] ℂ)
    (hx : (τ.comp q).comp inc = x.toRingHom)
    (hr : x.comp B.right = T.atZero ℂ)
    (h₀ : ∀ i, ‖x (B.left (u i)) - algebraMap k ℂ (T.origin (u i))‖ <
      (ν.uniform_eq hu ℂ).choose)
    {Y : Type} [TopologicalSpace Y] {y : Y} (γ : Y → J → ℂ) (hc : ContinuousAt γ y)
    (hγ : γ y = 0)
    (L : Y → T.R →ₐ[k] ℂ) (hL : ∀ r, ContinuousAt (fun z => L z r) y)
    (hl : x.comp B.left = L y)
    (hslot : ∀ᶠ z in 𝓝 y, ∀ i,
      x (B.left (u (ν.index i))) + (η (.inl i)).elim 0 (fun j => eval τ (γ z) (U.val j)) =
        L z (u (ν.index i)))
    (Δ : Y → Space P.a)
    (hΔ : ∀ᶠ z in 𝓝 y, ∀ i,
      (η (.inr i)).elim 0 (fun j => eval τ (γ z) (U.val j)) = Δ z (e i)) :
    letI := Pullback.coordinates (k := k) B.plus.toRingHom E H.args
    ∀ l : Receiver.Lift k q η, ∀ᶠ z in 𝓝 y,
      (((readPoint l U τ (γ z)).comp (fromCover B.plus.toRingHom E)).comp
        (algebraMap baseR E)).comp (algebraMap T.R baseR) =
          chartValue T (T.point (L z) + pointOver hincl (targetCart P) (D.q.ξ (Δ z))) := by
  let := Pullback.coordinates (k := k) B.plus.toRingHom E H.args
  intro l
  obtain ⟨b, hb, hb', -, hm, h⟩ :=
    exists_read_pair B.plus.toRingHom E H.args H.etale U τ hf x hx l
  have ht : Tendsto γ (𝓝 y) (𝓝 0) := hγ ▸ hc.tendsto
  have h₁ (r) : ContinuousAt (fun z => b (γ z) r) y := by
    have hc' : ContinuousAt (fun w => b w r) (γ y) := by rw [hγ]; exact hb' r
    exact hc'.comp hc
  have h₂ : b (γ y) = x := by rw [hγ, hb]
  have h₃ (i) : x (H.args (.inr i)) = 0 := by
    rw [he]
    change x.comp v _ = _
    rw [D.right_centre ν B v hpoint x hr]
    change algebraMap k ℂ (D.W.origin (D.params (e i))) = _
    rw [D.centered.2, map_zero]
  have hz := D.pair_germ hincl ν hu B v hpoint e (b ∘ γ) h₁
    (by rw [Function.comp_apply, h₂, hr]) (by rw [Function.comp_apply, h₂]; exact h₀)
    L hL (by rw [Function.comp_apply, h₂, hl])
    (by
      filter_upwards [ht.eventually h, hslot] with z hz hslot i
      exact (hz (.inl i)).trans (hslot i))
    Δ (by
      filter_upwards [ht.eventually h, hΔ] with z hz hΔ i
      change b (γ z) _ = _
      rw [← he, hz, h₃, zero_add, hΔ])
  filter_upwards [hz] with z hz
  rw [← hm]
  exact hz

end SectionConjecture.LogBound.TraceCharts.Perturbation
