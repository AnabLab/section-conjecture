import SectionConjecture.LogBound.TraceCharts.ReadSum
import SectionConjecture.LogBound.TraceCharts.ReferencePeriod
import SectionConjecture.LogBound.TraceCharts.TranslatedPeriod

/-!
# Ordered markings over the prescribed physical displacement

Trperiod 981–1013 and trmean 316–323. Restrict the reference lift
to the actual sum, with all the other markings over the same period
point. This gives the local injection for continuation to the endpoint.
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
  {n N : ℕ} {V : Vertical.Universal (target P) n} {U₀ : TorusCharts.ScalarOpen V.family}
  {K K' : Type} [Field K] [Field K'] [Algebra (MvPolynomial (Fin n) U₀.C.R) K] [Algebra K K']
  {B₀ : TorusCharts.Centre U₀ N K K'} {J₀ I₀ H₀ : Type} {R : B₀.Paths J₀ I₀ H₀}
  {s : V.family.Normalized T} {ι : Type} {u₀ : ι → T.R} {φ : k →+* ℂ}
  {C : R.OnCover s u₀ φ} {Λ : Trace.Basis P.a} {S : Set (Space P.a)}
  (ev : Evaluation C Λ S) {x₀ : Space P.a} (hx₀ : x₀ ∈ S)
  (hE : ∀ z ∈ S, ev.u z = chartValue T (pointAt hincl (targetCart P) D.q.lie z))
  (B : PairPatch T C.P.d (u ∘ ν.index) ν.coord)
  (v : D.W.R →ₐ[k] B.A)
  (hpoint : (target P).map v (chartPoint D.W) = (target P).map B.right (chartPoint T))

open MovingGates LocalSplitting Specialize VolumeComparison Puiseux
open LocalSplitting.Receiver.Pullback
open scoped Classical

variable (H : B.RightData) (e : ν.J ≃ Fin P.a)
  (he : ∀ i, H.args (.inr i) = v (D.params (e i)))
  (E : Type) [CommRing E] [Algebra (Localization.Away C.P.d) E]
  [Algebra.Etale (Localization.Away C.P.d) E]
  {Z J : Type} [Fintype Z] [Fintype J] {d : Axes J}
  {F : IntermediateField ℚ qbar} (U : Axes.Inputs d F Z) (τ : qbar →+* ℂ)

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC
local notation "baseR" => Localization.Away C.P.d

variable {A₀ : Type} [CommRing A₀] [Algebra (Localization.Away C.P.d) A₀] [Algebra E A₀]
  [IsScalarTower (Localization.Away C.P.d) E A₀]

include he hu hpoint hE in
/-- The injection, with the same order and readings, over the given
path. The comparison with the left inverse is needed only near zero. -/
theorem physical_order {q : ringC →+* qbar} {η : ν.J ⊕ ν.J → Option Z}
    (hf : ∀ i, (U.val i).support.Finite) (x : B.A →ₐ[k] ℂ)
    (hx : (τ.comp q).comp inc = x.toRingHom)
    (hr : x.comp B.right = T.atZero ℂ)
    (h₀ : ∀ i, ‖x (B.left (u i)) - algebraMap k ℂ (T.origin (u i))‖ <
      (ν.uniform_eq hu ℂ).choose)
    (γ : ℂ → J → ℂ) (hc : Continuous γ)
    (hγ : γ 0 = 0)
    (L : ℂ → T.R →ₐ[k] ℂ) (hL : ∀ r, ContinuousAt (fun z => L z r) 0)
    (hl : x.comp B.left = L 0)
    (hslot : ∀ᶠ z in 𝓝 0, ∀ i,
      x (B.left (u (ν.index i))) + (η (.inl i)).elim 0 (fun j => eval τ (γ z) (U.val j)) =
        L z (u (ν.index i)))
    (Δ : ℂ → Space P.a)
    (hΔ : ∀ᶠ z in 𝓝 0, ∀ i,
      (η (.inr i)).elim 0 (fun j => eval τ (γ z) (U.val j)) = Δ z (e i))

    (a : ℂ → Space P.a)
    (ha : ∀ᶠ z in 𝓝 0, T.point (L z) = pointAt hincl (targetCart P) D.q.lie (a z))
    (hp : ∀ᶠ z in 𝓝 0, a z + D.q.κ (Δ z) ∈ S)
    {m : ℕ} (y : (J → ℂ) → Space P.a) (Q : Fin m → (J → ℂ) → A₀ →+* ℂ)
    {W : Set (J → ℂ)} (hW : W ∈ 𝓝 0) (hQ : ∀ t b, ContinuousOn (fun z => Q t z b) W)
    (horder : ∀ z ∈ W, y z ∈ S ∧ ∀ {h w : ℕ} (order : Fin h ≃ Fin m × Fin w),
      ∃ a : Fin h ↪ Sol (ev.ρ hx₀ (y z)) A₀ × Fin w,
        ∀ i, (a i).1.toRingHom = Q (order i).1 z ∧ (a i).2 = (order i).2)
    (t₀ : Fin m) :
    letI := Pullback.coordinates (k := k) B.plus.toRingHom E H.args
    ∀ l : Receiver.Lift k q η, (∀ z ∈ W, (readPoint l U τ z).comp
      (fromCover B.plus.toRingHom E) = (Q t₀ z).comp (algebraMap E A₀)) →
    ∃ V ∈ 𝓝 (0 : ℂ), Set.MapsTo γ V W ∧ ∀ {h w : ℕ} (order : Fin h ≃ Fin m × Fin w),
      (∀ i b, ContinuousOn (fun z => Q (order i).1 (γ z) b) V) ∧
      ∀ z ∈ V, ∃ r : Fin h ↪ Sol (ev.ρ hx₀ (a z + D.q.κ (Δ z))) A₀ × Fin w,
        ∀ i, (r i).1.toRingHom = Q (order i).1 (γ z) ∧ (r i).2 = (order i).2 := by
  let := Pullback.coordinates (k := k) B.plus.toRingHom E H.args
  intro l hread
  have hs := D.read_sum hincl ν hu B v hpoint H e he E U τ hf x hx hr h₀
    γ hc.continuousAt hγ L hL hl hslot Δ hΔ l
  refine ordered_period_germ hincl (targetCart P) D.q.lie ev hx₀ hE y
    (fun z => a z + D.q.κ (Δ z)) hp Q hW hQ horder γ hc hγ t₀
    (fun z => (readPoint l U τ (γ z)).comp (fromCover B.plus.toRingHom E)) ?_ ?_
  · have ht : Tendsto γ (𝓝 0) (𝓝 0) := hγ ▸ hc.continuousAt (x := 0)
    exact (ht.eventually hW).mono fun z hz => hread (γ z) hz
  · filter_upwards [hs, ha] with z hz h
    rw [pointAt_add_κ, ← h]
    exact hz

end SectionConjecture.LogBound.TraceCharts.Perturbation
