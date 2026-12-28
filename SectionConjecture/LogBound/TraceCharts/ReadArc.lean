import SectionConjecture.LogBound.TraceCharts.ReadSum
import SectionConjecture.LogBound.TraceCharts.TranslatedPeriod

/-!
# Arc reading on the principal chart

Trperiod 981–1013 and trmean 316–323. The period path supplied by
the inverse on the left and the powered slot on the right has the
same base germ as the actual arc tape.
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
  {J : Type} [Fintype J] {d : Axes J}
  {F : IntermediateField ℚ qbar} (U : Axes.Inputs d F (ν.J ⊕ ν.J)) (τ : qbar →+* ℂ)

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC
local notation "baseR" => Localization.Away den

include he hpoint hu in
/-- Restrict the actual arc readout to the ray through the given tint.
The ordinary and displacement slots use the same Fourier reading. -/
theorem read_arc {q : ringC →+* qbar}
    (hf : ∀ i, (U.val i).support.Finite) (x : B.A →ₐ[k] ℂ)
    (hx : (τ.comp q).comp inc = x.toRingHom)
    (hr : x.comp B.right = T.atZero ℂ) (hl : x.comp B.left = T.atZero ℂ)
    (t : J → ℂ) (L : ℂ → T.R →ₐ[k] ℂ) (a : ℂ → Space P.a)
    (hL : L 0 = T.atZero ℂ) (hc : ∀ r, ContinuousAt (fun z => L z r) 0)
    (h : ∀ᶠ z in 𝓝 0, T.point (L z) = pointAt hincl (targetCart P) D.q.lie (a z) ∧
      ∀ i, algebraMap k ℂ (T.origin (u (ν.index i))) +
        eval τ (z • t) (U.val (.inl i)) = L z (u (ν.index i))) :
    letI := Pullback.coordinates (k := k) B.plus.toRingHom E H.args
    ∀ l : Receiver.Lift k q (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)), ∀ᶠ z : ℂ in 𝓝 0,
      (((readPoint l U τ (z • t)).comp (fromCover B.plus.toRingHom E)).comp
        (algebraMap baseR E)).comp (algebraMap T.R baseR) =
          chartValue T (pointAt hincl (targetCart P) D.q.lie
            (a z + D.q.κ (fun i => eval τ (z • t) (U.val (.inr (e.symm i)))))) := by
  let := Pullback.coordinates (k := k) B.plus.toRingHom E H.args
  intro l
  have hleft (i) : x (B.left (u i)) = algebraMap k ℂ (T.origin (u i)) :=
    DFunLike.congr_fun hl (u i)
  have hs := D.read_sum hincl ν hu B v hpoint H e he E U τ hf x hx hr
    (fun i => by rw [hleft, sub_self, norm_zero]; exact (ν.uniform_eq hu ℂ).choose_spec.1)
    (fun z : ℂ => z • t) (continuousAt_id.smul continuousAt_const) (zero_smul _ _)
    L hc (hl.trans hL.symm) (by
      filter_upwards [h] with z hz i
      rw [hleft]
      exact hz.2 i)
    (fun z i => eval τ (z • t) (U.val (.inr (e.symm i)))) (by
      filter_upwards with z i
      rw [Equiv.symm_apply_apply]
      rfl) l
  filter_upwards [hs, h] with z hz h
  rw [hz, h.1, pointAt_add_κ]

end SectionConjecture.LogBound.TraceCharts.Perturbation
