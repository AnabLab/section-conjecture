import SectionConjecture.LogBound.InverseChart.PrincipalGerm
import SectionConjecture.LogBound.TraceCharts.ReadPair
import SectionConjecture.LogBound.LocalSplitting.ReceiverArguments
import SectionConjecture.LogBound.TraceCharts.TranslatedPeriod
import SectionConjecture.LogBound.TraceCharts.SumGerm

/-!
# The frozen argument in the common reading

Trperiod 981–1013 and trmean 316–323. The first argument stays at
the chosen division point. Only the ground perturbation varies on
the common tape.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.Perturbation

open SAV AV Filter Topology Vertical Vertical.Family Trace TraceRows Projection.Geometry
open Counterexample.Coordinates LocalSplitting.Receiver InverseChart
open OAI.NumberTheory.Transcendence

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p} [Algebra P.F ℂ] [Algebra k ℂ]
  (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
  (D : Perturbation P) {T : OriginChart (target P)} {σ : Type} {u : σ → T.R}
  (ν : Parameters T.origin u)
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
  {F : IntermediateField ℚ qbar} (U : Axes.Inputs d F ν.J) (τ : qbar →+* ℂ)

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC
local notation "baseR" => Localization.Away den

include he hpoint in
/-- The common Taylor reading on the base of the translated cover.
The slot map need only be locally injective at the given point. -/
theorem read_frozen {q : ringC →+* qbar}
    (hf : ∀ i, (U.val i).support.Finite) (x : B.A →ₐ[k] ℂ)
    (hx : (τ.comp q).comp inc = x.toRingHom)
    (hr : x.comp B.right = T.atZero ℂ)
    {f : T.R} (hchart : (algebraMap k (Localization.Away f)).FormalChart
      (algebraMap T.R (Localization.Away f) ∘ (u ∘ ν.index))) (hx₀ : x (B.left f) ≠ 0)
    (a : Space P.a) (ha : T.point (x.comp B.left) = pointAt hincl (targetCart P) D.q.lie a) :
    letI := Pullback.coordinates (k := k) B.plus.toRingHom E H.args
    ∀ l : Receiver.Lift k q (freeze (X := ν.J)), ∀ᶠ z in 𝓝 (0 : J → ℂ),
      (((readPoint l U τ z).comp (fromCover B.plus.toRingHom E)).comp
        (algebraMap baseR E)).comp (algebraMap T.R baseR) =
          chartValue T (pointAt hincl (targetCart P) D.q.lie
            (a + D.q.κ (fun i => eval τ z (U.val (e.symm i))))) := by
  let := Pullback.coordinates (k := k) B.plus.toRingHom E H.args
  intro l
  obtain ⟨b, hb, hc, -, hm, h⟩ :=
    exists_read_pair B.plus.toRingHom E H.args H.etale U τ hf x hx l
  have := smooth T
  have hL := ν.eq_germ_of_chart hchart (fun z => (b z).comp B.left)
    (fun _ => x.comp B.left) (fun r => hc (B.left r)) (fun _ => continuousAt_const)
    (by rw [hb]) (by rw [hb]; exact hx₀)
    (by
      filter_upwards [h] with z hz i
      exact (hz (.inl i)).trans (add_zero _))
  have h₀ := D.right_centre ν B v hpoint x hr
  have hR := D.right_germ hincl e (fun z => (b z).comp v) (by rw [hb, h₀])
    (fun r => hc (v r)) (fun z i => eval τ z (U.val (e.symm i))) (by
      filter_upwards [h] with z hz i
      have hzero : x (H.args (.inr i)) = 0 := by
        rw [he]
        change x.comp v _ = _
        rw [h₀]
        change algebraMap k ℂ (D.W.origin (D.params (e i))) = _
        rw [D.centered.2, map_zero]
      change b z (v _) = _
      rw [← he, hz, hzero, zero_add, Equiv.symm_apply_apply]
      rfl)
  filter_upwards [hL, hR] with z hl hr'
  rw [← hm]
  refine (pair_chartValue B v hpoint (b z)).trans ?_
  rw [hl, hr', ha, pointAt_add_κ]

end SectionConjecture.LogBound.TraceCharts.Perturbation
