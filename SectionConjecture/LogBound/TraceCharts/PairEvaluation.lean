import SectionConjecture.LogBound.LocalSplitting.PairPatch
import SectionConjecture.LogBound.TraceCharts.ChartEvaluation

/-!
# The complex point of the paired addition chart

Trperiod 981–1013 and trmean 316–323. The perturbation can be read
in its own chart. The addition map then reads the period evaluation
on the entire principal open at the translated point.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV AlgebraicGeometry OAI.NumberTheory.Transcendence
open Vertical Vertical.Family LocalSplitting.Receiver Trace TraceRows

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k} {O W : OriginChart G}
  {X I : Type} {slot : X → O.R} {δ : I → O.R}

section Sum

variable {d : O.R} (B : PairPatch O d slot δ) (v : W.R →ₐ[k] B.A)
  (hpoint : G.map v (chartPoint W) = G.map B.right (chartPoint O))
  (b : B.A →ₐ[k] ℂ)

include hpoint in
/-- Addition on the patch at a complex point, with the right argument
expressed in the independent chart. -/
theorem pair_sum_point :
    O.point ((b.comp B.plus).comp (IsScalarTower.toAlgHom k O.R (Localization.Away d))) =
      O.point (b.comp B.left) + W.point (b.comp v) := by
  change G.map _ (chartPoint O) = G.map _ (chartPoint O) + G.map _ (chartPoint W)
  rw [AlgHom.comp_assoc, G.map_comp, B.add, map_add, ← hpoint, ← G.map_comp, ← G.map_comp]

include hpoint in
/-- On the original chart, the addition map evaluates at the sum of
the two complex arguments. -/
theorem pair_chartValue :
    (b.comp B.plus).toRingHom.comp (algebraMap O.R (Localization.Away d)) =
      chartValue O (O.point (b.comp B.left) + W.point (b.comp v)) := by
  rw [← pair_sum_point B v hpoint b, chartValue_point]
  rfl

end Sum

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {incl : F →+* k}
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
  {g : ℕ} (ℓ : Space g ≃ₗ[ℂ] (model A).Lie (Vertical.base F ℂ))
  {n N : ℕ} {V : Vertical.Universal G n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B₀ : TorusCharts.Centre U N K L} {J I₀ H : Type} {D : B₀.Paths J I₀ H}
  {s : V.family.Normalized O} {ι : Type} {u : ι → O.R} {σ : k →+* ℂ}
  {C : D.OnCover s u σ} {Λ : Trace.Basis g} {S : Set (Space g)}

/-- Identifying the sum with its period representative determines the
value of every function on the principal open, including fractions. -/
theorem pair_period (ev : Evaluation C Λ S) {x : Space g} (hx : x ∈ S)
    {z : Space g} (hz : z ∈ S) (hE : ev.u z = chartValue O (pointAt hincl a ℓ z))
    (B : PairPatch O C.P.d slot δ) (v : W.R →ₐ[k] B.A)
    (hpoint : G.map v (chartPoint W) = G.map B.right (chartPoint O))
    (b : B.A →ₐ[k] ℂ)
    (hsum : O.point (b.comp B.left) + W.point (b.comp v) = pointAt hincl a ℓ z) :
    (b.comp B.plus).toRingHom = ev.ρ hx z := by
  apply IsLocalization.ringHom_ext (Submonoid.powers C.P.d)
  rw [pair_chartValue B v hpoint b, hsum, ← hE]
  refine RingHom.ext fun r => ?_
  rw [RingHom.comp_apply, ev.ρ_algebraMap, ev.site_of_mem hz]

end SectionConjecture.LogBound.TraceCharts
