import SectionConjecture.LogBound.InverseChart.LeftGerm
import SectionConjecture.LogBound.TraceCharts.PairEvaluation
import SectionConjecture.LogBound.TraceCharts.RightGerm
import SectionConjecture.LogBound.TraceCharts.TargetAddition

/-!
# Recognition of a displaced sum

Trperiod 981–1013 and trmean 316–323. The pair chart of the ordinary
Taylor expansion carries the designated readings and the independent
ground perturbation on the same germ. The principal restriction is
therefore the evaluation at their actual sum.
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

include hpoint in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite σ] [Algebra P.F ℂ] in
/-- The right projection starts at zero also on the ground chart. -/
theorem right_centre (x : B.A →ₐ[k] ℂ) (hx : x.comp B.right = T.atZero ℂ) :
    x.comp v = D.W.atZero ℂ := by
  apply D.W.toChart.point_injective
  change (target P).map _ (chartPoint D.W) = _
  rw [AbVar.map_comp, hpoint, ← AbVar.map_comp, hx, D.W.point_atZero]
  exact T.point_atZero

include hu hpoint in
/-- Reading the selected slots of the prescribed left point and
the ground slots of the right displacement determines their sum. -/
theorem pair_germ {Y : Type} [TopologicalSpace Y] {y : Y}
    (e : ν.J ≃ Fin P.a) (b : Y → B.A →ₐ[k] ℂ)
    (hb : ∀ r, ContinuousAt (fun z => b z r) y)
    (hr : (b y).comp B.right = T.atZero ℂ)
    (h₀ : ∀ i, ‖b y (B.left (u i)) - algebraMap k ℂ (T.origin (u i))‖ <
      (ν.uniform_eq hu ℂ).choose)
    (L : Y → T.R →ₐ[k] ℂ) (hL : ∀ r, ContinuousAt (fun z => L z r) y)
    (hl : (b y).comp B.left = L y)
    (hslot : ∀ᶠ z in 𝓝 y, ∀ i, b z (B.left (u (ν.index i))) = L z (u (ν.index i)))
    (Δ : Y → Space P.a) (hΔ : ∀ᶠ z in 𝓝 y, ∀ i, b z (v (D.params (e i))) = Δ z (e i)) :
    ∀ᶠ z in 𝓝 y, ((b z).comp B.plus).toRingHom.comp
        (algebraMap T.R (Localization.Away den)) =
      chartValue T (T.point (L z) + pointOver hincl (targetCart P) (D.q.ξ (Δ z))) := by
  have h₁ := ν.eq_germ_of_slots hu (fun z => (b z).comp B.left) L (fun r => hb (B.left r))
    hL hl h₀ hslot
  have h₂ := D.right_germ hincl e (fun z => (b z).comp v)
    (D.right_centre ν B v hpoint _ hr) (fun r => hb (v r)) Δ hΔ
  filter_upwards [h₁, h₂] with z hz he
  rw [pair_chartValue B v hpoint (b z), hz, he]

end SectionConjecture.LogBound.TraceCharts.Perturbation
