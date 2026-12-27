import SectionConjecture.LogBound.AbelianPanel.CommonLift
import SectionConjecture.LogBound.AbelianPanel.CompactLog
import SectionConjecture.LogBound.AbelianPanel.RowBounds

/-!
# Moderate growth of the periods of the relative abelian generator

Lift the projected logarithm by a bounded vector. On each of finitely many
patches the section and the exponential of the vector both live over the
ring of functions of polynomial growth. Their difference is in the vector
kernel, where the logarithm is given by regular coordinates.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open AGp Module Matrix Geo

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} (E : G.VecExt)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    {X : Type} {x : X → H.Mark}

private lemma kernel_bound (g : Growth X) (hg : g.marks x)
    (w u : X → E.total.Lie (base H)) {B : ℝ} (hu : ∀ t, ‖u t‖ ≤ B)
    (hp : ∀ t, E.p.d (base H) (w t) = 0)
    (he : ∀ t, E.total.exp (base H) (w t) =
      atMark E.total Z (x t) - E.total.exp (base H) (u t))
    (φ : Dual ℂ (E.total.Lie (base H))) : g.Bound (fun t => φ (w t)) := by
  have := AGp.ExpTheory.assembled
  have := FiniteDimensional.proper ℂ (E.total.Lie (base H))
  refine Budget.bound_of_chart_points g
    (AGp.continuous_val.comp (AGp.continuous_exp E.total (base H))) u
    (isCompact_closedBall 0 B) (fun t => by simpa [Metric.mem_closedBall] using hu t) ?_
  intro D p hp'
  have hd : (Budget.restrict g D).marks (fun t => x t) := by
    intro a
    obtain ⟨k, hk⟩ := hg a
    exact ⟨k, fun t => hk t⟩
  obtain ⟨r, e, a, b, ha, hb⟩ := Budget.common_lift (Budget.restrict g D) Z
    (fun t => x t) hd (fun t => E.total.exp (base H) (u t)) p hp'
  apply Budget.bound_difference _ E e a b (fun t => w t) (fun t => hp t) _ φ
  intro t
  rw [ha, hb]
  exact he t

variable (h : G.AbVar) (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)

include h hL in
/-- A polynomial estimate for each linear reading of the full logarithm. -/
theorem log_bound [SACoord X] [TopologicalSpace X] [SASpace Set.univ X]
    (hx : Continuous x) (sa : SemialgebraicMark x) (g : Growth X) (hg : g.marks x)
    (φ : Dual ℂ (E.total.Lie (base H))) : g.Bound (fun t => φ (L (x t))) := by
  obtain ⟨u, ⟨B, hu⟩, _, hp, he⟩ := bounded_projection h E Z sa
    (fun t => map_eval (x t)) (L.continuous.comp hx) (fun t => hL (x t))
  have hd := kernel_bound E Z g hg (fun t => L (x t) - u t) u hu hp he φ
  let f := φ.toContinuousLinearMap
  have hb : g.Bound (fun t => φ (u t)) :=
    Growth.bounded (c := ‖f‖ * B) fun t =>
      (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu t) (norm_nonneg _))
  exact (hd.add hb).congr fun t => by rw [map_sub, sub_add_cancel]

include h hL in
/-- Both directions of the relative comparison are moderate in the calibrated frame. -/
theorem moderate {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ (E.total.Lie (base H))) (Ω : GL ι ℂ)
    (P : H.Mark → GL (Unit ⊕ ι) ℂ)
    (hP : ∀ v, (P v).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => b.repr (L v) j) 0 Ω.val) :
    Moderate (H := H) P := by
  intro X _ _ _ y hy sa g hg
  refine pair_of_row _ _ Ω (fun t => hP (y t)) (fun _ j => ?_)
  exact log_bound E Z h L hL hy sa g hg (b.coord j)

end SectionConjecture.LogBound.AbelianPanel
