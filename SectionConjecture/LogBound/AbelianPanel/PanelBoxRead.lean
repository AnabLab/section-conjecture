import SectionConjecture.LogBound.MarkedLimits.BoxCycleMark
import SectionConjecture.LogBound.AbelianPanel.StandardPathRead
import SectionConjecture.LogBound.PeriodFlags.TranslatedMarking
import OAI.NumberTheory.Transcendence.MixedTate.AV.BasePeriod

/-!
# The working box and the descended standard panel

Transport the integral basis along the Cartesian map of the chosen
model. Its lifted periods give exactly the transpose of the standard
absolute matrix. Read the common path at its chosen multiple and
the translated arc at its remaining displacement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.AbelianPanel

open SAV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies Cell Module Matrix
open Vertical (model)
open MarkedLimits MarkedLimits.SharedBox
open JointPlan.Centres JointPlan.Centres.PeriodMarking

attribute [local instance] AGp.ExpTheory.assembled

variable {F : Type} [Field F] [Algebra F ℂ] {B : AbVar F} {g : ℕ}
    (c : PeriodBoxes.Coordinates B (2 * g))
    (v : Trace.Space g ≃ₗ[ℂ] (model B).Lie (Vertical.base F ℂ))
    {k : Type} [Field k] {G : AbVar k} {ι : F →+* k}
    (a : AGp.Cart (Sp.map ι) (model G) (model B)) {s : (Sp k).pt ℂ}
    (hs : (Sp.map ι).pt s = Vertical.base F ℂ)
    {H : Hall} {Y : AGp (Sp H.E)} {u : Sp k ⟶ Sp H.E}
    (r : AGp.Cart u (model G) Y) (hr : u.pt s = base H)

def panelMark : Y.Mark (base H) (Fin (2 * g)) :=
  (boxMark c v a hs).transport (r.d hr) (r.d_mem_latticeQ hr)

theorem panelMark_integral : (panelMark c v a hs r hr).Integral :=
  ((boxMark c v a hs).transport_integral_iff (r.d hr) (r.d_mem_latticeQ hr)
    (r.d_mem_lattice hr)).mpr (boxMark_integral c v a hs)

theorem panelMark_int (n : Fin (2 * g) → ℤ) :
    (panelMark c v a hs r hr).int (panelMark_integral c v a hs r hr) n =
      r.dZ hr ((a.dZ hs).symm (baseCycles c v n)) := by
  apply Subtype.ext
  rfl

variable (W : Vertical.Universal G g) {E : Y.VecExt} (b : AGp.Cart u W.E.total E.total)
    (comm : b.Comm r W.E.p E.p)
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))} {L : C(H.Mark, E.total.Lie (base H))}
    [PreconnectedSpace (Y.pt (base H))]
    (A : Standard E Z (panelMark c v a hs r hr).betti L)

include comm in
set_option maxHeartbeats 400000 in
/-- No alignment of the two rational Lie bases is assumed here. -/
theorem panelMark_period (hg : Y.AbVar) :
    A.Ω.valᵀ = (AGp.extendBasis (base H) A.b).toMatrix
      ((periodBasis c v a hs W).map (b.d hr)) := by
  ext i j
  rw [transpose_apply, A.cycle_entry hg (panelMark_integral c v a hs r hr),
    panelMark_int, ← comm.dZ_liftZ (E := W.E) (E' := E) hr, AGp.Cart.dZ_val,
    Basis.toMatrix_apply, Basis.map_apply, periodBasis_apply]
  rfl

variable (π : Y.Lie (base H) ≃ₗ[ℂ] (Fin (2 * g / 2) → ℂ))

/-- The basis for the actual paths, in the order returned by the panel. -/
theorem panelMark_cycles (i : Fin (2 * g)) :
    π ((panelMark c v a hs r hr).int (panelMark_integral c v a hs r hr) (Pi.single i 1)).val =
      fromBox (c.periods (atProjection a hs ((r.d hr).trans π))).choose (Pi.single i 1) :=
  boxMark_cycles c v a hs ((r.d hr).trans π) (boxMark_integral c v a hs) i

open MvPolynomial

include comm in
set_option maxHeartbeats 400000 in
theorem panelMark_sampled (hg : Y.AbVar)
    (adapt : ∀ (w : E.total.Lie (base H)) j,
      (AGp.extendBasis (base H) A.b).repr w (holomorphic (even_two_mul g) j) =
        π (E.p.d (base H) w) j)
    {N M : ℕ} {reads : Trace.Space g → Trace.Space g → Prop}
    (logs : BoxLogs g N M (c.periods (atProjection a hs ((r.d hr).trans π))).choose reads)
    (m : Bool → PeriodMarking (even_two_mul g)) (read : logs.Read m)
    (x : W.E.total.Lie s)
    (hx : a.d hs (W.E.p.d s x) = atProjection a hs ((r.d hr).trans π) logs.rootLog)
    (y : Bool → E.total.Lie (base H)) (hy : y false = b.d hr (N • x))
    (arc : Bool) (j : Fin (2 * g)) (hj : j.val < 2 * g / 2) :
    let D := AGp.extendBasis (base H) A.b
    let J := ((periodBasis c v a hs W).map (b.d hr)).toMatrix D
    (shiftArc m (J *ᵥ D.equivFun (y true)) arc).coord (MvPolynomial.X j) =
      ShortTranslations.affine A.Ω.valᵀ (-(D.equivFun (y arc))) j := by
  intro D J
  have back : A.Ω.valᵀ * J = 1 := by
    rw [panelMark_period c v a hs r hr W b comm A hg]
    exact Basis.toMatrix_mul_toMatrix_flip _ _
  refine logs.sampled_generator read A.Ω.val (fun l => D.equivFun (y l)) J back
    (A.holomorphic_column (even_two_mul g) π.toLinearMap adapt hg
      (panelMark_integral c v a hs r hr) _ (panelMark_cycles c v a hs r hr π)) ?_ arc j hj
  intro i
  refine (adapt (y false) i).trans ?_
  rw [hy, ← comm.d hr]
  exact congrFun (projected_log a hs ((r.d hr).trans π) (y := W.E.p.d s (N • x))
    (z := N • logs.rootLog) (by rw [map_nsmul, map_nsmul, hx, map_nsmul])) i

end SectionConjecture.LogBound.AbelianPanel
