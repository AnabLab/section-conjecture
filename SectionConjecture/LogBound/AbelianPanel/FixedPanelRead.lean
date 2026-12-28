import SectionConjecture.LogBound.AbelianPanel.CommonCycleShift
import SectionConjecture.LogBound.AbelianPanel.PanelBoxRead

/-!
# Reading prescribed paths in a fixed integral panel

Use the actual projected root in the given working box. The same
integer translates the common marking and labels the root in the
fixed division frame. The logarithm on the Hall and the logarithm
of the selected root may have been chosen independently.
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

variable (W : Vertical.Universal G g) {E : Y.VecExt} (b : AGp.Cart u W.E.total E.total)
    (comm : b.Comm r W.E.p E.p)
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))} {L : C(H.Mark, E.total.Lie (base H))}
    [PreconnectedSpace (Y.pt (base H))]
    (A : Standard E Z (panelMark c v a hs r hr).betti L)

variable (π : Y.Lie (base H) ≃ₗ[ℂ] (Fin (2 * g / 2) → ℂ))

open MvPolynomial

include comm in
set_option maxHeartbeats 400000 in
theorem panelMark_fixed (hg : Y.AbVar)
    (adapt : ∀ (w : E.total.Lie (base H)) j,
      (AGp.extendBasis (base H) A.b).repr w (holomorphic (even_two_mul g) j) =
        π (E.p.d (base H) w) j)
    (hL : ∀ t, E.total.exp (base H) (L t) = atMark E.total Z t)
    {l M : ℕ} {reads : Trace.Space g → Trace.Space g → Prop}
    (logs : BoxLogs g (2 ^ l) M (c.periods (atProjection a hs ((r.d hr).trans π))).choose reads)
    (m : Bool → PeriodMarking (even_two_mul g)) (read : logs.Read m)
    (t : H.Mark) (R : W.E.total.pt s)
    (hR : (model B).exp (Vertical.base F ℂ) (atProjection a hs ((r.d hr).trans π) logs.rootLog) =
      a.pt hs (W.E.p.pt s R))
    (hZ : atMark E.total Z t = b.pt hr ((2 ^ l : ℕ) • R)) :
    let D := AGp.extendBasis (base H) A.b
    let J := ((periodBasis c v a hs W).map (b.d hr)).toMatrix D
    ∃ z : Fin (2 * g) → ℤ,
      (divisionMark E (panelMark c v a hs r hr) (panelMark_integral c v a hs r hr)
        Z L hL hg l t).point (Marking.reduce (2 ^ l) z) = r.pt hr (W.E.p.pt s R) ∧
      ∀ (y : E.total.Lie (base H)) (arc : Bool) (j : Fin (2 * g)), j.val < 2 * g / 2 →
        ((m arc).translate (if arc then J *ᵥ D.equivFun y else fun i => (z i : ℂ))).coord (MvPolynomial.X j) =
          ShortTranslations.affine A.Ω.valᵀ (-(D.equivFun (if arc then y else L t))) j := by
  intro D J
  obtain ⟨x, ⟨hx, hp⟩, _⟩ := MarkedLimits.SharedBox.exists_log
    (atProjection a hs ((r.d hr).trans π)) a hs W R logs.rootLog hR
  let w := b.d hr ((2 ^ l : ℕ) • x)
  have hw : E.total.exp (base H) w = atMark E.total Z t := by
    dsimp only [w]
    rw [← AGp.Cart.pt_exp, map_nsmul, hx, hZ]
  let μ := panelMark c v a hs r hr
  have hm := panelMark_integral c v a hs r hr
  refine ⟨divisionRecord E μ hm (commonCycle hL t w hw), ?_, ?_⟩
  · have eq := commonCycle_point_at μ hm hL hg t w hw l W.E b r comm hr x rfl
    rwa [hx] at eq
  · intro y arc j hj
    have eq := panelMark_sampled c v a hs r hr W b comm A π hg adapt logs m read
      x hp (fun d => if d then y else w) rfl arc j hj
    cases arc with
    | true => exact eq
    | false =>
      have back : A.Ω.valᵀ * J = 1 := by
        rw [panelMark_period c v a hs r hr W b comm A hg]
        exact Basis.toMatrix_mul_toMatrix_flip _ _
      exact commonCycle_generator μ hm hL hg t w hw A (m false) J back j eq

end SectionConjecture.LogBound.AbelianPanel
