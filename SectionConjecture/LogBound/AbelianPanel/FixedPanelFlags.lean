import SectionConjecture.LogBound.AbelianPanel.FixedPanelRead
import SectionConjecture.LogBound.AbelianPanel.IntegralFlags

/-!
# Prescribed box markings in the integral comparison

The integer on the common path is fixed before the arc is sampled.
Its reduction names the actual long root. The translated coefficient
flags agree with the ones used by the factorial comparison, including
the vanishing test for the omitted step.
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

open PeriodFlags TorusSamples.Reserved Groups

include comm in
set_option maxHeartbeats 400000 in
theorem panelMark_fixed_flags (hg : Y.AbVar)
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
    (hZ : atMark E.total Z t = b.pt hr ((2 ^ l : ℕ) • R))
    (support : A.support = {i : Fin (2 * g) | i.val < 2 * g / 2})
    {d : ℕ} {V : Panel 2 H (Request (2 * g) d)} (pow : PolynomialPower A.F.P d V) :
    let D := AGp.extendBasis (base H) A.b
    let J := ((periodBasis c v a hs W).map (b.d hr)).toMatrix D
    ∃ z : Fin (2 * g) → ℤ,
      (divisionMark E (panelMark c v a hs r hr) (panelMark_integral c v a hs r hr)
        Z L hL hg l t).point (Marking.reduce (2 ^ l) z) = r.pt hr (W.E.p.pt s R) ∧
      (V.fiber t).F = (((m false).translate (fun i => (z i : ℂ))).coefficients d).mhs.F ∧
      ∀ w : H.Mark, let ℓ := D.equivFun (L w)
        let arc := (m true).translate (J *ᵥ ℓ)
        (V.fiber w).F = (arc.coefficients d).mhs.F ∧
        (atOrigin arc ↔ ∀ j : Fin (2 * g), j.val < 2 * g / 2 → ℓ j = 0) := by
  intro D J
  obtain ⟨z, root, letters⟩ := panelMark_fixed c v a hs r hr W b comm A π hg adapt hL
    logs m read t R hR hZ
  have inv : A.Ω.valᵀ * J = 1 := by
    rw [panelMark_period c v a hs r hr W b comm A hg]
    exact Basis.toMatrix_mul_toMatrix_flip _ _
  refine ⟨z, root, ?_, ?_⟩
  · exact pow.marked_hodge_flag t ((m false).translate (fun i => (z i : ℂ)))
      (A.half_drape support t) A.Ω.val J (D.equivFun (L t)) (A.row t) inv (letters (L t) false)
  · intro w ℓ arc
    have eq (j : Fin (2 * g)) (hj : j.val < 2 * g / 2) :
        arc.coord (X j) = ShortTranslations.affine A.Ω.valᵀ (-ℓ) j :=
      letters (L w) true j hj
    exact ⟨pow.marked_hodge_flag w arc (A.half_drape support w)
      A.Ω.val J ℓ (A.row w) inv eq, atOrigin_iff arc A.Ω.val ℓ eq⟩

end SectionConjecture.LogBound.AbelianPanel
