import SectionConjecture.LogBound.PeriodFlags.SignedPathGenerators
import SectionConjecture.LogBound.AbelianPanel.Standard
import SectionConjecture.LogBound.AbelianPanel.DivisionRecord
import SectionConjecture.LogBound.AbelianPanel.Span

/-!
# Reading the signed column of a standard abelian panel

The period entry is determined by the chosen integral Betti cycle.
Matching that cycle and the projected logarithm in the given Lie
coordinates suffices to compare the marking with the relative panel.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel.Standard

open JointPlan.Centres JointPlan.Centres.PeriodMarking TorusSamples.Reserved

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ}
    {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))}
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)} (A : Standard E Z m.betti L)

set_option maxHeartbeats 400000 in
theorem cycle_entry (hg : G.AbVar) (hm : m.Integral) (i j : Fin h) :
    A.Ω.val i j = (extendBasis (base H) A.b).repr
      (E.liftZ (base H) (m.int hm (Pi.single i 1))).val j := by
  have eq := integral_lift_period E m hm hg A.absolute A.b.coord A.match_d (Pi.single i 1) j
  rw [extend_coord, Basis.coord_apply] at eq
  simpa [Pi.single_apply, apply_ite, mul_ite] using eq

variable (e : Even h) (π : G.Lie (base H) →ₗ[ℂ] (Fin (h / 2) → ℂ))
    (adapt : ∀ (w : E.total.Lie (base H)) j,
      (extendBasis (base H) A.b).repr w (holomorphic e j) = π (E.p.d (base H) w) j)

include adapt in
theorem holomorphic_column (hg : G.AbVar) (hm : m.Integral)
    (B : (Fin h → ℝ) ≃ₗ[ℝ] (Fin (h / 2) → ℂ))
    (cycles : ∀ i, π (m.int hm (Pi.single i 1)).val = B (Pi.single i 1))
    (i : Fin h) (j : Fin (h / 2)) :
    A.Ω.val i (holomorphic e j) = B (Pi.single i 1) j := by
  rw [A.cycle_entry hg hm, adapt, E.d_liftZ, cycles]

open MvPolynomial

include adapt in
set_option maxHeartbeats 400000 in
theorem path_generator (hg : G.AbVar) (hm : m.Integral) (p : Paths h)
    (arc : Bool) (v : H.Mark)
    (cycles : ∀ i, π (m.int hm (Pi.single i 1)).val = p.basis arc (Pi.single i 1))
    (cal : ∀ j, π (E.p.d (base H) (L v)) j = if arc then 0 else p.log false j)
    (j : Fin h) (hj : j.val < h / 2) :
    (p.marking e arc).coord (MvPolynomial.X j) =
      ShortTranslations.affine A.Ω.valᵀ (-((extendBasis (base H) A.b).equivFun (L v))) j := by
  rw [signed_affine]
  exact p.signed_generator e arc A.Ω.val _ (A.holomorphic_column e π adapt hg hm _ cycles)
    (fun i => (adapt (L v) i).trans (cal i)) j hj

include adapt in
set_option maxHeartbeats 400000 in
/-- At a displaced arc sample the torsion marking has already removed
the initial logarithm. Translate by the remaining cycle displacement
to obtain the signed column at this mark. -/
theorem sampled_arc_generator (hg : G.AbVar) (hm : m.Integral) (p : Paths h) (v : H.Mark)
    (cycles : ∀ i, π (m.int hm (Pi.single i 1)).val = p.basis true (Pi.single i 1))
    (M : Matrix (Fin h) (Fin h) ℂ) (inv : A.Ω.valᵀ * M = 1)
    (j : Fin h) (hj : j.val < h / 2) :
    let ℓ := (extendBasis (base H) A.b).equivFun (L v)
    aeval (fun i => MvPolynomial.X i - MvPolynomial.C ((M *ᵥ ℓ) i)) ((p.marking e true).coord (MvPolynomial.X j)) =
      ShortTranslations.affine A.Ω.valᵀ (-ℓ) j := by
  intro ℓ
  have eq := p.signed_generator e true A.Ω.val 0
    (A.holomorphic_column e π adapt hg hm _ cycles) (fun _ => rfl) j hj
  rw [signed_affine]
  simpa only [Pi.zero_apply, zero_add] using translate_signed inv 0 ℓ j _ eq

end SectionConjecture.LogBound.AbelianPanel.Standard
