import SectionConjecture.LogBound.AbelianPanel.IntegralCalibration
import SectionConjecture.LogBound.AbelianPanel.PointTransport
import SectionConjecture.LogBound.PeriodFlags.AffinePower

/-!
# The fixed boundary and the target lattice of a division route

For #2720, relativepaths 23–53. The boundary is fixed in the marked
integral transport. The logarithm and the cycle marking give an actual
integral Betti basis at the target, as required by the finite comparison.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell AGp Module

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ}

/-- The first column of the original framed panel is fixed on every
arithmetic route, before reduction to any finite level. -/
theorem Framed.fixed_boundary {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {a : Basis (Fin h) ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis (Fin h) H.E ((single G.alg).HN 1)}
    (F : Framed Y a d) (hg : G.AbVar) (hA : F.P.toArithmeticSystem.Integral)
    (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t)) :
    ∀ j, (hA.trZ s t q).val j (.inl ()) = if j = .inl () then 1 else 0 := by
  obtain ⟨u, hu, _⟩ := F.boundary_inclusion hg
    (unit_arithmetic (m := pointMark H) (pointMark_apply H) (compatible_point H))
  have fixed : ∀ ha : (F.P.pull (Pass.id H)).toArithmeticSystem.Integral,
      ∀ j, (ha.trZ s t q).val j (.inl ()) = if j = .inl () then 1 else 0 := by
    intro ha j
    exact PeriodFlags.boundary_column (Pass.id H) ha u hu s t q (RingHom.id ℤ_[2]) j
  rw [Panel.pull_id] at fixed
  exact fixed hA

/-- Any logarithm of the lifted endpoint at the target suffices to
exhibit the integral basis. The finite comparison only uses its freeness. -/
def divisionTargetBasis [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    (E : G.VecExt) (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A))) (t : H.Mark)
    (L : E.total.Lie (base H)) (hL : E.total.exp (base H) L = atMark E.total Z t)
    (hg : G.Good) :
    Basis (Unit ⊕ Fin h) ℤ ((relative (E.p.pt _ Z)).HB (H.seat (H.loc t)) ℤ 1) :=
  (integral_log_basis E Z t L hL hg (integral_absolute_basis m hm).choose).choose

end SectionConjecture.LogBound.AbelianPanel
