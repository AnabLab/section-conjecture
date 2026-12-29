import SectionConjecture.LogBound.AbelianPanel.IntegralStandard
import SectionConjecture.LogBound.AbelianPanel.MarkPanel

/-!
# An integral panel with prescribed index set

Keep the logarithm and section of the original chart. Its Betti basis
fixes the number of columns in the integral marking.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix Groups Geo
open OAI.AlgebraicGeometry.ZilberPink

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))} {h : ℕ}
    {a : Basis (Fin h) ℚ ((single G.alg).HB (base H) ℚ 1)}
    {L : C(H.Mark, E.total.Lie (base H))}

/-- The integral marking of the same panel used for logarithmic jets.
The last equality identifies its relative invariant columns. -/
def Standard.Calibrated (A : Standard E Z a L) (hg : G.AbVar) : Prop :=
  letI := ExpTheory.assembled
  letI := hg.toGood.connected (base H)
  ∃ m : G.Mark (base H) (Fin h), m.Integral ∧ a = m.betti ∧
    A.F.m.Lattice ∧ A.F.P.toArithmeticSystem.Integral ∧
      ∀ j, pullN 1 (extensionMap E Z) (A.F.c (.inr j)) = relativeInvariant (A.b.coord j) Z

/-- Choose an integral marking on the given number of columns before
any pullback or choice of a polynomial power. -/
theorem calibrated_standard (hg : G.AbVar) (hu : E.Universal)
    (a : Basis (Fin h) ℚ ((single G.alg).HB (base H) ℚ 1))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) :
    ∃ (a' : Basis (Fin h) ℚ ((single G.alg).HB (base H) ℚ 1))
      (A' : Standard E Z a' L), A'.Calibrated hg := by
  letI := ExpTheory.assembled
  letI := hg.toGood.connected (base H)
  have marks := hg.exists_mark_dim (base H)
  have size : 2 * G.dim = h := by
    obtain ⟨m, -⟩ := marks
    simpa only [Fintype.card_fin] using
      (finrank_eq_card_basis m.betti).symm.trans (finrank_eq_card_basis a)
  rw [size] at marks
  obtain ⟨m, hm⟩ := marks
  obtain ⟨A', lat, integral, hc⟩ := integral_standard E Z hg hu m hm L hL
  exact ⟨m.betti, A', m, hm, rfl, lat, integral, hc⟩

end SectionConjecture.LogBound.AbelianPanel
