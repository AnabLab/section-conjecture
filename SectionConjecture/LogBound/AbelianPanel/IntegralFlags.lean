import SectionConjecture.LogBound.AbelianPanel.IntegralPaths
import SectionConjecture.LogBound.AbelianPanel.IntegralHalf
import SectionConjecture.LogBound.PeriodFlags.MarkedHodgeFlag
import SectionConjecture.LogBound.PeriodFlags.TranslatedMarking
import SectionConjecture.LogBound.TorusSamples.SampledPathFlags

/-!
# Coefficient flags in the two integral path charts

Use a single inverse transpose for all marks. At the arc,
the torsion path fixes the origin of the lattice. The translation
from that origin to the actual sample is made before reading the
coefficient flag and its omitted step.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel.Standard

open JointPlan.Centres JointPlan.Centres.PeriodMarking TorusSamples.Reserved
open PeriodFlags MvPolynomial

variable {H : Hall} {G : AGp (Sp H.E)} {h d : ℕ}
    {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))}
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)} (A : Standard E Z m.betti L) (e : Even h)
    {V : Panel 2 H (Request h d)}

set_option maxHeartbeats 400000 in
/-- The complement of the holomorphic frame is arbitrary. The same
integral numerator works for every subsequent arc evaluation. -/
theorem integral_flags
    (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ))
    (adapt : ∀ w j, (extendBasis (base H) A.b).repr w (holomorphic e j) =
      π (E.p.d (base H) w) j)
    (hg : G.AbVar) (hm : m.Integral) (support : A.support = {i : Fin h | i.val < h / 2})
    (pow : PolynomialPower A.F.P d V) (v : H.Mark) (y : G.Lie (base H))
    (lower : Bool → Fin h → ℂ) (n : ℕ) (hn : n ≠ 0)
    (torsion : n • G.exp (base H) y = 0) :
    let p := integralPaths m hm π (E.p.d (base H) (L v)) y lower n hn torsion
    let ℓ := fun w => (extendBasis (base H) A.b).equivFun (L w)
    let M := (A.Ω⁻¹).valᵀ
    A.Ω.valᵀ * M = 1 ∧
    (V.fiber v).F = ((p.marking e false).coefficients d).mhs.F ∧
    ∀ w : H.Mark, let arc := (p.marking e true).translate (M *ᵥ ℓ w)
      (V.fiber w).F = (arc.coefficients d).mhs.F ∧
      (TorusSamples.Reserved.atOrigin arc ↔ ∀ j : Fin h, j.val < h / 2 → ℓ w j = 0) := by
  intro p ℓ M
  have inv : A.Ω.valᵀ * M = 1 := by
    unfold M
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  obtain ⟨left, right⟩ := A.integral_generators e π adapt hg hm v y lower n hn torsion
  refine ⟨inv, ?_, ?_⟩
  · exact pow.marked_hodge_flag v (p.marking e false) (A.half_drape support v)
      A.Ω.val M (ℓ v) (A.row v) inv left
  · intro w arc
    have letters (j : Fin h) (hj : j.val < h / 2) :
        arc.coord (MvPolynomial.X j) = ShortTranslations.affine A.Ω.valᵀ (-(ℓ w)) j :=
      right w M inv j hj
    exact ⟨pow.marked_hodge_flag w arc (A.half_drape support w)
      A.Ω.val M (ℓ w) (A.row w) inv letters, TorusSamples.Reserved.atOrigin_iff arc A.Ω.val (ℓ w) letters⟩

end SectionConjecture.LogBound.AbelianPanel.Standard
