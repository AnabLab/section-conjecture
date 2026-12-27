import SectionConjecture.LogBound.PathCoordinates.Twist
import SectionConjecture.LogBound.PeriodFlags.AffinePower
import SectionConjecture.LogBound.PeriodFlags.JetBlocks
import SectionConjecture.LogBound.TorusActions.MonomialPins

/-!
# Reading the polynomial block in the marked path frame

For #2720, trmark 7–31. Compare the first-degree transport with the
two path markings at the origin and the individual cycle records.
The resulting formal substitution acts on the entire polynomial block.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open PathCoordinates ShortTranslations

variable {V : Type} [AddCommGroup V] {x : V} {h N : ℕ}

/-- The first row gives the displacement with a minus sign. For the
i-th basis record add the i-th cycle row, since the linear part of
the substitution is the transpose of the cycle block. -/
structure PathPoints (m n : Mark h N x)
    (T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) (ZMod N)) : Prop where
  origin : m.point (fun j => -T (.inl ()) (.inr j)) = n.point 0
  basis : ∀ i : Fin h,
    m.point (fun j => T (.inr i) (.inr j) - T (.inl ()) (.inr j)) = n.point (Pi.single i 1)

theorem PathPoints.coords {m n : Mark h N x}
    {T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) (ZMod N)} (p : PathPoints m n T) :
    jetSubstitution T = m.coords n := by
  refine m.coords_of_points n (T.submatrix Sum.inr Sum.inr)ᵀ
    (fun j => -T (.inl ()) (.inr j)) p.origin ?_
  intro i
  rw [Matrix.mulVec_single_one]
  change m.point (fun j => T (.inr i) (.inr j) + -T (.inl ()) (.inr j)) = _
  simpa only [sub_eq_add_neg] using p.basis i

variable {G H : Hall} {d R l : ℕ} {A : Panel 2 H (Unit ⊕ Fin h)}
    {P : Panel 2 H (Request h d)} {Q : Panel 2 H (Request h (R - 1))}

/-- Project the reduced jet transport on the full input, then change
from ordinary monomials to the falling factorial basis of the marked frame. -/
theorem PolynomialPower.jet_frame (hp : PolynomialPower A d P) (r : Pass G H)
    (ha : (A.pull r).toArithmeticSystem.Integral)
    (u : (Panel.tate 2 H 0).Map A) (hu : u.β = AbelianPanel.inclusion ℚ (Fin h))
    (hJ : ((jetSum (R := R) P Q).pull r).toArithmeticSystem.Integral)
    (hQ : (Q.pull r).toArithmeticSystem.Integral)
    (s t : G.Mark) (q : G.Route (G.loc s) (G.loc t))
    (m n : Mark h (2 ^ l) x) (χ : (ZMod (2 ^ l))ˣ) (weight : ℕ)
    (pts : PathPoints m n (GeneralLinearGroup.map (PadicInt.toZModPow l) (ha.trZ s t q)).val)
    (y : Ix h d R → ZMod (2 ^ l)) :
    χ.val ^ weight • fromMonomial (ZMod (2 ^ l)) h d
      (fun j => ((GeneralLinearGroup.map (PadicInt.toZModPow l) (hJ.trZ s t q)).val *ᵥ y)
        (.inl j)) =
      (m.frame n χ weight).act d (fromMonomial (ZMod (2 ^ l)) h d (fun j => y (.inl j))) := by
  have hP := hp.integral_pull r ha
  rw [jetSum_trZ_inl r hJ hP hQ s t q (PadicInt.toZModPow l) y]
  exact hp.frame_transport r ha u hu s t q l hP (m.frame n χ weight)
    pts.coords.symm (fun j => y (.inl j))

end SectionConjecture.LogBound.PeriodFlags
