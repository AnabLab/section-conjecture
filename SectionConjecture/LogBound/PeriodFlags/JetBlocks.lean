import SectionConjecture.LogBound.PeriodFlags.JetIntegral
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths

/-!
# The integral blocks of untwisted jet transport

For #2720, trmark 7–31. The multiplicity panel has Tate exponent zero. Its action is the identity
on the request index, so each copy of the second panel moves separately.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Matrix

variable {G H : Hall} {h d R : ℕ}
    {P : Panel 2 H (Request h d)} {Q : Panel 2 H (Request h (R - 1))}
    (r : Pass G H)
    (hJ : ((jetSum (R := R) P Q).pull r).toArithmeticSystem.Integral)
    (hP : (P.pull r).toArithmeticSystem.Integral)
    (hQ : (Q.pull r).toArithmeticSystem.Integral)
    (s t : G.Mark) (q : G.Route (G.loc s) (G.loc t))

/-- Uniqueness of integral lifts identifies the transport of the whole
sum with the two lifts in their original bases. -/
theorem jetSum_trZ :
    hJ.trZ s t q =
      glSum (hP.trZ s t q, glTens ((1 : GL (Request h d) ℤ_[2]), hQ.trZ s t q)) := by
  apply ArithmeticSystem.Integral.up_injective
  rw [hJ.up_trZ, map_glSum, map_glTens, map_one, hP.up_trZ, hQ.up_trZ]
  change glSum ((P.pull r).tr s t q,
      glTens ((ArithmeticSystem.powers 2 H (Request h d) 0).tr
        (r.lift s) (r.lift t) (r.sendLift s t q), (Q.pull r).tr s t q)) = _
  rw [ArithmeticSystem.powers_tr, zpow_zero, map_one]

variable {S : Type} [CommRing S] (σ : ℤ_[2] →+* S)

/-- The same two blocks after reduction to any digit ring. -/
theorem map_jetSum_trZ :
    GeneralLinearGroup.map σ (hJ.trZ s t q) =
      glSum (GeneralLinearGroup.map σ (hP.trZ s t q),
        glTens ((1 : GL (Request h d) S), GeneralLinearGroup.map σ (hQ.trZ s t q))) := by
  rw [jetSum_trZ r hJ hP hQ s t q, map_glSum, map_glTens, map_one]

variable (y : Ix h d R → S)

include hQ in
/-- The polynomial projection is independent of the coefficient input. -/
theorem jetSum_trZ_inl :
    (fun j => ((GeneralLinearGroup.map σ (hJ.trZ s t q)).val *ᵥ y) (.inl j)) =
      (GeneralLinearGroup.map σ (hP.trZ s t q)).val *ᵥ (fun j => y (.inl j)) := by
  simp only [map_jetSum_trZ r hJ hP hQ s t q σ, glSum_val, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, add_zero, Function.comp_def, Sum.elim_inl]

include hP in
/-- The coefficient projection has the same multiplicity as the original sum. -/
theorem jetSum_trZ_inr :
    (fun j => ((GeneralLinearGroup.map σ (hJ.trZ s t q)).val *ᵥ y) (.inr j)) =
      (glTens ((1 : GL (Request h d) S), GeneralLinearGroup.map σ (hQ.trZ s t q))).val *ᵥ
        (fun j => y (.inr j)) := by
  simp only [map_jetSum_trZ r hJ hP hQ s t q σ, glSum_val, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, zero_add, Function.comp_def, Sum.elim_inr]

/-- The identity on the first tensor factor prevents mixing of copies. -/
theorem jet_copy_mulVec {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (g : GL J S) (x : I × J → S) (i : I) :
    (fun j => ((glTens ((1 : GL I S), g)).val *ᵥ x) (i, j)) =
      g.val *ᵥ (fun j => x (i, j)) := by
  funext j
  simp only [glTens_val, Units.val_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

include hP in
/-- Read the transported coefficient block at a single request. -/
theorem jetSum_trZ_copy (i : Request h d) :
    (fun j => ((GeneralLinearGroup.map σ (hJ.trZ s t q)).val *ᵥ y) (.inr (i, j))) =
      (GeneralLinearGroup.map σ (hQ.trZ s t q)).val *ᵥ (fun j => y (.inr (i, j))) := by
  have e := congrArg (fun z : Request h d × Request h (R - 1) → S => fun j => z (i, j))
    (jetSum_trZ_inr r hJ hP hQ s t q σ y)
  exact e.trans (jet_copy_mulVec _ _ i)

end SectionConjecture.LogBound.PeriodFlags
