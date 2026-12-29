import SectionConjecture.LogBound.TorusCovariance.Dual
import SectionConjecture.LogBound.RegisterMatch.Labels
import SectionConjecture.LogBound.ScalarSteps.CalendarFlags

/-!
# Measured digits as the two strings of scalar characters

Sections 18 and 21 and the scalar junction in the appendix. A measured
complex digit determines two ordinary characters. Use the same pairing
on both components so the inverse transpose action on the digits gives
exactly the contragredient action on the full wire labels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.RegisterMatch

open OAI.NumberTheory.Transcendence Schanuel PadicSchanuel Polylogarithm
open Matrix JointFlags

variable {b : ℕ} {I : Type} [Fintype I]

/-- Evaluate a modular row on a column with the standard character. -/
def rowCharacter (x : I → Bits b) : AddChar (I → Bits b) ℂ where
  toFun y := ZMod.stdAddChar (x ⬝ᵥ y)
  map_zero_eq_one' := by rw [dotProduct_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' _ _ := by rw [dotProduct_add, AddChar.map_add_eq_mul]

/-- Every character has exactly one such row, including for the empty list. -/
def rowCharacters (b : ℕ) (I : Type) [Fintype I] :
    (I → Bits b) ≃+ AddChar (I → Bits b) ℂ := by
  classical
  let f : (I → Bits b) →+ AddChar (I → Bits b) ℂ :=
    AddMonoidHom.mk' rowCharacter fun x y => by
      refine AddChar.ext _ _ fun z => ?_
      change ZMod.stdAddChar ((x + y) ⬝ᵥ z) =
        ZMod.stdAddChar (x ⬝ᵥ z) * ZMod.stdAddChar (y ⬝ᵥ z)
      rw [add_dotProduct, AddChar.map_add_eq_mul]
  refine AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro x y h
    funext j
    have eq := congrArg (fun z : AddChar (I → Bits b) ℂ => z (Pi.single j 1)) h
    change ZMod.stdAddChar (x ⬝ᵥ Pi.single j 1) = ZMod.stdAddChar (y ⬝ᵥ Pi.single j 1) at eq
    simpa only [dotProduct_single, mul_one] using ZMod.injective_stdAddChar eq
  · exact (AddChar.card_eq (α := I → Bits b)).symm

/-- False selects the first entry and true selects the second. -/
def digitRows (b : ℕ) (I : Type) : ComplexDigits b I ≃+ (Bool → I → Bits b) where
  toFun x j i := if j then (x i).2 else (x i).1
  invFun x i := (x false i, x true i)
  left_inv _ := rfl
  right_inv _ := by funext j i; cases j <;> rfl
  map_add' _ _ := by funext j i; cases j <;> rfl

/-- The measured alphabet is precisely two copies of the *full* dual.
Restriction to the smaller register is a separate map. -/
def digitLabels (b : ℕ) (I : Type) [Fintype I] :
    ComplexDigits b I ≃+ Labels (I → Bits b) Bool :=
  (digitRows b I).trans (AddEquiv.piCongrRight fun _ => rowCharacters b I)

/-- Exact agreement with the label permutation of the scalar product. -/
theorem digitLabels_dual {s : Shape} (g : GL s.Wire (Bits b)) (x : ComplexDigits b s.Wire) :
    digitLabels b s.Wire (ComplexDigits.dual g x) =
      TorusCovariance.dual Bool s (2 ^ b) g (digitLabels b s.Wire x) := by
  funext j
  refine AddChar.ext _ _ fun z => ?_
  have coord : digitRows b s.Wire (ComplexDigits.dual g x) j =
      (g⁻¹).valᵀ *ᵥ digitRows b s.Wire x j := by cases j <;> rfl
  change ZMod.stdAddChar (digitRows b s.Wire (ComplexDigits.dual g x) j ⬝ᵥ z) =
    ZMod.stdAddChar (digitRows b s.Wire x j ⬝ᵥ ((g⁻¹).val *ᵥ z))
  rw [coord, dotProduct_comm, dotProduct_transpose_mulVec]

end SectionConjecture.LogBound.RegisterMatch
