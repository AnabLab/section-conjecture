import SectionConjecture.LogBound.PathCoordinates.Twist
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Marking the division fibre of a split torus

The same primitive root is used for all variables in Lemma `lem:pathdivision`.
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open Marking PathCoordinates
open scoped Matrix

variable {K : Type} [Field K] {h n : ℕ} [NeZero n] {ζ : Kˣ}

/-- Cycle group in the coordinates of the torus. -/
abbrev Points (h : ℕ) (K : Type) [Field K] := Fin h → Additive Kˣ

/-- All torsion coordinates with a single chosen generator. -/
def roots (h : ℕ) (hζ : IsPrimitiveRoot ζ n) : Basis h n (Points h K) where
  map :=
    { toFun := fun z i => Additive.ofMul (ζ ^ (z i).val)
      map_zero' := by
        funext i
        change Additive.ofMul (ζ ^ (0 : ZMod n).val) = 0
        rw [ZMod.val_zero, pow_zero]
        rfl
      map_add' := by
        intro x y
        funext i
        exact congrArg Additive.ofMul
          ((AddChar.zmodChar n hζ.pow_eq_one).map_add_eq_mul (x i) (y i)) }
  inj := by
    intro x y hxy
    funext i
    exact ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (congrArg Additive.toMul (congrFun hxy i)))
  onto := by
    intro x hx
    have step (i : Fin h) : ∃ j : ZMod n, ζ ^ j.val = (x i).toMul := by
      have e : (x i).toMul ^ n = 1 := congrArg Additive.toMul (congrFun hx i)
      obtain ⟨j, hj, he⟩ := hζ.eq_pow_of_mem_rootsOfUnity e
      exact ⟨j, by simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hj] using he⟩
    choose z hz using step
    exact ⟨z, funext fun i => congrArg Additive.ofMul (hz i)⟩

/-- Actual torus roots define a path mark. -/
def marking (hζ : IsPrimitiveRoot ζ n) {y : Points h K} (r : Points h K)
    (hr : n • r = y) : Mark h n y := ⟨r, hr, roots h hζ⟩

end
end SectionConjecture.LogBound.TorusActions
