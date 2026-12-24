import SectionConjecture.LogBound.ShortTranslations.Reframe

/-!
# Changing the marking on the polynomial register

Lemma 20.2 (`lem:nominated`), Addendum `lem:digits` and `prop:L202`. Keep the arithmetic twist over the entire binary ring.
-/

namespace SectionConjecture.LogBound.ShortTranslations

noncomputable section

open Ranks DigitBlocks
variable {h d b l w : ℕ}
open MvPolynomial

variable {R : Type} [CommRing R]
variable {m n : ℕ}

/-- An affine change of the cycle coordinates together with
the change of the Tate generator. The vector is the common
division minus the arc division in the common basis. -/
structure Frame (h b : ℕ) where
  U : (Matrix (Fin h) (Fin h) (ZMod (2 ^ b)))ˣ
  c : Fin h → ZMod (2 ^ b)
  χ : (ZMod (2 ^ b))ˣ
  weight : ℕ

namespace Frame

variable (f : Frame h b)

/-- The induced automorphism of the polynomial coefficient
block, transporting from the common to the arc coordinates. -/
def act (d : ℕ) : AddAut (Block h d b) :=
  (transition f.U.val f.U.inv f.c f.U.val_inv (f.χ ^ f.weight) d).toAddEquiv

/-- The full substitution with the arithmetic twist. -/
theorem identity (x : Block h d b) :
    write (ZMod (2 ^ b)) h d (f.act d x) =
      f.χ.val ^ f.weight • aeval (affine f.U.val f.c) (write (ZMod (2 ^ b)) h d x) := by
  rw [← Units.val_pow_eq_pow_val]
  exact write_transition f.U.val f.U.inv f.c f.U.val_inv (f.χ ^ f.weight) x

/-- The constant in the arc frame is the twisted evaluation
at the actual displacement, with no dependence on U. -/
theorem entry (x : Block h d b) :
    f.act d x (origin h d) = f.χ.val ^ f.weight * value f.c x := by
  rw [← constant (f.act d x), identity, smul_eq_C_mul,
    map_mul, eval_C, constant_affine, eval_write]

/-- On a digit interval the pullback of the arc test
uses the common row at ν. Only the width of the interval needs
to be visible in the requested digits. -/
theorem preimage (ν : Request h d) (hc : Agrees m ν f.c)
    (hl : l ≤ n) (hn : n ≤ b) (hm : n - l ≤ m) (x : Block h d b) :
    f.act d x ∈ deep _ l ∧ row (origin h d) b (f.act d x) ∈ deep _ n ↔
      x ∈ deep _ l ∧ row ν b x ∈ deep _ n := by
  rw [Coefficients.row_origin]
  exact transfer hc hl hn hm (f.χ.isUnit.pow _) (f.act d) x (f.entry x)

end Frame

end
end SectionConjecture.LogBound.ShortTranslations
