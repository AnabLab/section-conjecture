import SectionConjecture.LogBound.PathCoordinates.Substitution

/-!
# The transition on the twisted polynomial lattice

Lemma 14.1 and Lemma 20.2. Composition is exact in each
binary ring, including when the degree exceeds the modulus.
-/

namespace SectionConjecture.LogBound.PathCoordinates

noncomputable section

open Marking ShortTranslations
open scoped Matrix

variable {h n b d : ℕ} {A : Type} [AddCommGroup A]

open MvPolynomial Ranks

/-- Equality on the coefficient register may be tested on the
formal polynomial, over the full binary ring. -/
theorem write_injective :
    Function.Injective (write (ZMod (2 ^ b)) h d) :=
  fun _ _ he => (ShortTranslations.basis (ZMod (2 ^ b)) h d).injective (Subtype.ext he)

namespace Mark

variable {y : A} (a r s : Mark h (2 ^ b) y)
  (χ ψ : (ZMod (2 ^ b))ˣ) (w : ℕ)

/-- Change of paths and of the chosen generator of the Tate
line of weight w. -/
def frame : ShortTranslations.Frame h b :=
  ⟨matrix a.basis r.basis, a.shift r, χ, w⟩

/-- The polynomial rule in the integral basis, including the
twist of the coordinate on the dual line. -/
theorem polynomial (x : Block h d b) :
    write (ZMod (2 ^ b)) h d ((a.frame r χ w).act d x) =
      χ.val ^ w • aeval (a.coords r) (write (ZMod (2 ^ b)) h d x) :=
  (a.frame r χ w).identity x

/-- The transition is independent of intermediate markings
for an arbitrary integral degree cutoff. -/
theorem through (x : Block h d b) :
    (r.frame s ψ w).act d ((a.frame r χ w).act d x) =
      (a.frame s (χ * ψ) w).act d x := by
  apply write_injective
  rw [polynomial, polynomial, polynomial, map_smul, aeval_comp,
    smul_smul, Units.val_mul, mul_pow, mul_comm (ψ.val ^ w)]

/-- The unchanged marking and generator act trivially on
the entire coefficient vector. -/
theorem unchanged (x : Block h d b) : (a.frame a 1 w).act d x = x := by
  have h := a.through a a 1 1 w x
  rw [one_mul] at h
  exact ((a.frame a 1 w).act d).injective h

/-- Return to the original marking with the inverse generator
change. -/
theorem undo (x : Block h d b) :
    (r.frame a χ⁻¹ w).act d ((a.frame r χ w).act d x) = x := by
  rw [through, mul_inv_cancel, unchanged]

end Mark

end
end SectionConjecture.LogBound.PathCoordinates
