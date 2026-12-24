import SectionConjecture.LogBound.PolynomialCopies.Returns
import SectionConjecture.LogBound.TorusActions.Copies

/-!
# Change of markings in the repeated coordinates

Lemma 20.2 and Addendum `prop:L202` (2). All repeated
logarithms use the same underlying root and generator.
-/

namespace SectionConjecture.LogBound.PolynomialFrames

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
  (s : Shape) (h : 1 < s.D) (y : s.Y)

open Matrix TorusActions PolynomialCopies
variable (x : s.S → A) (D : I → s.Pin → A)

variable {Y : Type} (z : Y) (a : A) (b : Y → A)

omit [DecidableEq I] in
/-- The repeated logarithms have identical offsets. The differences
acquire one copy of the generator change. -/
theorem scaled (P : I → MvPolynomial Y A) :
    aeval (toric a (b ∘ fold z I)) (PolynomialCopies.join z P) =
      a • PolynomialCopies.join z (fun i => aeval (toric a b) (P i)) := by
  apply interchange
  · intro j
    simp [toric, fold]
  · intro i
    simp [toric, fold, mul_sub]

omit [DecidableEq I] in
/-- Lowering the offset by one cancels the factor contributed by
the repeated logarithm. No invertibility is needed for this identity. -/
theorem exponent (P : I → MvPolynomial Y A) (m : ℕ) (hm : 1 ≤ m) :
    a ^ (m - 1) • aeval (toric a (b ∘ fold z I)) (PolynomialCopies.join z P) =
      PolynomialCopies.join z (fun i => a ^ m • aeval (toric a b) (P i)) := by
  rw [scaled, smul_smul, ← pow_succ, Nat.sub_add_cancel hm, common]

end
end SectionConjecture.LogBound.PolynomialFrames
