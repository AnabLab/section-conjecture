import SectionConjecture.LogBound.PolynomialCopies.Variables

/-!
# An actual pinned shape with room for all inputs

Section 16 (`sec:merge`) and §18 (`sec:code4`). The degree
bound goes up by one and the offset goes down by one. The
logarithmic variables, scalar inputs and outputs stay fixed.
-/

namespace SectionConjecture.LogBound.PolynomialCopies

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
  (s : Shape) (h : 1 < s.D) (y : s.Y)

/-- The pinned scalar model with each extra coordinate selected
at the same argument as the anchor. The manuscript uses D = R > d > 0. -/
abbrev model (I : Type) [Fintype I] [DecidableEq I] : Shape where
  Q := s.Q
  Y := s.Y ⊕ I
  S := s.S
  O := s.O
  sel := s.sel ∘ fold y I
  R := s.R
  d := s.d + 1
  D := s.D - 1
  D_pos := by omega
  poly_le := by
    have := s.poly_le
    omega
  index := s.index
  index_pos := s.index_pos
  index_le := s.index_le

/-- The first partial derivative in a single new variable. -/
def axis {Y : Type} (d : ℕ) (i : I) : Mon (Y ⊕ I) (d + 1) :=
  ⟨Finsupp.single (.inr i) 1, by rw [Finsupp.degree_single]; exact Nat.le_add_left 1 d⟩

omit [Fintype I] in
/-- These operations are at distinct entries of the code. -/
theorem distinct {Y : Type} (d : ℕ) : Function.Injective (axis (Y := Y) (I := I) d) := by
  intro i j he
  have hx : (Finsupp.single (Sum.inr i : Y ⊕ I) 1 : _ →₀ ℕ) = Finsupp.single (.inr j) 1 :=
    congrArg Mon.val he
  by_contra h
  have hh := DFunLike.congr_fun hx (.inr i)
  simp [h] at hh

/-- A first derivative on the enlarged model uses the original
polylogarithm order. -/
theorem order (i : I) :
    (model s h y I).level (.inr (axis s.d i)) = s.D := by
  change s.D - 1 + (Finsupp.single (Sum.inr i : s.Y ⊕ I) (1 : ℕ)).degree = _
  rw [Finsupp.degree_single]
  omega

end
end SectionConjecture.LogBound.PolynomialCopies
