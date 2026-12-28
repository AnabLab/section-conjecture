import SectionConjecture.LogBound.PolynomialCopies.Inputs

/-!
# A polynomial model for prescribed centred Taylor columns

Give the contribution from the scalar inputs by a linear map and one
multiplier for each copy. The resulting operator uses exactly the same
first Hasse derivatives as the packed arithmetic code.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PolynomialCopies

open OAI.NumberTheory.Transcendence PolyAction Matrix MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {I : Type} [Fintype I] [DecidableEq I] (s : Shape) (h : 1 < s.D) (y : s.Y)
    (P : s.O → (s.S → ℂ) →ₗ[ℂ] MvPolynomial s.Q ℂ) (M : s.O → I → MvPolynomial s.Q ℂ)

local notation "T" => model s h y I

/-- The scalar columns and the copy columns placed at their prescribed axes. -/
def columnLifts : (T).Lifts ℂ :=
  fun o => Sum.elim (fun j => P o (Pi.single j 1)) (Function.extend (axis s.d) (M o) 0)

/-- The packed list is zero off the selected axes. -/
theorem columnLifts_supported : Supported s h y (columnLifts s h y P M) := by
  intro o j off
  exact Function.extend_apply' (f := axis (Y := s.Y) s.d) (M o) 0 j off

/-- Reading a selected axis recovers the original multiplier. -/
theorem columnLifts_axis (o : s.O) (i : I) :
    columnLifts s h y P M o (.inr (axis s.d i)) = M o i :=
  (distinct s.d).extend_apply _ _ _

/-- The separate degree bounds imply the degree bound of every packed column. -/
theorem columnLifts_low (p : ∀ o j, (P o (Pi.single j 1)).totalDegree < s.index j)
    (m : ∀ o i, (M o i).totalDegree < s.D) : (T).Low (columnLifts s h y P M) := by
  rintro o (j | j)
  · exact p o j
  · by_cases e : ∃ i : I, axis (Y := s.Y) s.d i = j
    · obtain ⟨i, rfl⟩ := e
      rw [columnLifts_axis, order]
      exact m o i
    · rw [columnLifts_supported s h y P M o j e, totalDegree_zero]
      exact (T).level_pos _

private theorem basis_sum {V Q : Type} [Fintype V] [DecidableEq V]
    (f : (V → ℂ) →ₗ[ℂ] MvPolynomial Q ℂ) (x : V → ℂ) :
    ∑ j, C (x j) * f (Pi.single j 1) = f x := by
  have id : ∑ j, x j • Pi.single j (1 : ℂ) = x := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [Pi.single_apply, Ne.symm ne]
    · simp
  simpa only [map_sum, map_smul, smul_eq_C_mul] using congrArg f id

/-- Evaluate the lifted linear combination on the unpacked inputs. -/
theorem columnLifts_effect (x : s.S → ℂ) (D : I → s.Pin → ℂ) (o : s.O) :
    (T).applyOp (columnLifts s h y P M) o (inputs s h y x D) =
      P o x + ∑ i, M o i * rename s.sel (fromCoeffs (D i)) := by
  rw [Shape.applyOp, polynomial_input, evaluate s h y (columnLifts_supported s h y P M)]
  refine congrArg₂ (· + ·) (basis_sum (P o) x) ?_
  exact Finset.sum_congr rfl fun i _ => by rw [columnLifts_axis]

/-- Each output coefficient is read from the same lifted linear combination. -/
theorem columnLifts_cross (x : s.S → ℂ) (D : I → s.Pin → ℂ) (j : s.Out) :
    ((T).cross (columnLifts s h y P M) *ᵥ inputs s h y x D) j =
      coeff j.2.val (P j.1 x + ∑ i, M j.1 i * rename s.sel (fromCoeffs (D i))) := by
  rw [Shape.cross_mulVec, columnLifts_effect]

end SectionConjecture.LogBound.PolynomialCopies
