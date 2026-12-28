import SectionConjecture.LogBound.SeedEstimates.IntegralColumns
import SectionConjecture.LogBound.SeedEstimates.GeometricCoordinates

/-!
# Rational entries in both directions of the integral display

Read the fixed unimodular basis on the actual column labels before
applying the two gauge comparisons.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid PadCalculus
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds
open ScalarCopy.Labels (columns)

variable {m : FI}

private theorem int_fixed (z : ℤ) : ∀ᵂ M, (z : ★ℤ) = ☆z := by
  induction z using Int.induction_on with
  | zero =>
    eventually M =>
    rw [Int.cast_zero]
    transfer
    rfl
  | succ n ih =>
    eventually M =>
    rw [Int.cast_add, Int.cast_one, ‡ih]
    transfer
    rfl
  | pred n ih =>
    eventually M =>
    rw [Int.cast_sub, Int.cast_one, ‡ih]
    transfer
    rfl

local notation "J" => Ix.E (columns m)

private theorem ordered_entry (g : GL m.α ℤ) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype J] [DecidableEq J] (j : m.α ≃ J), Coordinates m j →
      ∀ a b, (tableIntegral (m := m) g).val (j a) (j b) = (g.val a b : ★ℤ) := by
  have entry (x : m.α × m.α) :
      ∀ᵂ M, ∀ [IndexWorld M] [Fintype J] [DecidableEq J] (j : m.α ≃ J), Coordinates m j →
        (tableIntegral (m := m) g).val (j x.1) (j x.2) = (g.val x.1 x.2 : ★ℤ) := by
    eventually M =>
    intro _ _ _ j hj
    rw [tableIntegral, ‡(asGL_val ℤ), asMat_apply, ‡(int_fixed (g.val x.1 x.2))]
    have h := hj.2 x.1
    have k := hj.2 x.2
    unfold columns at *
    transfer +merge [h, k]
    have hh := eq_of_heq (Sigma.mk.inj h).2
    have kk := eq_of_heq (Sigma.mk.inj k).2
    rw [hh, kk]
  have all := Filter.eventually_all.mpr entry
  eventually M =>
  intro _ _ _ j hj a b
  exact ‡all (a,b) j hj

theorem table_casts (g : GL m.α ℤ) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype J] [DecidableEq J] {I : Type}
      [Fintype I] [DecidableEq I] (j : m.α ≃ J) (e : m.α ≃ I), Coordinates m j →
      let f := toTable (m := m) g (j.symm.trans e).symm
      let b := fromTable (m := m) g (j.symm.trans e).symm
      f.map zReal =
        ((g.val.map (Int.castRingHom ℚ)).submatrix j.symm e.symm).map (Rat.castHom (★ℝ)) ∧
      b.map zReal =
        ((g⁻¹.val.map (Int.castRingHom ℚ)).submatrix e.symm j.symm).map (Rat.castHom (★ℝ)) := by
  eventually M =>
  intro _ _ _ I _ _ j e hj f b
  have entr := ‡(ordered_entry (m := m) g) j hj
  have rev := ‡(ordered_entry (m := m) g⁻¹) j hj
  have inv : (tableIntegral (m := m) g)⁻¹ = tableIntegral (m := m) g⁻¹ := by
    unfold tableIntegral
    rw [‡(asGL_inv ℤ)]
    congr 1
    unfold columns
    transfer +merge
    rfl
  constructor
  · unfold f toTable
    rw [mul_basisMap]
    ext i k
    obtain ⟨i,rfl⟩ := j.surjective i
    obtain ⟨k,rfl⟩ := e.surjective k
    simp [entr]
  · unfold b fromTable
    rw [inv, basisMap_mul]
    ext i k
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨k,rfl⟩ := j.surjective k
    simp [rev]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
