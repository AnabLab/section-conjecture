import SectionConjecture.PartI.JetSchemes.Orders
import Mathlib.RingTheory.Norm.Transitivity

/-! # Negativity over an algebraic extension of the function field -/

open scoped IntermediateField
open KaehlerDifferential TauCeti AlgebraicGeometry

namespace SectionConjecture.LogDifferential

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]

/-- Integrality over the valuation ring of a place of the base function field. -/
def PlaceIntegral (P : Place k K) (z : L) : Prop :=
  letI : Algebra P.integers L :=
    ((algebraMap K L).comp (algebraMap P.integers K)).toAlgebra
  IsIntegral P.integers z

/-- The elements integral at a place are closed under subtraction. -/
theorem PlaceIntegral.sub {P : Place k K} {a b : L}
    (ha : PlaceIntegral P a) (hb : PlaceIntegral P b) : PlaceIntegral P (a - b) := by
  let : Algebra P.integers L := Place.algebraIntegersExtension L P
  exact IsIntegral.sub ha hb

/-- The elements integral at a place are closed under powers. -/
theorem PlaceIntegral.pow {P : Place k K} {a : L} (ha : PlaceIntegral P a)
    (n : ℕ) : PlaceIntegral P (a ^ n) := by
  let : Algebra P.integers L := Place.algebraIntegersExtension L P
  exact IsIntegral.pow ha n

/-- An element of the base field that is integral at a place belongs to its valuation ring. -/
theorem PlaceIntegral.mem_integers {P : Place k K} {a : K}
    (ha : PlaceIntegral P (algebraMap K L a)) : a ∈ P.integers :=
  (Place.isIntegral_algebraMap_iff_mem_integers L P).mp ha

variable [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra.IsAlgebraic K L]

include p in
/-- Draft §2, First jets, `lem:firstjet`. A Frobenius-semilinear map from the differentials of
a curve of genus at least two to an algebraic extension of its function field is zero when its
value on a uniformizer differential is integral at every place. -/
theorem eq_zero_of_integral_frobenius_values (hK : IsFunctionField k K) (hg : 2 ≤ genus k K)
    {x : K} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ K] (z : L)
    (hreg : ∀ P : Place k K, ∃ t : K, P.ord t = 1 ∧ D k K t ≠ 0 ∧
      PlaceIntegral P (algebraMap K L ((derivativeOfSeparating hx t) ^ p) * z)) : z = 0 := by
  by_contra hn
  let E := K⟮z⟯
  let w : E := IntermediateField.AdjoinSimple.gen K z
  let : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have hw : w ≠ 0 := by
    intro he
    apply hn
    change algebraMap E L w = 0
    rw [he, map_zero]
  let a := Algebra.norm K w
  have ha : a ≠ 0 := Algebra.norm_ne_zero_iff.mpr hw
  have hle : ((p : ℤ) * (Module.finrank K E : ℤ)) • divisorD hK isIntegrallyClosedIn hx ≤
      Divisor.principal hK (Units.mk0 a ha) := by
    refine WeilDivisor.le_iff.mpr fun P ↦ ?_
    obtain ⟨t, ht, hDt, hInt⟩ := hreg P
    have htr := transcendental_of_D_ne_zero hDt
    have : Algebra.IsSeparable k⟮t⟯ K := hK.isSeparable_adjoin_iff_D_ne_zero.mpr hDt
    have hd : derivativeOfSeparating hx t ≠ 0 := by
      intro he
      have hu := derivativeOfSeparating_smul_D hx t
      rw [he, zero_smul] at hu
      exact hDt hu.symm
    let : Algebra P.integers L := Place.algebraIntegersExtension L P
    let : Algebra P.integers E := Place.algebraIntegersExtension E P
    let : IsScalarTower P.integers K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : IsScalarTower P.integers E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hwInt : IsIntegral P.integers (algebraMap K E ((derivativeOfSeparating hx t) ^ p) * w) :=
      (isIntegral_algebraMap_iff (B := L)).mp (by
        rw [map_mul, ← IsScalarTower.algebraMap_apply K E L]
        exact hInt)
    have hNorm := Algebra.isIntegral_norm K hwInt
    rw [map_mul, Algebra.norm_algebraMap, ← pow_mul] at hNorm
    have hOrd := P.mem_integers_iff_ord_nonneg.mp
      (P.mem_integers_of_isIntegral (fun r : P.integers ↦ r.2) hNorm)
    change 0 ≤ P.ord ((derivativeOfSeparating hx t) ^ (p * Module.finrank K E) * a) at hOrd
    rw [P.ord_mul (pow_ne_zero _ hd) ha, P.ord_pow, Nat.cast_mul,
      ord_derivativeOfSeparating_of_ord_one (p := p) hK hx htr P ht, mul_neg] at hOrd
    rw [WeilDivisor.coeff_zsmul, Divisor.coeff_principal, Units.val_mk0]
    omega
  have hdegree := Divisor.degree_le_of_le hle
  rw [Divisor.degree_principal, Divisor.degree_zsmul, divisorD,
    degree_weilDifferentialDivisor] at hdegree
  have hp : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdim : 0 < (Module.finrank K E : ℤ) := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := E))
  exact (not_lt_of_ge hdegree) (mul_pos (mul_pos hp hdim) (by omega))

end SectionConjecture.LogDifferential
