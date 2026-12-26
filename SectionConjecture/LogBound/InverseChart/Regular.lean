import SectionConjecture.LogBound.InverseChart.LinearTerms

/-!
# Regular functions with denominators invertible at the origin

Trperiod 779–795. Subtract the value at the origin and divide
the equation by the constant value of the denominator. Both the
new numerator and the coefficient of the unknown vanish at zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R] {q : R →ₐ[k] k}

/-- A regular function on a principal neighbourhood of the origin. -/
structure Regular (q : R →ₐ[k] k) where
  num : R
  den : R
  nz : q den ≠ 0

namespace Regular

variable (r : Regular q)

/-- Constant term of the regular function. -/
def centre : k := q r.num / q r.den

/-- Numerator of the centred equation after normalization. -/
def rhs : R := (q r.den)⁻¹ • (r.num - r.centre • r.den)

/-- Defect of the normalized denominator from one. -/
def defect : R := 1 - (q r.den)⁻¹ • r.den

theorem rhs_zero : q r.rhs = 0 := by
  rw [rhs, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, centre, div_mul_cancel₀ _ r.nz,
    sub_self, mul_zero]

theorem defect_zero : q r.defect = 0 := by
  rw [defect, map_sub, map_one, map_smul, smul_eq_mul, inv_mul_cancel₀ r.nz, sub_self]

variable {J : Type} (f : R →ₐ[k] MvPowerSeries J k) {y : MvPowerSeries J k}

theorem relation (hy : f r.den * y = f r.num) :
    y - C r.centre = f r.rhs + f r.defect * (y - C r.centre) := by
  simp only [rhs, defect, map_smul, map_sub, map_one, smul_eq_C_mul, ← hy]
  ring

variable [Fintype σ] (u : σ → R)

/-- Fixed polynomial coefficients for both vanishing functions. -/
structure Formula where
  upper : Terms q u r.rhs
  lower : Terms q u r.defect

theorem Formula.exists_for (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    Nonempty (Formula r u) := by
  obtain ⟨a⟩ := Terms.exists_for hu r.rhs_zero
  obtain ⟨b⟩ := Terms.exists_for hu r.defect_zero
  exact ⟨⟨a, b⟩⟩

namespace Formula

variable {r u} (w : Formula r u)

/-- The constant term and all fixed coefficients of the centred equation. -/
def data : Set k := insert r.centre (w.upper.data ∪ w.lower.data)

theorem finite : w.data.Finite := (w.upper.finite.union w.lower.finite).insert _

theorem centre_mem : r.centre ∈ w.data := Set.mem_insert _ _

end Formula
end Regular
end
end SectionConjecture.LogBound.InverseChart
