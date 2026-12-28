import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- A polynomial consequence on the generic complex fibre holds on
every complex fibre over a single nonempty principal open. -/
theorem spread_vanishing {R σ ι : Type} [CommRing R] [IsDomain R] [Finite σ]
    (u : R →+* ℂ) (inj : Function.Injective u)
    (f : ι → MvPolynomial σ R) (g : MvPolynomial σ R)
    (h : ∀ x : σ → ℂ, (∀ i, eval₂ u x (f i) = 0) → eval₂ u x g = 0) :
    ∃ a : R, a ≠ 0 ∧ ∀ v : R →+* ℂ, v a ≠ 0 →
      ∀ x : σ → ℂ, (∀ i, eval₂ v x (f i) = 0) → eval₂ v x g = 0 := by
  let K := FractionRing R
  let : Algebra K ℂ := (IsFractionRing.lift (K := K) inj).toAlgebra
  have comp : (algebraMap K ℂ).comp (algebraMap R K) = u :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap (K := K) inj r
  let φ := algebraMap (MvPolynomial σ R) (MvPolynomial σ K)
  have he (x : σ → ℂ) (p : MvPolynomial σ R) : aeval x (φ p) = eval₂ u x p := by
    change eval₂ (algebraMap K ℂ) x (map (algebraMap R K) p) = _
    rw [eval₂_map, comp]
  -- Take the radical over K, testing on its extension ℂ.
  let I := Ideal.span (Set.range f)
  have hg : φ g ∈ (I.map φ).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro x hx
    rw [he]
    apply h x
    intro i
    rw [← he]
    exact hx _ (Ideal.mem_map_of_mem φ (Ideal.subset_span (Set.mem_range_self i)))
  obtain ⟨n, hn⟩ := hg
  rw [← map_pow] at hn
  -- A single denominator clears the power relation back to the original ideal.
  obtain ⟨_, ⟨a, ha, rfl⟩, hmem⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      ((nonZeroDivisors R).map (C (σ := σ))) (MvPolynomial σ K) I _).mp hn
  refine ⟨a, nonZeroDivisors.ne_zero ha, ?_⟩
  intro v hv x hx
  have hI : I ≤ RingHom.ker (eval₂Hom v x) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hx i
  have hz := RingHom.mem_ker.mp (hI hmem)
  rw [map_mul, eval₂Hom_C, map_pow] at hz
  exact eq_zero_of_pow_eq_zero (mul_eq_zero.mp hz |>.resolve_left hv)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
