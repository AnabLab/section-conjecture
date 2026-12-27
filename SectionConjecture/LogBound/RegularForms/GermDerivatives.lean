import Mathlib.RingTheory.RingHom.Etale
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
import SectionConjecture.LogBound.RegularForms.FirstOrder

/-!
# Partial derivatives in an étale inverse chart

Trperiod 950–969. The coefficient of the differential of a regular
function along a chart coordinate expands to the corresponding
partial derivative. This also gives closure of the regular germs
under partial differentiation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

open MvPowerSeries KaehlerDifferential

variable {k E : Type} [Field k] [CommRing E] [Algebra k E] {h : ℕ}
  {z : Fin h → E} {χ : E →ₐ[k] k} {F : E →ₐ[k] MvPowerSeries (Fin h) k}

/-- The differential in the basis `d(z i)` gives the Taylor expansion
of each partial derivative in the translated coordinates. -/
theorem pderiv_chart (hz : (algebraMap k E).FormalChart z)
    (hF : ∀ j, F (z j) = C (χ (z j)) + X j) (i : Fin h) (a : E) :
    pderiv i (F a) = F (hz.basis.repr (D k E a) i) := by
  let := F.toAlgebra
  have : IsScalarTower k E (MvPowerSeries (Fin h) k) :=
    .of_algebraMap_eq' F.comp_algebraMap.symm
  let δ : Derivation k E (MvPowerSeries (Fin h) k) := (pderiv i).compAlgebraMap E
  have hd (j : Fin h) : δ.liftKaehlerDifferential (hz.basis j) =
      Pi.single (M := fun _ => MvPowerSeries (Fin h) k) i 1 j := by
    rw [hz.basis_apply, Derivation.liftKaehlerDifferential_comp_D]
    change pderiv i (F (z j)) = _
    rw [hF, map_add, pderiv_C, zero_add, pderiv_X]
  have hs := congrArg δ.liftKaehlerDifferential (hz.basis.sum_repr (D k E a))
  rw [map_sum, Derivation.liftKaehlerDifferential_comp_D] at hs
  change δ a = _
  rw [← hs, Finset.sum_eq_single i]
  · rw [map_smul, hd, Pi.single_eq_same, Algebra.smul_def]
    exact mul_one _
  · intro j _ hji
    rw [map_smul, hd, Pi.single_eq_of_ne hji, smul_zero]
  · simp

/-- Differentiation preserves regular germs in the inverse chart,
including fractions whose denominator is nonzero at the centre. -/
theorem pderiv_mem_germs (het : (MvPolynomial.eval₂Hom (algebraMap k E) z).Etale)
    (hχ : ∀ a, constantCoeff (F a) = χ a)
    (hF : ∀ j, F (z j) = C (χ (z j)) + X j) (i : Fin h)
    {g : MvPowerSeries (Fin h) k} (hg : g ∈ germs χ F) :
    pderiv i g ∈ germs χ F := by
  have hz : (algebraMap k E).FormalChart z := het.toAlgebra.formallyEtale
  have h₁ (a : E) : F a ∈ firstOrder χ F (AlgHom.id k _) i := by
    refine ⟨image χ F a, ?_⟩
    change pderiv i (F a) ∈ germs χ F
    rw [pderiv_chart hz hF]
    exact image _ _ _
  obtain ⟨r, hr⟩ := hg
  have hu : IsUnit (F r.den) := by
    rw [isUnit_iff_constantCoeff, hχ, isUnit_iff_ne_zero]
    exact r.nz
  obtain ⟨_, hd⟩ := divide_firstOrder hχ (h₁ r.den) hu (y := g) (by
    rw [hr]
    exact h₁ r.num)
  exact hd

end SectionConjecture.LogBound.RegularForms
