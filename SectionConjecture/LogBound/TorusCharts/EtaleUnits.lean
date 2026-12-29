import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.RingHom.Etale
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion

/-!
# Étale coordinates taking values in a torus

Trperiod 387–402. On a smooth affine scheme, choose coordinates at a
rational point among functions taking the value one. Shrink once to
make the coordinate map étale and all its entries invertible.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section
open MvPolynomial

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

local instance (u : A →ₐ[k] k) : (RingHom.ker u).IsPrime := RingHom.ker_isPrime u

/-- The number of parameters at the initial point. -/
def dimensionAt (u : A →ₐ[k] k) :=
  ((algebraMap A (Localization.AtPrime (RingHom.ker u))).comp (algebraMap k A)).rdim

private theorem shifted (u : A →ₐ[k] k) :
    (algebraMap k A).UnramCoord (fun a : A => a + algebraMap k A (1 - u a)) := by
  apply RingHom.UnramCoord.of_ext
  intro B _ p _ a b _ _ h he
  refine RingHom.ext fun r => ?_
  have e := he r
  rw [map_add, map_add, show a (algebraMap k A (1 - u r)) =
    b (algebraMap k A (1 - u r)) from RingHom.congr_fun h _] at e
  exact add_right_cancel e

/-- Choose parameters already in the original affine ring, so
that the subsequent open can also be cut out there. -/
theorem local_parameters [Algebra.Smooth k A] (u : A →ₐ[k] k) :
    ∃ z : Fin (dimensionAt u) → A, (∀ i, u (z i) = 1) ∧
      ((algebraMap A (Localization.AtPrime (RingHom.ker u))).comp
        (eval₂Hom (algebraMap k A) z)).FormallyEtale := by
  let g := algebraMap A (Localization.AtPrime (RingHom.ker u))
  have hg : g.FormallyEtale := .localization (RingHom.ker u).primeCompl
  have hs : (algebraMap k A).FormallySmooth := RingHom.formallySmooth_algebraMap.mpr inferInstance
  have ht : (algebraMap k A).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have he : g.EssFiniteType := RingHom.essFiniteType_algebraMap.mpr inferInstance
  obtain ⟨a, ha⟩ := ((shifted u).postcomp hg.formallyUnramified).exists_chart
    (hs.comp hg.formallySmooth) (ht.essFiniteType.comp he)
  refine ⟨fun i => a i + algebraMap k A (1 - u (a i)), fun i => ?_, ?_⟩
  · simp
  rw [comp_eval₂Hom]
  exact ha

private theorem finite_coordinates [Algebra.Smooth k A] {m : ℕ} (z : Fin m → A) :
    (eval₂Hom (algebraMap k A) z).FinitePresentation := by
  let B := MvPolynomial (Fin m) k
  apply RingHom.FinitePresentation.of_comp_finiteType (algebraMap k B)
  · rw [show (eval₂Hom (algebraMap k A) z).comp (algebraMap k B) = algebraMap k A from
      RingHom.ext (eval₂Hom_C _ _)]
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  · exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- Impose an additional open condition without changing coordinates. -/
theorem etale_mul [Algebra.Smooth k A] {m : ℕ} (z : Fin m → A) (b d : A)
    (h : ((algebraMap A (Localization.Away b)).comp (eval₂Hom (algebraMap k A) z)).Etale) :
    ((algebraMap A (Localization.Away (b * d))).comp (eval₂Hom (algebraMap k A) z)).Etale := by
  let B := MvPolynomial (Fin m) k
  let f : B →+* A := eval₂Hom (algebraMap k A) z
  let := f.toAlgebra
  have : Algebra.FinitePresentation B A := finite_coordinates z (k := k)
  have ht : Algebra.Etale B (Localization.Away b) := by
    apply RingHom.etale_algebraMap.mp
    rw [IsScalarTower.algebraMap_eq B A (Localization.Away b)]
    exact h
  have hs : (PrimeSpectrum.basicOpen (b * d) : Set (PrimeSpectrum A)) ⊆
      Algebra.etaleLocus B A := by
    rw [PrimeSpectrum.basicOpen_mul]
    exact fun _ hx => (Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr ht) hx.1
  have he := RingHom.etale_algebraMap.mpr (Algebra.basicOpen_subset_etaleLocus_iff_etale.mp hs)
  rw [IsScalarTower.algebraMap_eq B A (Localization.Away (b * d))] at he
  exact he

/-- Spread out the étale locus and intersect it with the locus
where each of the chosen functions is a unit. -/
theorem parameters [Algebra.Smooth k A] (u : A →ₐ[k] k) :
    ∃ (d : A) (z : Fin (dimensionAt u) → A), u d ≠ 0 ∧ (∀ i, u (z i) = 1) ∧
      (∀ i, IsUnit (algebraMap A (Localization.Away d) (z i))) ∧
      ((algebraMap A (Localization.Away d)).comp (eval₂Hom (algebraMap k A) z)).Etale := by
  obtain ⟨z, hz, he⟩ := local_parameters u
  let B := MvPolynomial (Fin (dimensionAt u)) k
  let f : B →+* A := eval₂Hom (algebraMap k A) z
  let := f.toAlgebra
  have : Algebra.FinitePresentation B A := finite_coordinates z (k := k)
  have : Algebra.IsEtaleAt B (RingHom.ker u) := by
    apply RingHom.formallyEtale_algebraMap.mp
    rw [IsScalarTower.algebraMap_eq B A (Localization.AtPrime (RingHom.ker u))]
    exact he
  obtain ⟨b, hb, het⟩ := Algebra.exists_etale_of_isEtaleAt (R := B) (RingHom.ker u)
  let d := b * ∏ i, z i
  refine ⟨d, z, ?_, hz, ?_, ?_⟩
  · simpa [d, hz] using (show u b ≠ 0 from hb)
  · intro i
    have h : z i ∣ d := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem z (Finset.mem_univ i)) b
    exact IsLocalization.Away.isUnit_of_dvd d h
  · have hh := RingHom.etale_algebraMap.mpr het
    rw [IsScalarTower.algebraMap_eq B A (Localization.Away b)] at hh
    exact etale_mul (k := k) z b _ hh

end
end SectionConjecture.LogBound.TorusCharts
