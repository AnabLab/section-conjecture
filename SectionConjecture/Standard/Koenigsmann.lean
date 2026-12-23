import SectionConjecture.Phase2.HorizontalSection
import SectionConjecture.Standard.RelativeGalois
import SectionConjecture.Standard.SectionFixedField
import SectionConjecture.Standard.RationalValuation
import SectionConjecture.Standard.ConstantInvariance

/-!
# The birational section theorem over p-adic fields
-/

namespace SectionConjecture.Standard

open _root_.ValuationSubring

open _root_.ValuationSubring
open scoped Pointwise

/-- Chevalley extension for a valuation of an arbitrary intermediate field. -/
private theorem exists_prolongation {E M : Type} [Field E] [Field M] [Algebra E M]
    (V : ValuationSubring E) :
    ∃ W : ValuationSubring M, ∀ x : E, algebraMap E M x ∈ W ↔ x ∈ V := by
  let i := algebraMap E M
  let A := V.toLocalSubring.map i
  obtain ⟨W, hle, hloc⟩ := A.exists_le_valuationSubring
  refine ⟨W, fun x ↦ ⟨fun hx ↦ ?_, fun h ↦ hle ⟨x, h, rfl⟩⟩⟩
  by_contra hn
  have hx0 : x ≠ 0 := by rintro rfl; exact hn V.zero_mem
  let y : A.toSubring := ⟨i x⁻¹, x⁻¹, (V.mem_or_inv_mem x).resolve_left hn, rfl⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨i x, hx⟩, Subtype.ext ?_⟩
    change i x⁻¹ * i x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hy)
  obtain ⟨w, hw, hwz⟩ := z.2
  have h1 : i (x⁻¹ * w) = 1 := by
    rw [map_mul, hwz]
    exact congrArg Subtype.val hz
  have hxw : x = w := (inv_mul_eq_one₀ hx0).mp (i.injective (by simpa using h1))
  exact hn (hxw ▸ hw)

/-- A valuation with residue field the base field is nontrivial on a
transcendental extension. -/
private theorem ne_top_of_rational_residue {k F : Type} [Field k] [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) {W : ValuationSubring (Ω F)}
    (h : ∀ x : F, algebraMap F (Ω F) x ∈ W →
      ∃ a : k, algebraMap F (Ω F) x - algebraMap k (Ω F) a ∈ W.nonunits) : W ≠ ⊤ := by
  rintro rfl
  have halg : Algebra.IsAlgebraic k F := by
    constructor
    intro x
    obtain ⟨a, ha⟩ := h x trivial
    rw [mem_nonunits_iff_or] at ha
    have hz := ha.resolve_right fun he ↦ he trivial
    rw [sub_eq_zero, IsScalarTower.algebraMap_apply k F (Ω F)] at hz
    rw [(algebraMap F (Ω F)).injective hz]
    exact isAlgebraic_algebraMap a
  have he := (trdeg_eq_zero_iff (R := k) (A := F)).mpr halg
  rw [hF.trdeg_eq_one] at he
  exact one_ne_zero he

/-- **Standard result.** J. Koenigsmann, *On the ‘section conjecture’ in anabelian
geometry*, arXiv:math/0305226v1, Proposition 2.4(2), Definition 1.4 and Observation 1.3.
Over a finite extension of ℚ_p, every continuous section of the absolute Galois
group of a curve's function field is contained in the decomposition group of a
prolongation of a rational place. There is no genus condition.

Searched Mathlib, openai/math and the other pinned Lean dependencies for Koenigsmann
and the birational section theorem. The openai/math preprint uses this result in
Section 7 without a Lean proof. -/
theorem koenigsmann_birational_section (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (t : GK k F →ₜ* Gal(Ω F / F))
    (ht : ∀ g, res k F (t g) = g) :
    ∃ P : Place k F, P.IsRational ∧ ∃ W : ValuationSubring (Ω F), LiesOver k F W P ∧
      ∀ g, t g ∈ decompositionSubgroup F W := by
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let : NontriviallyNormedField k := spectralNorm.nontriviallyNormedField ℚ_[p] k
  let : NormedAlgebra ℚ_[p] k := spectralNorm.normedAlgebra ℚ_[p] k
  have : ProperSpace k := FiniteDimensional.proper ℚ_[p] k
  let E := IntermediateField.fixedField t.toMonoidHom.range
  have : IsScalarTower k E (Ω F) := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k F E, ← IsScalarTower.algebraMap_apply F E (Ω F),
      ← IsScalarTower.algebraMap_apply k F (Ω F)]
  have : Algebra.IsAlgebraic E (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) E
  obtain ⟨V, hVk, hr⟩ := exists_rational_valuation_of_specializations
    (exists_specialization_of_bijective_restriction p k E (Ω F)
      (birationalSection_restrict_bijective t ht E rfl))
  obtain ⟨W, hw⟩ := exists_prolongation (M := Ω F) V
  have hK (a : k) : algebraMap k (Ω F) a ∈ W := by
    rw [IsScalarTower.algebraMap_apply k E (Ω F), hw]
    exact hVk a
  have hC := Phase2.mem_constants_of_base_mem W hK
  have hres (x : E) (hx : algebraMap E (Ω F) x ∈ W) :
      ∃ a : k, algebraMap E (Ω F) x - algebraMap k (Ω F) a ∈ W.nonunits := by
    obtain ⟨a, ha⟩ := hr x ((hw x).mp hx)
    refine ⟨a, ?_⟩
    rw [IsScalarTower.algebraMap_apply k E (Ω F), ← map_sub, mem_nonunits_iff_or,
      ← map_inv₀, hw, map_eq_zero_iff _ (algebraMap E (Ω F)).injective]
    rwa [mem_nonunits_iff_or] at ha
  have hne : W ≠ ⊤ := ne_top_of_rational_residue hF fun x ↦ by
    rw [IsScalarTower.algebraMap_apply F E (Ω F)]
    exact hres _
  have hgen := birationalSection_adjoin_constants t ht E rfl
  have hfix (g : GK k F) : t g ∈ decompositionSubgroup F W := by
    have htE : t g ∈ E.fixingSubgroup :=
      (E.mem_fixingSubgroup_iff _).mpr fun x hx ↦
        (IntermediateField.mem_fixedField_iff _ _).mp hx (t g) ⟨g, rfl⟩
    let σ := E.fixingSubgroupEquiv ⟨t g, htE⟩
    have hσ (c : Kbar k F) : σ (c : Ω F) ∈ Kbar k F := by
      change t g (c : Ω F) ∈ Kbar k F
      rw [← res_apply_coe k F (t g) c]
      exact Subtype.property _
    have hi := GeometricBaseChange.comap_eq_of_adjoin_constants _ hgen W hC hres σ hσ
    apply MulAction.mem_stabilizer_iff.mpr
    ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem]
    have hh := show σ ((t g)⁻¹ x) ∈ W ↔ (t g)⁻¹ x ∈ W from
      show (t g)⁻¹ x ∈ W.comap σ.toRingHom ↔ _ by rw [hi]
    simpa only [AlgEquiv.smul_def, show (σ : Ω F → Ω F) = t g from rfl, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply] using hh.symm
  obtain ⟨P, hP, hWP⟩ := Phase2.exists_rational_place_of_surjective_decomposition hF W hne hK
    fun g ↦ ⟨t g, hfix g, ht g⟩
  exact ⟨P, hP, W, hWP, hfix⟩

end SectionConjecture.Standard
