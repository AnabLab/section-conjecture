import SectionConjecture.PartI.AbelGraph
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.PartI.PointSectionSurj

/-!
# A rational place from an invariant valuation

The descent of a valuation on the geometric compositum is used both for point sections in
Part I and for horizontal valuations in the p-adic section conjecture.
-/

namespace SectionConjecture

open _root_.ValuationSubring
open scoped Pointwise

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- For `W` over `P`, an element of `F` lies in `m_W` exactly when it lies in `m_P`. -/
theorem valuation_lt_one_iff_of_liesOver {P : Place K F} {W : ValuationSubring (Ω F)}
    (hW : LiesOver K F W P) (a : F) :
    W.valuation (algebraMap F (Ω F) a) < 1 ↔ a ∈ P.maxSubmodule := by
  refine ⟨fun h => ?_, valuation_lt_one_of_mem_maxSubmodule hW⟩
  by_cases ha0 : a = 0
  · exact .inl ha0
  rcases (valuation_le_one_iff_of_liesOver hW a).mp h.le with h1 | h1
  · exact .inl h1
  refine .inr (lt_of_le_of_ne h1 fun h0 => ?_)
  have hinv : a⁻¹ ∈ P.valuationSubring := .inr (by rw [P.ord_inv ha0, ← h0, neg_zero])
  rw [← valuation_le_one_iff_of_liesOver hW, map_inv₀, map_inv₀] at hinv
  have hv0 : W.valuation (algebraMap F (Ω F) a) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap F (Ω F)).injective]
    exact ha0
  exact not_lt.mpr ((inv_le_one₀ (zero_lt_iff.mpr hv0)).mp hinv) h

/-- A restriction to the function field descends to a rational place if residue classes on
the geometric compositum are constants and the valuation there is Galois invariant. -/
theorem exists_rational_place_of_invariant_valuation [CharZero K]
    (hF : IsCurveFunctionField K F) (Z : ValuationSubring (Ω F)) (C : Subfield (Ω F))
    (hK : ∀ c : Kbar K F, (c : Ω F) ∈ Z)
    (hKC : (Kbar K F).toSubfield ≤ C)
    (hFC : (algebraMap F (Ω F)).fieldRange ≤ C)
    (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ Z)
    (hinv : ∀ (σ : Gal(Ω F / F)) {x : Ω F}, x ∈ C → (σ x ∈ Z ↔ x ∈ Z)) :
    ∃ R : Place K F, R.IsRational ∧ LiesOver K F Z R := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
  let : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let Q : WeilCurves.FunctionField.Place K F :=
    ⟨Z.comap (algebraMap F (Ω F)), by
      obtain ⟨a, ha⟩ := hproper
      exact fun he ↦ ha (show a ∈ Z.comap (algebraMap F (Ω F)) from he ▸ trivial),
      fun k ↦ by
        change algebraMap F (Ω F) (algebraMap K F k) ∈ Z
        rw [← IsScalarTower.algebraMap_apply]
        exact hK (algebraMap K (Kbar K F) k)⟩
  let R := Place.ofWC Q
  have hZR : LiesOver K F Z R := fun x ↦ Q.mem_iff_ord_nonneg
  have hlt (σ : Gal(Ω F / F)) {x : Ω F} (hx : x ∈ C) :
      Z.valuation (σ x) < 1 ↔ Z.valuation x < 1 := by
    by_cases h0 : x = 0
    · simp [h0]
    have hv0 : 0 < Z.valuation x := zero_lt_iff.mpr (by simpa using h0)
    have hσv0 : 0 < Z.valuation (σ x) :=
      zero_lt_iff.mpr (by simpa using (map_ne_zero σ).mpr h0)
    have h := hinv σ (inv_mem hx)
    simp only [← Z.valuation_le_one_iff, map_inv₀, inv_le_one₀ hv0, inv_le_one₀ hσv0] at h
    simpa only [not_le] using not_congr h
  let kZ : Kbar K F →+* Z := (Kbar K F).val.toRingHom.codRestrict Z.toSubring hK
  let ι : Q.1 →+* Z := ((algebraMap F (Ω F)).comp Q.1.subtype).codRestrict Z.toSubring
    (fun x ↦ x.2)
  let : IsLocalHom ι := by
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨y, hxy⟩ := isUnit_iff_exists_inv.mp hx
    have hxy' : algebraMap F (Ω F) (x : F) * (y : Ω F) = 1 := congrArg Subtype.val hxy
    have hx0 : (x : F) ≠ 0 := by
      intro h
      rw [h, map_zero, zero_mul] at hxy'
      exact zero_ne_one hxy'
    have hyeq : (y : Ω F) = algebraMap F (Ω F) (x : F)⁻¹ := by
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right hxy'
    have hinv : (x : F)⁻¹ ∈ Q.1 := by
      change algebraMap F (Ω F) (x : F)⁻¹ ∈ Z
      rw [← hyeq]
      exact y.2
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
  let ρ : Q.ResidueField →+* IsLocalRing.ResidueField Z := IsLocalRing.ResidueField.map ι
  let : Algebra K (IsLocalRing.ResidueField Z) := (ρ.comp (algebraMap K Q.ResidueField)).toAlgebra
  let : Algebra (Kbar K F) (IsLocalRing.ResidueField Z) :=
    ((IsLocalRing.residue Z).comp kZ).toAlgebra
  let : IsScalarTower K (Kbar K F) (IsLocalRing.ResidueField Z) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ by
      change ρ (algebraMap K Q.ResidueField k) =
        IsLocalRing.residue Z (kZ (algebraMap K (Kbar K F) k))
      rw [Q.algebraMap_residueField]
      change IsLocalRing.ResidueField.map ι (IsLocalRing.residue Q.1 (Q.baseHom k)) = _
      rw [IsLocalRing.ResidueField.map_residue]
      rfl
  let φ : Q.ResidueField →ₐ[K] IsLocalRing.ResidueField Z := ⟨ρ, fun _ ↦ rfl⟩
  refine ⟨R, Place.isRational_of_forall_exists_sub_mem ?_, hZR⟩
  intro a ha
  have haZ : algebraMap F (Ω F) a ∈ Z := (hZR a).2 ha
  let aZ : Z := ⟨algebraMap F (Ω F) a, haZ⟩
  have haC : algebraMap F (Ω F) a ∈ C := hFC ⟨a, rfl⟩
  let aQ : Q.1 := ⟨a, haZ⟩
  have halg : IsIntegral K (φ (Q.residue aQ)) :=
    (Algebra.IsIntegral.isIntegral (Q.residue aQ)).map φ
  have hres : φ (Q.residue aQ) = IsLocalRing.residue Z aZ := by
    change IsLocalRing.ResidueField.map ι (IsLocalRing.residue Q.1 aQ) = _
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  obtain ⟨c, hc⟩ : ∃ c : Kbar K F,
      algebraMap (Kbar K F) (IsLocalRing.ResidueField Z) c = φ (Q.residue aQ) :=
    halg.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)
  have hc' : IsLocalRing.residue Z aZ = IsLocalRing.residue Z (kZ c) :=
    hres.symm.trans hc.symm
  have hac : Z.valuation (algebraMap F (Ω F) a - (c : Ω F)) < 1 := by
    apply (Z.valuation_lt_one_iff (aZ - kZ c)).1
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc'
  have hcfix (σ : Gal(Ω F / F)) : σ (c : Ω F) = c := by
    have hσ := (hlt σ (sub_mem haC (hKC c.2))).2 hac
    rw [map_sub, AlgEquiv.commutes] at hσ
    rw [← res_apply_coe K F σ c] at hσ
    have heq : IsLocalRing.residue Z aZ = IsLocalRing.residue Z (kZ (res K F σ c)) := by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Z.valuation_lt_one_iff]
      exact hσ
    exact (res_apply_coe K F σ c).symm.trans
      (congrArg Subtype.val (((IsLocalRing.residue Z).comp kZ).injective (heq.symm.trans hc')))
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed (c : Ω F)).mpr hcfix)
  have hb_alg : IsAlgebraic K b := by
    apply (isAlgebraic_algebraMap_iff (algebraMap F (Ω F)).injective).mp
    rw [hb]
    exact mem_algebraicClosure_iff.mp c.2
  obtain ⟨k, hk⟩ := hF.algClosed b hb_alg
  refine ⟨k, (valuation_lt_one_iff_of_liesOver hZR _).1 ?_⟩
  rw [map_sub, hk, hb]
  exact hac

end SectionConjecture
