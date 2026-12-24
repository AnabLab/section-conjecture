import SectionConjecture.PartI.ResidueConjugacy
import SectionConjecture.Foundations.FundamentalInequality

/-!
# Lifting inertia at a prolongation of a valuation

For specialization in draft §5, `splitglobal.tex` l.103–108, adjust a lift of a field
automorphism by an automorphism over the intermediate field. Conjugacy of the two residue maps
makes the adjusted lift act trivially on the residue field of a chosen prolongation.
-/

namespace SectionConjecture.PartI

open _root_.ValuationSubring IsLocalRing
open scoped Pointwise

/-- A lift of an inertia automorphism of an intermediate field can be adjusted over
that field to belong to inertia at a chosen prolongation. -/
theorem exists_inertia_lift_at_prolongation
    {F E M : Type} [Field F] [Field E] [Field M] [Algebra F E] [Algebra E M]
    [Algebra F M] [IsScalarTower F E M] [CharZero E] [IsAlgClosure E M]
    (τ : Gal(M / F)) (σ : Gal(E / F))
    (hτσ : ∀ x : E, τ (algebraMap E M x) = algebraMap E M (σ x))
    (V : ValuationSubring E) (hσV : ∀ x : E, σ x ∈ V ↔ x ∈ V)
    (hσr : ∀ x : V, V.valuation (σ x.val - x.val) < 1)
    (w : ValuationSubring M) (hw : w.comap (algebraMap E M) = V) :
    ∃ g : w.decompositionSubgroup F, g ∈ ValuationSubring.inertiaSubgroup F w ∧
      ∀ x : E, g.val (algebraMap E M x) = algebraMap E M (σ x) := by
  let i := algebraMap E M
  have hw_mem (x : E) : i x ∈ w ↔ x ∈ V := by
    change x ∈ w.comap (algebraMap E M) ↔ _
    rw [hw]
  let w' := w.comap τ.toRingHom
  have hw'_mem (x : E) : i x ∈ w' ↔ x ∈ V := by
    change τ (i x) ∈ w ↔ _
    rw [hτσ, hw_mem, hσV]
  let t : w' →+* w := (τ.toRingHom.comp w'.toSubring.subtype).codRestrict w.toSubring
    fun a ↦ a.property
  let f := residue w
  let g := f.comp t
  have hf (a : w) (ha : f a ≠ 0) : (a.val)⁻¹ ∈ w := by
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp
      ((inferInstance : IsLocalHom (residue w)).map_nonunit a (isUnit_iff_ne_zero.mpr ha))
    have hab : (a : M) * (b : M) = 1 := congrArg Subtype.val hb
    rw [← eq_inv_of_mul_eq_one_right hab]
    exact b.property
  have hg (a : w') (ha : g a ≠ 0) : (a.val)⁻¹ ∈ w' := by
    change τ (a.val⁻¹) ∈ w
    rw [map_inv₀]
    exact hf (t a) ha
  have hlt (x : E) (hx : V.valuation x < 1) : w.valuation (i x) < 1 := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [i]
    have hn : x⁻¹ ∉ V := by
      rwa [← V.valuation_le_one_iff, map_inv₀,
        inv_le_one₀ ((Valuation.pos_iff _).mpr hx0), not_le]
    have hi : (i x)⁻¹ ∉ w := by
      rwa [← map_inv₀, hw_mem]
    rwa [← w.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).mpr ((map_ne_zero i).mpr hx0)), not_le] at hi
  have he (x : E) (hx : i x ∈ w) (hx' : i x ∈ w') : f ⟨_, hx⟩ = g ⟨_, hx'⟩ := by
    change residue w ⟨i x, hx⟩ = residue w ⟨τ (i x), hx'⟩
    symm
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, w.valuation_lt_one_iff]
    change w.valuation (τ (i x) - i x) < 1
    rw [hτσ, ← map_sub]
    exact hlt _ (hσr ⟨x, (hw_mem x).mp hx⟩)
  obtain ⟨δ, hδ⟩ := exists_conjugate_residue_maps_of_isDomain (E := E) w w' f g hf hg
    (fun x z ↦ ⟨fun ⟨hx, h⟩ ↦
      ⟨(hw'_mem x).mpr ((hw_mem x).mp hx), (he x hx _).symm.trans h⟩,
      fun ⟨hx', h⟩ ↦ ⟨(hw_mem x).mpr ((hw'_mem x).mp hx'), (he x _ hx').trans h⟩⟩)
  let α : Gal(M / F) := τ * (δ.restrictScalars F)
  have hα (x : M) : α x ∈ w ↔ x ∈ w := by
    change δ x ∈ w' ↔ x ∈ w
    exact ⟨fun hx ↦ ((hδ x _).mpr ⟨hx, rfl⟩).choose,
      fun hx ↦ ((hδ x _).mp ⟨hx, rfl⟩).choose⟩
  let η : w.decompositionSubgroup F := ⟨α, MulAction.mem_stabilizer_iff.mpr (by
    ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem]
    change α⁻¹ x ∈ w ↔ x ∈ w
    simpa using (hα (α⁻¹ x)).symm)⟩
  refine ⟨η, MonoidHom.mem_ker.mpr (RingEquiv.ext fun z ↦ ?_), fun x ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := residue_surjective z
    change η • residue w a = residue w a
    rw [← ResidueField.residue_smul]
    obtain ⟨ha, heq⟩ := (hδ a (f a)).mp ⟨a.property, rfl⟩
    exact heq
  · change τ (δ (i x)) = i (σ x)
    rw [δ.commutes, hτσ]

/-- An automorphism restricting to inertia on the intermediate field has an inertia
lift at some prolongation of its valuation. -/
theorem exists_inertia_lift_of_valuation
    {F E M : Type} [Field F] [Field E] [Field M] [Algebra F E] [Algebra E M]
    [Algebra F M] [IsScalarTower F E M] [CharZero E] [IsAlgClosure E M]
    (τ : Gal(M / F)) (σ : Gal(E / F))
    (hτσ : ∀ x : E, τ (algebraMap E M x) = algebraMap E M (σ x))
    (V : ValuationSubring E) (hσV : ∀ x : E, σ x ∈ V ↔ x ∈ V)
    (hσr : ∀ x : V, V.valuation (σ x.val - x.val) < 1) :
    ∃ (w : ValuationSubring M) (g : w.decompositionSubgroup F),
      w.comap (algebraMap E M) = V ∧ g ∈ ValuationSubring.inertiaSubgroup F w ∧
      ∀ x : E, g.val (algebraMap E M x) = algebraMap E M (σ x) := by
  -- The prolongation criterion applied to the root zero of X.
  obtain ⟨w, he, -⟩ := FundamentalInequality.exists_valuationSubring_aeval_eq_zero
    (V := V) (x := (0 : M)) Polynomial.X (by simp) (by simp [minpoly.zero]) (by simp)
  obtain ⟨g, hg, hge⟩ := exists_inertia_lift_at_prolongation τ σ hτσ V hσV hσr w he
  exact ⟨w, g, he, hg, hge⟩

end SectionConjecture.PartI
