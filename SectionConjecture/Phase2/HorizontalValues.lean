import SectionConjecture.Phase2.HorizontalInertia
import SectionConjecture.Phase2.CoverTransfer

/-!
# Horizontal value groups in the patching argument

At the empty branch locus use the compositum with the given étale cover.
In the branched case the degree kills every inertia image for a Galois cover.
-/

namespace SectionConjecture.Phase2

open scoped Pointwise

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- A horizontal prolongation has rank one. On a common finite cover
the order of any element outside the valuation ring is negative, so its
powers are cofinal in absolute value. -/
theorem isCoatom_of_liesOver (hF : IsCurveFunctionField k F) {P : Place k F}
    {W : ValuationSubring (Ω F)} (hW : LiesOver k F W P) : IsCoatom W := by
  constructor
  · obtain ⟨u, hu0, hu⟩ := P.exists_ord_one_ne_zero
    intro ht
    have hu' : algebraMap F (Ω F) u⁻¹ ∈ W := by rw [ht]; trivial
    rcases (hW u⁻¹).mp hu' with h | h
    · exact inv_ne_zero hu0 h
    · rw [P.ord_inv hu0, hu] at h
      omega
  intro V hV
  obtain ⟨x, hxV, hx⟩ := Set.not_subset.mp
    (show ¬ (V : Set (Ω F)) ⊆ W from hV.not_ge)
  have hx0 : x ≠ 0 := by rintro rfl; exact hx W.zero_mem
  refine eq_top_iff.mpr fun y _ ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy0
  · exact V.zero_mem
  obtain ⟨D, _, _, hxD⟩ := exists_finiteGalois_over_constants (k := k) x
  obtain ⟨E, _, _, hyE⟩ := exists_finiteGalois_over_constants (k := k) y
  let a : ↥(D ⊔ E) := ⟨x, le_sup_left (a := D) (b := E) hxD⟩
  let b : ↥(D ⊔ E) := ⟨y, le_sup_right (a := D) (b := E) hyE⟩
  have ha : a ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  have hb : b ≠ 0 := fun h ↦ hy0 (congrArg Subtype.val h)
  obtain ⟨o, hle, hmul, -⟩ := exists_order_of_finite hF hW (D ⊔ E)
  have h1 : o 1 = 0 := by
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    omega
  have ho : o a ≤ -1 := by
    have h : ¬ o 1 ≤ o a := by
      intro h
      have ht := (hle a 1 ha one_ne_zero).mpr h
      rw [IntermediateField.coe_one, map_one] at ht
      exact hx ((W.valuation_le_one_iff _).mp ht)
    omega
  have hpow (n : ℕ) : o (a ^ n) ≤ -(n : ℤ) := by
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero _ ha) ha]
      omega
  let n := (o b).natAbs
  have hn : o (a ^ n) ≤ o b := (hpow n).trans (by unfold n; omega)
  have hv : W.valuation y ≤ W.valuation (x ^ n) := (hle b _ hb (pow_ne_zero n ha)).mpr hn
  have hy : y / x ^ n ∈ W := by
    rw [← W.valuation_le_one_iff, map_div₀, div_le_one₀
      ((Valuation.pos_iff _).mpr (pow_ne_zero n hx0))]
    exact hv
  simpa only [div_mul_cancel₀ _ (pow_ne_zero n hx0)] using
    V.mul_mem _ _ (hV.le hy) (V.pow_mem hxV n)

/-- For an unbranched cover the compositum with an arbitrary auxiliary
cover is unramified over that cover (§3, the empty branch locus case of
`prop:patching`). At a horizontal place, each element of the compositum
is fixed by the decomposition group over the auxiliary field. -/
theorem exists_same_value_of_inertia_trivial (hF : IsCurveFunctionField k F)
    {E : IntermediateField K₀ (Ω F)} (hE : ∀ σ ∈ inertiaSet k F, ∀ x ∈ E, σ x = x)
    (D : IntermediateField K₀ (Ω F)) (P : Place k F) (W : ValuationSubring (Ω F))
    (hW : LiesOver k F W P) (x : Ω F) (hx : x ∈ D ⊔ E) :
    ∃ y ∈ D, W.valuation x = W.valuation y := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : CharZero D := charZero_of_injective_algebraMap (algebraMap F D).injective
  let : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  let : IsAlgClosure D (Ω F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K₀) D⟩
  let : IsScalarTower F D (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hn : ∃ u : D, algebraMap D (Ω F) u ∉ W := by
    obtain ⟨u, hu0, hu⟩ := P.exists_ord_one_ne_zero
    refine ⟨algebraMap F D u⁻¹, ?_⟩
    rw [← IsScalarTower.algebraMap_apply F D (Ω F), hW, P.ord_inv hu0, hu]
    simp [hu0]
  let := Valued.mk' W.valuation
  have hcl : x ∈ closure (Set.range (algebraMap D (Ω F))) := by
    apply mem_closure_of_decomposition_fixed W (isCoatom_of_liesOver hF hW) hn
    intro σ hσ
    have hg : res k F (σ.restrictScalars F) = 1 := by
      ext c
      rw [res_apply_coe]
      let a : K₀ := ⟨c, IntermediateField.subset_adjoin F _ c.property⟩
      exact σ.commutes (algebraMap K₀ D a)
    have hτ := mem_inertiaSet_of_geometric_stabilizer hF hW (σ.restrictScalars F) hg hσ
    have hle : (D ⊔ E).toSubfield ≤ σ.toRingHom.eqLocusField (RingHom.id _) := by
      rw [IntermediateField.sup_toSubfield]
      exact sup_le (fun z hz ↦ σ.commutes ⟨z, hz⟩) (fun z hz ↦ hE _ hτ z hz)
    exact hle hx
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, D.zero_mem, rfl⟩
  let v := W.valuation
  let B : Set (Ω F) := {y | v.restrict (y - x) < v.restrict x}
  have hB : IsOpen B :=
    (Valued.isOpen_ball (Ω F) (v.restrict x)).preimage (continuous_id.sub continuous_const)
  have hxB : x ∈ B := by
    change v.restrict (x - x) < v.restrict x
    rw [v.restrict_lt_iff, sub_self, map_zero]
    exact (Valuation.pos_iff _).mpr hx0
  obtain ⟨_, hy, y, rfl⟩ := (mem_closure_iff.mp hcl) B hB hxB
  exact ⟨y, y.property, (v.map_eq_of_sub_lt (v.restrict_lt_iff.mp hy)).symm⟩

omit [CharZero k] in
/-- The order of each horizontal inertia image divides the degree of a
finite Galois cover, as used in §3, `prop:patching`. -/
theorem inertia_pow_finrank (E : IntermediateField K₀ (Ω F))
    [FiniteDimensional K₀ E] [IsGalois K₀ E] :
    ∀ σ ∈ inertiaSet k F, ∀ x ∈ E, (σ ^ Module.finrank K₀ E) x = x := by
  rintro _ ⟨W, P, hW, τ, hτ, rfl⟩ x hx
  have hr := res_eq_one_of_mem_inertiaSubgroup hW τ hτ
  let g : Gal(Ω F / K₀) := AlgEquiv.ofRingEquiv (f := τ.val.toRingEquiv)
    fun a ↦ apply_eq_of_mem_geometricBase hr a.property
  have hg : AlgEquiv.restrictNormalHom E (g ^ Module.finrank K₀ E) = 1 := by
    rw [map_pow, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have he := AlgEquiv.restrictNormalHom_apply E (g ^ Module.finrank K₀ E) ⟨x, hx⟩
  rw [hg] at he
  have hh (n : ℕ) : (τ.val ^ n) x = (g ^ n) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
      rfl
  exact (hh _).trans he.symm

end SectionConjecture.Phase2
