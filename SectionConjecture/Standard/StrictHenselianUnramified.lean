import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.UnramifiedValueGroup
import SectionConjecture.PartI.HenselLift
import SectionConjecture.PartI.SplitSpecialFibre
import SectionConjecture.PartI.UnramifiedArc.Residue
import SectionConjecture.Foundations.FundamentalInequality
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The maximal unramified extension inside `ℂ_p`

Let `F ⊆ ℂ_p` be a finite extension of `ℚ_p`. The field `F^{ur} = F(ζ : ζ^m = 1, p ∤ m)`
(`CpExt.unramifiedClosure`) is the maximal unramified extension of `F` in `ℂ_p`
(J.-P. Serre, *Local Fields*, Springer GTM 67, 1979, Ch. III, §5, and Ch. IV, §4). We prove, for
its valuation ring `O = O_{ℂ_p} ∩ F^{ur}`:

* `exists_norm_eq_of_mem_unramifiedClosure`: the value group is that of `F`;
* `isDiscreteValuationRing_unramifiedClosure`: `O` is a discrete valuation ring;
* `henselianLocalRing_of_isAlgebraic`: the valuation ring of every algebraic extension of `F` in
  `ℂ_p` is henselian, as the union of the complete rings of its finite subextensions;
* `surjective_residueMap_unramifiedClosure`: `O` maps onto the residue field `κ` of `ℂ_p`. Every
  nonzero element of `κ` is a root of unity of order prime to `p`, which lifts by Hensel's lemma.

Consequently the residue field of `O` is `κ`, which is algebraically closed, and separable over
every subfield.
-/

noncomputable section

namespace SectionConjecture.CpExt

open IsLocalRing Polynomial Standard

variable (p : ℕ) [Fact p.Prime]

section Residue

/-- Every nonzero residue class of `ℂ_p` lifts to a root of unity of order prime to `p`. -/
theorem exists_primeToPRootOfUnity_residue_eq {c : ResidueField (PadicComplexInt p)} (hc : c ≠ 0) :
    ∃ z : PadicComplexInt p, (z : ℂ_[p]) ∈ primeToPRootsOfUnity p ∧ residue _ z = c := by
  obtain ⟨q, hq, hcq⟩ := LocalCover.exists_residue_pow_eq p c
  have : CharP (ResidueField (PadicComplexInt p)) p := MetroLevels.charP_residueField
  have hpq : 1 < p ^ q := one_lt_pow₀ (Fact.out : p.Prime).one_lt hq.ne'
  have hn : 0 < p ^ q - 1 := Nat.sub_pos_of_lt hpq
  have hcop : (p ^ q - 1).Coprime p := by
    refine Nat.Coprime.symm (((Fact.out : p.Prime).coprime_iff_not_dvd).mpr fun h ↦ ?_)
    have h1 := (Nat.dvd_sub_iff_right hpq.le (dvd_pow_self p hq.ne')).mp h
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp h1)
  have hunit : IsUnit ((p ^ q - 1 : ℕ) : PadicComplexInt p) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd).mp hcop.symm
  have := ValuationSubring.henselianLocalRing (PadicComplexInt p)
  have hc1 : c ^ (p ^ q - 1) = 1 := by
    apply mul_right_cancel₀ hc
    rw [← pow_succ, Nat.sub_add_cancel hpq.le, one_mul, hcq]
  obtain ⟨z, hz, hzc⟩ := exists_pow_eq_one_residue_eq hunit hn.ne' hc1
  exact ⟨z, ⟨_, hn, hcop, by simpa using congrArg Subtype.val hz⟩, hzc⟩

/-- The residue field of `ℂ_p` is separable over every subfield: each of its elements is a root
of some `X^{p^q} - X`. -/
theorem isSeparable_residueField_padicComplexInt {κ : Type*} [Field κ]
    [Algebra κ (ResidueField (PadicComplexInt p))] :
    Algebra.IsSeparable κ (ResidueField (PadicComplexInt p)) := by
  have : CharP (ResidueField (PadicComplexInt p)) p := MetroLevels.charP_residueField
  have : CharP κ p :=
    (algebraMap κ (ResidueField (PadicComplexInt p))).charP (algebraMap κ _).injective p
  refine ⟨fun c ↦ ?_⟩
  obtain ⟨q, hq, hcq⟩ := LocalCover.exists_residue_pow_eq p c
  refine (galois_poly_separable (K := κ) p (p ^ q) (dvd_pow_self p hq.ne')).of_dvd
    (minpoly.dvd κ c ?_)
  simp [hcq]

end Residue

/-- **The maximal unramified extension** `F^{ur}` of `F` in `ℂ_p`: `F` adjoined with the roots of
unity of order prime to `p`. -/
def unramifiedClosure (F : Type) [Field F] [Algebra F ℂ_[p]] : IntermediateField F ℂ_[p] :=
  IntermediateField.adjoin F (primeToPRootsOfUnity p)

variable {F : Type} [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] [Algebra F ℂ_[p]]
  [IsScalarTower ℚ_[p] F ℂ_[p]]

/-- An algebraic extension `T ⊆ ℂ_p` of a finite extension `F` of `ℚ_p` has a henselian valuation
ring: it is the union of the complete valuation rings of its finite subextensions. -/
theorem henselianLocalRing_of_isAlgebraic (T : IntermediateField F ℂ_[p])
    [Algebra.IsAlgebraic F T] : HenselianLocalRing (intSubring p T) where
  is_henselian f hf a ha hfa := by
    classical
    -- the coefficients of `f` and the approximate root `a` generate a finite subextension `L`
    obtain ⟨L, _, hLT, haL, hfL⟩ : ∃ L : IntermediateField F ℂ_[p], FiniteDimensional F L ∧
        L ≤ T ∧ ((a : T) : ℂ_[p]) ∈ L ∧ ∀ n, ((f.coeff n : T) : ℂ_[p]) ∈ L := by
      let S : Finset ℂ_[p] :=
        insert ((a : T) : ℂ_[p])
          (Finset.image (fun c : intSubring p T ↦ ((c : T) : ℂ_[p])) f.coeffs)
      have hST : (S : Set ℂ_[p]) ⊆ T := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx
        · exact (a : T).2
        · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
          exact (c : T).2
      refine ⟨IntermediateField.adjoin F (S : Set ℂ_[p]),
        IntermediateField.finiteDimensional_adjoin fun x hx ↦ ?_,
        IntermediateField.adjoin_le_iff.mpr hST,
        IntermediateField.subset_adjoin F _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)),
        fun n ↦ ?_⟩
      · exact ((Algebra.IsAlgebraic.isAlgebraic (R := F) (⟨x, hST hx⟩ : T)).algebraMap
          (A := ℂ_[p])).isIntegral
      · by_cases hn : f.coeff n = 0
        · rw [hn]
          exact zero_mem _
        · exact IntermediateField.subset_adjoin F _ (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (coeff_mem_coeffs hn))))
    have := henselianLocalRing_intSubring p L inferInstance
    let ι : intSubring p L →+* intSubring p T :=
      ((IntermediateField.inclusion hLT).toRingHom.comp (intSubring p L).subtype).codRestrict
        (intSubring p T).toSubring fun x ↦ x.2
    have hloc : IsLocalHom ι := ⟨fun x hx ↦ by
      rw [isUnit_intSubring_iff] at hx ⊢
      exact hx⟩
    have hrange (c : intSubring p T) (hc : ((c : T) : ℂ_[p]) ∈ L) : c ∈ ι.range :=
      ⟨⟨⟨_, hc⟩, c.2⟩, rfl⟩
    obtain ⟨a', rfl⟩ := hrange a haL
    have hlift : f ∈ lifts ι := (lifts_iff_coeff_lifts _).mpr fun n ↦ hrange _ (hfL n)
    obtain ⟨g, rfl, -, hg⟩ := lifts_and_natDegree_eq_and_monic hlift hf
    rw [eval_map_apply] at ha
    rw [derivative_map, eval_map_apply] at hfa
    obtain ⟨b, hb, hba⟩ := HenselianLocalRing.is_henselian g hg a'
      ((mem_maximalIdeal _).mpr fun h ↦ (mem_maximalIdeal _).mp ha (h.map ι))
      (isUnit_of_map_unit ι _ hfa)
    refine ⟨ι b, ?_, ?_⟩
    · rw [IsRoot.def, eval_map_apply, hb.eq_zero, map_zero]
    · rw [← map_sub]
      exact (mem_maximalIdeal _).mpr fun h ↦
        (mem_maximalIdeal _).mp hba (isUnit_of_map_unit ι _ h)

omit [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] [IsScalarTower ℚ_[p] F ℂ_[p]] in
theorem isIntegral_of_mem_primeToPRootsOfUnity {x : ℂ_[p]} (hx : x ∈ primeToPRootsOfUnity p) :
    IsIntegral F x := by
  obtain ⟨m, hm, -, hx⟩ := hx
  exact IsIntegral.of_pow hm (by rw [hx]; exact isIntegral_one)

omit [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] [IsScalarTower ℚ_[p] F ℂ_[p]] in
instance isAlgebraic_unramifiedClosure : Algebra.IsAlgebraic F (unramifiedClosure p F) :=
  IntermediateField.isAlgebraic_adjoin fun _ hx ↦ isIntegral_of_mem_primeToPRootsOfUnity p hx

/-- `F^{ur}` has the value group of `F`. -/
theorem exists_norm_eq_of_mem_unramifiedClosure {x : ℂ_[p]} (hx : x ∈ unramifiedClosure p F)
    (hx0 : x ≠ 0) : ∃ y : F, ‖algebraMap F ℂ_[p] y‖ = ‖x‖ := by
  refine exists_norm_eq_of_mem_adjoin_primeToPRootsOfUnity p ?_ hx0
  rwa [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    fun _ hx ↦ (isIntegral_of_mem_primeToPRootsOfUnity p hx).isAlgebraic]

omit [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] [IsScalarTower ℚ_[p] F ℂ_[p]] in
/-- The valuation ring of `F^{ur}` maps onto the residue field of `ℂ_p`. -/
theorem surjective_residueMap_unramifiedClosure :
    Function.Surjective
      (residueMap (comap_padicComplexInt_intSubring (unramifiedClosure p F))) := by
  intro c
  by_cases hc : c = 0
  · exact ⟨0, by rw [hc, map_zero]⟩
  obtain ⟨z, hz, rfl⟩ := exists_primeToPRootOfUnity_residue_eq p hc
  exact ⟨⟨⟨z, IntermediateField.subset_adjoin F _ hz⟩, z.2⟩, rfl⟩

/-- Let `T ⊆ ℂ_p` contain the finite extension `F` of `ℚ_p` and have the same value group. Then
its valuation ring is a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_exists_norm_eq (T : IntermediateField F ℂ_[p])
    (hT : ∀ x ∈ T, x ≠ 0 → ∃ y : F, ‖algebraMap F ℂ_[p] y‖ = ‖x‖) :
    IsDiscreteValuationRing (intSubring p T) := by
  have hdvr := isDiscreteValuationRing_intSubring_of_finiteDimensional p
    (⊥ : IntermediateField F ℂ_[p])
  let φ : intSubring p (⊥ : IntermediateField F ℂ_[p]) →+* intSubring p T :=
    ((IntermediateField.inclusion (bot_le : ⊥ ≤ T)).toRingHom.comp
      (intSubring p (⊥ : IntermediateField F ℂ_[p])).subtype).codRestrict
        (intSubring p T).toSubring fun x ↦ x.2
  -- every nonzero element of `O_T` is associated to one of `O_F`
  have hass (x : intSubring p T) (hx : x ≠ 0) : ∃ c, Associated (φ c) x := by
    have hx0 : ((x : T) : ℂ_[p]) ≠ 0 := fun h ↦ hx (Subtype.ext (Subtype.ext h))
    obtain ⟨y, hy⟩ := hT _ (x : T).2 hx0
    have hy1 : ‖algebraMap F ℂ_[p] y‖ ≤ 1 := hy ▸ mem_intSubring_iff.mp x.2
    have hy0 : algebraMap F ℂ_[p] y ≠ 0 := by rwa [← norm_ne_zero_iff, hy, norm_ne_zero_iff]
    let c : intSubring p (⊥ : IntermediateField F ℂ_[p]) :=
      ⟨algebraMap F _ y, mem_intSubring_iff.mpr hy1⟩
    have hu : ‖((x : T) : ℂ_[p]) / algebraMap F ℂ_[p] y‖ = 1 := by
      rw [norm_div, hy, div_self (norm_ne_zero_iff.mpr hx0)]
    let u : intSubring p T :=
      ⟨(x : T) / algebraMap F T y, mem_intSubring_iff.mpr hu.le⟩
    have huu : IsUnit u := isUnit_intSubring_iff.mpr hu
    exact ⟨c, huu.unit, Subtype.ext (Subtype.ext (mul_div_cancel₀ _ hy0))⟩
  have hpir : IsPrincipalIdealRing (intSubring p T) := by
    refine ⟨fun I ↦ ?_⟩
    obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal (I.comap φ)).principal
    refine ⟨φ c, le_antisymm (fun x hx ↦ ?_) ?_⟩
    · by_cases hx0 : x = 0
      · rw [hx0]
        exact zero_mem _
      obtain ⟨d, hd⟩ := hass x hx0
      have hdI : d ∈ I.comap φ :=
        Ideal.mem_comap.mpr ((Ideal.mem_iff_of_associated hd).mpr hx)
      rw [hc] at hdI
      exact Ideal.mem_span_singleton.mpr
        ((map_dvd φ (Ideal.mem_span_singleton.mp hdI)).trans hd.dvd)
    · rw [Submodule.span_singleton_le_iff_mem]
      change c ∈ I.comap φ
      rw [hc]
      exact Submodule.mem_span_singleton_self c
  refine { hpir with not_a_field' := fun h ↦ ?_ }
  have hp : ((((p : intSubring p T) : T)) : ℂ_[p]) = p := by simp
  have hmem : (p : intSubring p T) ∈ maximalIdeal (intSubring p T) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_intSubring_iff, hp, norm_natCast_p]
    exact inv_ne_one.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')
  rw [h, Ideal.mem_bot] at hmem
  rw [hmem] at hp
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp.symm

/-- The valuation ring of `F^{ur}` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_unramifiedClosure :
    IsDiscreteValuationRing (intSubring p (unramifiedClosure p F)) :=
  isDiscreteValuationRing_of_exists_norm_eq p _ fun _ hx hx0 ↦
    exists_norm_eq_of_mem_unramifiedClosure p hx hx0

/-- Elements of `T` of the same norm have the same value. -/
theorem valuation_intSubring_eq_of_norm_eq {k : Type} [Field k]
    [Algebra k ℂ_[p]] {T : IntermediateField k ℂ_[p]} {x y : T}
    (h : ‖(x : ℂ_[p])‖ = ‖(y : ℂ_[p])‖) :
    (intSubring p T).valuation x = (intSubring p T).valuation y := by
  by_cases hy : y = 0
  · have hx : x = 0 := by simpa [hy] using h
    rw [hx, hy]
  have hy0 : ‖(y : ℂ_[p])‖ ≠ 0 := by simpa using hy
  have hu : ‖((x / y : T) : ℂ_[p])‖ = 1 := by
    rw [IntermediateField.coe_div, norm_div, h, div_self hy0]
  have huu : IsUnit (⟨x / y, mem_intSubring_iff.mpr hu.le⟩ : intSubring p T) :=
    isUnit_intSubring_iff.mpr hu
  exact (ValuationSubring.valuation_eq_iff _ _ _).mpr ⟨huu.unit, div_mul_cancel₀ x hy⟩

end SectionConjecture.CpExt
