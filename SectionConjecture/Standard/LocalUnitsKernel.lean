import SectionConjecture.Standard.LocalDivisibleVanishing
import SectionConjecture.Standard.LocalCyclotomicIndex

/-!
# Cohomology of the units over an extension with all `q`-power roots of unity

Let `K` be a nonarchimedean local field of characteristic zero, `H` a closed subgroup of
`G_K = Gal(Kˢ/K)` with fixed field `F`, and `n` an integer such that `F` contains the roots of unity
of order `q ^ k` for every prime `q ∣ n` and every `k`. Then multiplication by `n` is bijective on
`Hⁱ(H, (Kˢ)ˣ)` for all `i ≥ 1` (`bijective_nsmul_continuousCohomology_unitsCoeff`). Nothing is
assumed about the divisibility of `Fˣ`.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
  TauCeti.ContinuousCohomology

variable (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {H : Subgroup (AbsoluteGaloisGroup K)}

/-- The `q`-torsion of the Brauer group of the fixed field vanishes when the subgroup
fixes all `q`-power roots of unity. Restriction multiplies the local invariant by the
degree; see Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, Theorem 7.1.8. -/
theorem subsingleton_two_kummerCoeff_of_rootsOfUnity
    (hH : IsClosed (H : Set (AbsoluteGaloisGroup K))) {q : ℕ} (hq : q.Prime)
    (hμ : ∀ (k : ℕ) (h : H) (x : KummerCoeff K (q ^ k)), h • x = x) :
    Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ H (KummerCoeff K q))) := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hqK : IsUnit (q : K) := (Nat.cast_ne_zero.2 hq.ne_zero).isUnit
  let R := (kummerShortExact K q hqK).restrict H
  have := subsingleton_H1_unitsCoeff_of_isClosed K H hH
  have : Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ H (UnitsCoeff K))) :=
    (explicitH1AddEquivContinuousCohomology H (UnitsCoeff K)).symm.injective.subsingleton
  refine subsingleton_of_forall_eq 0 fun y ↦ R.coeffMap_incl_injective (n := 1) ?_
  rw [_root_.map_zero]
  obtain ⟨V, hHV, x, rfl⟩ := exists_openSubgroup_le_resLE_eq
    (ofDiscreteModule_isSmoothDiscrete ℤ (AbsoluteGaloisGroup K) (KummerCoeff K q)) hH y
  obtain ⟨W, hHW, hWV, hd⟩ := exists_open_dvd_relIndex_of_rootsOfUnity K hq hμ V hHV
  let X := ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K)
  let f : ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K q) ⟶ X :=
    ofDiscreteModuleMap (kummerCoeffIncl K q).toIntLinearMap (kummerCoeffIncl_equivariant K q)
  let b := coeffMap ((TopRep.resFunctor ((V : Subgroup (AbsoluteGaloisGroup K)).subtype :
    V →* AbsoluteGaloisGroup K)).map f) 2 x
  have h₁ : (resLE hHV X 2).hom b = coeffMap ((TopRep.resFunctor (H.subtype :
      H →* AbsoluteGaloisGroup K)).map f) 2 ((resLE hHV _ 2).hom x) :=
    ConcreteCategory.congr_hom (coeffMap_comp_resLE hHV f 2) x
  refine h₁.symm.trans ?_
  have hqx : q • x = 0 := nsmul_continuousCohomology_two_eq_zero
    (X := TopRep.res ((V : Subgroup (AbsoluteGaloisGroup K)).subtype :
      V →* AbsoluteGaloisGroup K) (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K q)))
    (fun v ↦ (kummerCoeffIncl_injective K q) ((map_nsmul _ _ _).trans
      ((unitsCoeffPow_eq_nsmul K q _).symm.trans (((kummerSequence_exact K q _).2 ⟨v, rfl⟩).trans
        (_root_.map_zero _).symm)))) x
  have hqb : q • b = 0 := by rw [← map_nsmul, hqx, _root_.map_zero]
  have hW : (resLE hWV X 2).hom b = 0 := resLE_unitsCoeff_eq_zero V W hWV hd b hqb
  have h₂ : (resLE hHV X 2).hom b = (resLE hHW X 2).hom ((resLE hWV X 2).hom b) :=
    (ConcreteCategory.congr_hom (resLE_comp_resLE hHW hWV X 2) b).symm
  rw [h₂, hW]
  exact _root_.map_zero _

omit [CharZero K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem coeffMap_kummer_proj_eq_nsmul {n : ℕ} (hn : IsUnit (n : K))
    (i : ℕ) (x : continuousCohomology i (ofDiscreteModule ℤ H (UnitsCoeff K))) :
    coeffMap (ofDiscreteModuleMap ((kummerShortExact K n hn).restrict H).proj.toIntLinearMap
      ((kummerShortExact K n hn).restrict H).proj_equivariant) i x = n • x := by
  let X := ofDiscreteModule ℤ H (UnitsCoeff K)
  have hφ : ofDiscreteModuleMap ((kummerShortExact K n hn).restrict H).proj.toIntLinearMap
      ((kummerShortExact K n hn).restrict H).proj_equivariant = n • (𝟙 X) := by
    ext v
    exact unitsCoeffPow_eq_nsmul K n v
  rw [hφ]
  have hmap : coeffMap (n • (𝟙 X)) i = n • coeffMap (𝟙 X) i :=
    (ContinuousCohomology.continuousCohomologyFunctor ℤ H i).map_nsmul
  rw [ContinuousCohomology.coeffMap_id] at hmap
  rw [hmap]
  rfl

private theorem subsingleton_add_two_kummerCoeff_of_rootsOfUnity
    (hH : IsClosed (H : Set (AbsoluteGaloisGroup K))) {q : ℕ} (hq : q.Prime)
    (hμ : ∀ (k : ℕ) (h : H) (x : KummerCoeff K (q ^ k)), h • x = x) (i : ℕ) :
    Subsingleton (continuousCohomology (i + 2) (ofDiscreteModule ℤ H (KummerCoeff K q))) := by
  cases i with
  | zero => exact subsingleton_two_kummerCoeff_of_rootsOfUnity K hH hq hμ
  | succ i =>
    have : Fact q.Prime := ⟨hq⟩
    have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
    have hqK : IsUnit (q : K) := (Nat.cast_ne_zero.2 hq.ne_zero).isUnit
    have hcd : cohomologicalDimensionAt.{0} q H ≤ (2 : ℕ) :=
      (cohomologicalDimensionAt_le_of_isClosed hH).trans
        (cohomologicalDimensionAt_absoluteGaloisGroup_le_two_of_h3_kummerCoeff hqK
          (subsingleton_h3_kummerCoeff_of_isClosed hqK))
    have hμ1 : ∀ (h : H) (x : KummerCoeff K q), h • x = x := by
      exact (pow_one q) ▸ hμ 1
    rw [subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
      (KummerCoeff K q) (natCard_kummerCoeff hqK) hμ1]
    exact subsingleton_cohomFp_of_cohomologicalDimensionAt_le hcd (by omega)

/-- **Multiplication by `n` is bijective on `Hⁱ(H, (Kˢ)ˣ)`, `i ≥ 1`,** if `H` fixes the roots of
unity of order `q ^ k` for all primes `q ∣ n` and all `k`. In degree one the group vanishes by
Hilbert 90. In degree two it is `Br(F)`, whose `q`-torsion vanishes because `q ^ ∞` divides the
degree `[F : K]`. In higher degrees one uses that `G_K` has cohomological dimension two.

J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
proof of (8.5.5), p. 477, and Corollary 7.1.6 and Theorem 7.1.8.
The proof applies Kummer exactness after killing `Hʲ(H, μ_q)` for every `j ≥ 2`. -/
theorem bijective_nsmul_continuousCohomology_unitsCoeff
    (hH : IsClosed (H : Set (AbsoluteGaloisGroup K))) {n : ℕ} (hn : n ≠ 0)
    (hμ : ∀ q : ℕ, q.Prime → q ∣ n → ∀ (k : ℕ) (h : H) (x : KummerCoeff K (q ^ k)), h • x = x)
    (i : ℕ) :
    Function.Bijective fun x : continuousCohomology (i + 1)
      (ofDiscreteModule ℤ H (UnitsCoeff K)) ↦ n • x := by
  have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have : R1Space H := inferInstance
  have : WeaklyLocallyCompactSpace H :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  have : LocallyCompactSpace H := WeaklyLocallyCompactSpace.locallyCompactSpace
  cases i with
  | zero =>
    have := subsingleton_H1_unitsCoeff_of_isClosed K H hH
    have : Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ H (UnitsCoeff K))) :=
      (explicitH1AddEquivContinuousCohomology H (UnitsCoeff K)).symm.injective.subsingleton
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | succ i =>
    have hprime (q : ℕ) (hq : q.Prime)
        (hμq : ∀ (k : ℕ) (h : H) (x : KummerCoeff K (q ^ k)), h • x = x) :
        Function.Bijective fun x : continuousCohomology (i + 2)
          (ofDiscreteModule ℤ H (UnitsCoeff K)) ↦ q • x := by
      have hqK : IsUnit (q : K) := (Nat.cast_ne_zero.2 hq.ne_zero).isUnit
      have := subsingleton_add_two_kummerCoeff_of_rootsOfUnity K hH hq hμq i
      have := subsingleton_add_two_kummerCoeff_of_rootsOfUnity K hH hq hμq (i + 1)
      let R := (kummerShortExact K q hqK).restrict H
      have hb : Function.Bijective (coeffMap
          (ofDiscreteModuleMap R.proj.toIntLinearMap R.proj_equivariant) (i + 2)) :=
        ⟨R.coeffMap_proj_injective, R.coeffMap_proj_surjective⟩
      have heq : (fun x ↦ coeffMap (ofDiscreteModuleMap R.proj.toIntLinearMap
          R.proj_equivariant) (i + 2) x) = fun x ↦ q • x :=
        funext (coeffMap_kummer_proj_eq_nsmul K hqK (i + 2))
      exact heq ▸ hb
    change Function.Bijective fun x : continuousCohomology (i + 2)
      (ofDiscreteModule ℤ H (UnitsCoeff K)) ↦ n • x
    induction n using Nat.recOnMul with
    | zero => exact (hn rfl).elim
    | one =>
      exact ⟨fun _ _ h ↦ by simpa using h, fun y ↦ ⟨y, by simp⟩⟩
    | prime q hq => exact hprime q hq (hμ q hq dvd_rfl)
    | mul a b iha ihb =>
      have ha := iha (left_ne_zero_of_mul hn)
        (fun q hq hd ↦ hμ q hq (hd.trans (dvd_mul_right a b)))
      have hb := ihb (right_ne_zero_of_mul hn)
        (fun q hq hd ↦ hμ q hq (hd.trans (dvd_mul_left b a)))
      simpa only [Function.comp_def, mul_nsmul] using hb.comp ha

end SectionConjecture.Standard
