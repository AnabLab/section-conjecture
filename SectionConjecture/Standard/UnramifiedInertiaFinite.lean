import Mathlib.FieldTheory.PurelyInseparable.Tower
import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.Standard.ValuationInertia
import TauCeti.NumberTheory.RamificationInertia.SeparableDegree

/-!
# Unramified subextensions lie in the inertia field

Let `O` be a discrete valuation ring of a field `K`, `Ω` a normal extension of `K` and `W` a
valuation subring of `Ω` over `O`. This file proves that the inertia group of `W` fixes every
intermediate field `E` on which `W` is unramified over `O` (`le_fixedField_inertiaSubgroup`):
every value of `W` on `E^×` is a value on `K^×`, and the residues of `W ∩ E` are separable over
the residue field of `O`. This gives `Standard.fieldRange_le_fixedField_inertia_of_unramified`
(`Standard/UnramifiedInertiaField.lean`). The proof reduces to finite Galois extensions of
Dedekind domains.

* `inertia_le_of_ramificationIdx_eq_one`: let `B / A` be a finite flat extension of domains
  with Galois group `G`, `H ≤ G` and `C` a ring under `B` with `B / C` flat and Galois with group
  `H`. If a prime `P` of `B` is unramified over `A` at `C` (the prime `P ∩ C` has ramification
  index `1` and separable residue field over `A`), then the inertia group of `P` lies in `H`.
  The inertia groups of `P` in `G` and in `H` have orders `e · fᵢ`, where `fᵢ` is the
  inseparable residue degree (`Ideal.card_inertia_eq_ramificationIdxIn_mul_finInsepDegree`,
  J.-P. Serre, *Local Fields*, Chapter I, §7, Proposition 21 a)). Both `e` and `fᵢ` are
  multiplicative in `A ⊆ C ⊆ B` and equal to `1` for `P ∩ C` over `A`, so the two groups have
  the same order. The second is the intersection of the first with `H` (Proposition 22 a)).
* `ramificationIdx_eq_one_of_le` and `isSeparable_quotient_of_ringHom` check the two conditions
  on `P ∩ C` by values and by residues.
* `mem_fixingSubgroup_of_unramified`: let `M ⊆ Ω` be finite Galois over `K` and `F` an
  intermediate field of `M / K` on which `W` is unramified over `O`. Then every element of
  `Gal(M / K)` acting trivially on the residue field of `W ∩ M` fixes `F`. Apply
  `inertia_le_of_ramificationIdx_eq_one` to the integral closure `B` of `O` in `M`, the centre
  `P` of `W` on `B`, `H = Gal(M / F)` and `C = B^H`, the integral closure of `O` in `F`.
* `apply_eq_of_isSeparable`: the inertia group of `W` fixes the elements `y ∈ E` separable over
  `K`. Take for `M` the normal closure of `K(y)` in `Ω` and for `F` the field `K(y)`.
* `le_fixedField_inertiaSubgroup`: every `x ∈ E` has a power `x^{q^n}` separable over `K`.
* `isSeparable_residue_algebraMap`: for `K ⊆ L ⊆ Ω`, the residues in `κ(W)` of `W ∩ L` are
  separable over `κ(O)` if `κ(W ∩ L)` is.
-/
namespace SectionConjecture.Standard.UnramifiedInertia

open IsLocalRing IntermediateField FundamentalInequality

section Ideals

attribute [local instance] Ideal.Quotient.field

/-- **Unramified primes of a subring are fixed by inertia.** Let `B / A` be a finite flat
extension of domains with finite Galois group `G`, `H` a subgroup of `G` and `C` an `A`-algebra
under `B` such that `B / C` is flat with Galois group `H`. Let `P` be a maximal ideal of `B`
over a maximal ideal `p` of `A`. If `P ∩ C` is unramified over `p`, with separable residue
extension, then the inertia group of `P` lies in `H`.

J.-P. Serre, *Local Fields*, Springer GTM 67, 1979, Chapter I, §7, p. 22: Proposition 21 a)
in the form `|T| = e · fᵢ` (`Ideal.card_inertia_eq_ramificationIdxIn_mul_finInsepDegree`) and
Proposition 22 a) (`T(B / C) = T(B / A) ∩ H`). No separability of the residue extension of `P`
over `p` is assumed. -/
theorem inertia_le_of_ramificationIdx_eq_one {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] [IsDomain A] [IsDomain B] [IsDomain C] [Algebra A B] [Algebra A C]
    [Algebra C B] [IsScalarTower A C B] [Module.Finite A B] [Module.Flat A B]
    [Module.Flat C B] (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] (H : Subgroup G) [IsGaloisGroup H C B] (p : Ideal A) [p.IsMaximal]
    (P : Ideal B) [P.IsMaximal] [P.LiesOver p] (he : (P.under C).ramificationIdx A = 1)
    [Algebra.IsSeparable (A ⧸ p) (C ⧸ P.under C)] :
    P.inertia G ≤ H := by
  have : Module.Finite C B := Module.Finite.of_restrictScalars_finite A C B
  have : (P.under C).IsMaximal := Ideal.IsMaximal.under C P
  -- the orders of the two inertia groups
  have hG := Ideal.card_inertia_eq_ramificationIdxIn_mul_finInsepDegree (G := G) p P
  have hH := Ideal.card_inertia_eq_ramificationIdxIn_mul_finInsepDegree (G := H) (P.under C) P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G] at hG
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (P.under C) P H] at hH
  -- the towers `A ⊆ C ⊆ B`
  have htower := Ideal.ramificationIdx_tower (R := A) (P.under C) P
  have : IsScalarTower (A ⧸ p) (C ⧸ P.under C) (B ⧸ P) := IsScalarTower.of_algebraMap_eq' (by
    ext x
    simp only [RingHom.comp_apply, Ideal.Quotient.algebraMap_mk_of_liesOver]
    rw [IsScalarTower.algebraMap_apply A C B])
  have : Algebra.IsAlgebraic (A ⧸ p) (C ⧸ P.under C) :=
    Algebra.IsAlgebraic.tower_bot_of_injective (A := B ⧸ P) (RingHom.injective _)
  have hins := Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic
    (A ⧸ p) (C ⧸ P.under C) (B ⧸ P)
  rw [(isSeparable_iff_finInsepDegree_eq_one _ _).mp inferInstance, one_mul] at hins
  rw [he, one_mul] at htower
  -- `T(B / C) = T(B / A) ∩ H` has the order of `T(B / A)`
  have hcard : Nat.card ((P.inertia G).subgroupOf H) = Nat.card (P.inertia G) := by
    rw [AddSubgroup.subgroupOf_inertia, hG, hH, htower, hins]
  have heq := Subgroup.eq_of_le_of_card_ge (inf_le_left : P.inertia G ⊓ H ≤ P.inertia G) (by
    rw [← Subgroup.subgroupOf_map_subtype, Subgroup.card_map_of_injective H.subtype_injective,
      hcard])
  rw [← heq]
  exact inf_le_right

/-- **An unramified prime, by values.** Let `C` be a Dedekind domain over a discrete valuation
ring `O` with uniformizer `π`, and `Q` a prime of `C` over the maximal ideal of `O`. Let `v` be
a valuation on `C` with `0 < v(π) < 1` and `v ≤ v(π)` on `Q`. Then `Q` is unramified over `O`:
`v ≤ v(π)²` on `Q²`, so `π ∉ Q²`. -/
theorem ramificationIdx_eq_one_of_le {O C Γ : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing C] [IsDedekindDomain C] [Algebra O C]
    [Module.IsTorsionFree O C] [LinearOrderedCommGroupWithZero Γ] (v : Valuation C Γ)
    (Q : Ideal C) [Q.IsPrime] [Q.LiesOver (maximalIdeal O)] {π : O} (hπ : Irreducible π)
    (hπ0 : v (algebraMap O C π) ≠ 0) (hπ1 : v (algebraMap O C π) < 1)
    (hQ : ∀ c ∈ Q, v c ≤ v (algebraMap O C π)) : Q.ramificationIdx O = 1 := by
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (maximalIdeal O) Q
    (IsDiscreteValuationRing.not_a_field O)]
  refine Ideal.ramificationIdx'_spec (by
    rw [pow_one]
    exact Ideal.map_le_of_le_comap (le_of_eq (Q.over_def (maximalIdeal O)))) fun hle ↦ ?_
  have hQ2 (c : C) (hc : c ∈ Q ^ 2) : v c ≤ v (algebraMap O C π) ^ 2 := by
    rw [pow_two] at hc
    refine Submodule.mul_induction_on hc (fun m hm n hn ↦ ?_) fun x x' hx hx' ↦ ?_
    · rw [map_mul, pow_two]
      exact mul_le_mul' (hQ m hm) (hQ n hn)
    · exact (v.map_add _ _).trans (max_le hx hx')
  have h := hQ2 _ (hle (Ideal.mem_map_of_mem _ hπ.not_isUnit))
  rw [pow_two] at h
  exact (not_le.mpr (mul_lt_of_lt_one_right (zero_lt_iff.mpr hπ0) hπ1)) h

/-- **A separable residue field, by residues.** Let `Q` be a maximal ideal of an algebra `C` over
a local ring `O`, lying over the maximal ideal. If a ring map `φ : C → R` to a field over `κ(O)`
vanishes on `Q`, is compatible with `O → C` and has values separable over `κ(O)`, then `C ⧸ Q` is
separable over `O ⧸ 𝔪_O`: it embeds into `R` over `κ(O)`. -/
theorem isSeparable_quotient_of_ringHom {O C R : Type*} [CommRing O] [IsLocalRing O]
    [CommRing C] [Algebra O C] (Q : Ideal C) [Q.IsMaximal] [Q.LiesOver (maximalIdeal O)]
    [Field R] [Algebra (ResidueField O) R] (φ : C →+* R) (hφ : ∀ c ∈ Q, φ c = 0)
    (hcomm : ∀ a : O, φ (algebraMap O C a) = algebraMap (ResidueField O) R (residue O a))
    (hsep : ∀ c, IsSeparable (ResidueField O) (φ c)) :
    Algebra.IsSeparable (O ⧸ maximalIdeal O) (C ⧸ Q) := by
  let _ : Algebra (ResidueField O) (C ⧸ Q) :=
    Ideal.Quotient.algebraOfLiesOver Q (maximalIdeal O)
  let ψ : (C ⧸ Q) →ₐ[ResidueField O] R :=
    { Ideal.Quotient.lift Q φ hφ with
      commutes' := fun r ↦ by
        obtain ⟨a, rfl⟩ := residue_surjective r
        exact (Ideal.Quotient.lift_mk Q φ hφ).trans (hcomm a) }
  have key (x : C ⧸ Q) : IsSeparable (ResidueField O) x := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact IsSeparable.of_algHom _ ψ (hsep c)
  exact ⟨key⟩

end Ideals

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {O : ValuationSubring K}
  [IsDiscreteValuationRing O]

omit [IsDiscreteValuationRing O] in
/-- Let `w` be a valuation subring of `L` over `O` and `B` the integral closure of `O` in `L`. The
centre `𝔐_w = 𝔪_w ∩ B` of `w` on `B` (`closureIdeal`) lies over the maximal ideal of `O`. -/
theorem liesOver_closureIdeal {L : Type*} [Field L] [Algebra K L] [Algebra O L]
    [IsScalarTower O K L] {w : ValuationSubring L} (hw : w.comap (algebraMap K L) = O) :
    (closureIdeal hw).LiesOver (maximalIdeal O) := ⟨by
  ext a
  have ha : ((algebraMap O (integralClosure O L) a : integralClosure O L) : L) =
      algebraMap K L a := IsScalarTower.algebraMap_apply O K L a
  rw [Ideal.under, Ideal.mem_comap, mem_closureIdeal, ← ValuationSubring.coe_mem_nonunits_iff,
    ha, ← mem_nonunits_comap, hw]⟩

/-- If `W ∩ K` is the discrete valuation ring `O`, with uniformizer `π`, a value of `W` on `K`
below `1` is at most `v_W(π)`. -/
theorem valuation_le_of_lt_one (W : ValuationSubring Ω) (hWO : W.comap (algebraMap K Ω) = O)
    {π : O} (hπ : Irreducible π) {k : K} (hk : W.valuation (algebraMap K Ω k) < 1) :
    W.valuation (algebraMap K Ω k) ≤ W.valuation (algebraMap K Ω π) := by
  have hkO : k ∈ O.nonunits := by
    rw [← hWO, mem_nonunits_comap, ValuationSubring.mem_nonunits_iff]
    exact hk
  obtain ⟨hk', hkm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hkO
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ] at hkm
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hkm
  have hkb : (b : K) * (π : K) = k := congrArg Subtype.val hb
  have hb1 : W.valuation (algebraMap K Ω b) ≤ 1 := by
    rw [W.valuation_le_one_iff, ← ValuationSubring.mem_comap, hWO]
    exact b.2
  rw [← hkb, map_mul, map_mul]
  exact mul_le_of_le_one_left' hb1

/-- **Unramified subextensions of a finite Galois extension are fixed by inertia.** Let `M ⊆ Ω`
be finite Galois over `K`, `W` a valuation subring of `Ω` over the discrete valuation ring `O`,
and `F` an intermediate field of `M / K` on which `W` is unramified over `O`: every value of `W`
on `F^×` is a value on `K^×`, and the residues of the elements of `W ∩ F` are separable over the
residue field of `O`. Then every element of `Gal(M / K)` that acts trivially on the residue field
of `W ∩ M` fixes `F`.

Let `B` be the integral closure of `O` in `M`, `P` the centre of `W` on `B`, `H = Gal(M / F)` and
`C = B^H`, the integral closure of `O` in `F`. The values of `W` on `P ∩ C` are at most that of a
uniformizer of `O`, so `P ∩ C` is unramified over `O` (`ramificationIdx_eq_one_of_le`), and its
residue field embeds into that of `W` (`isSeparable_quotient_of_ringHom`). So the inertia group
of `P` lies in `H` (`inertia_le_of_ramificationIdx_eq_one`). -/
theorem mem_fixingSubgroup_of_unramified (W : ValuationSubring Ω)
    (hWO : W.comap (algebraMap K Ω) = O) (M : IntermediateField K Ω) [FiniteDimensional K M]
    [IsGalois K M] (F : IntermediateField K M)
    (hval : ∀ z ∈ F, z ≠ 0 → ∃ c : K, W.valuation (z : Ω) = W.valuation (algebraMap K Ω c))
    (hsep : ∀ z ∈ F, ∀ hz : (z : Ω) ∈ W, letI := residueAlgebra hWO
      IsSeparable (ResidueField O) (residue W ⟨z, hz⟩))
    {τ : Gal(M/K)} (hτ : ∀ z : M, (z : Ω) ∈ W → W.valuation ((τ z : Ω) - z) < 1) :
    τ ∈ F.fixingSubgroup := by
  classical
  -- the integral closure `B` of `O` in `M`
  let _ : Algebra O M := ((algebraMap K M).comp O.subtype).toAlgebra
  have : IsScalarTower O K M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FaithfulSMul O M := (faithfulSMul_iff_algebraMap_injective O M).mpr
    ((algebraMap K M).injective.comp Subtype.val_injective)
  have := FaithfulSMul.to_isTorsionFree O M
  have : SMulCommClass Gal(M/K) O M := ⟨fun g a x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, AlgEquiv.smul_def, AlgEquiv.smul_def, map_mul,
      IsScalarTower.algebraMap_apply O K M, AlgEquiv.commutes]⟩
  set B := integralClosure O M
  have : IsFractionRing B M := integralClosure.isFractionRing_of_finite_extension K M
  have : IsGaloisGroup Gal(M/K) O B := IsGaloisGroup.of_isFractionRing Gal(M/K) O B K M
  have : Module.Finite O B := IsIntegralClosure.finite O K M B
  have : Module.IsTorsionFree O B := IsIntegralClosure.isTorsionFree O M
  have : Module.Flat O B := inferInstance
  -- the centre `P` of `W` on `B`
  set w := W.comap (algebraMap M Ω)
  have hw : w.comap (algebraMap K M) = O := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact hWO
  set P := closureIdeal hw
  have : P.IsMaximal := isMaximal_closureIdeal hw
  have : P.LiesOver (maximalIdeal O) := liesOver_closureIdeal hw
  have hP (b : B) : b ∈ P ↔ W.valuation ((b : M) : Ω) < 1 := by
    rw [mem_closureIdeal, ← ValuationSubring.mem_nonunits_iff, mem_nonunits_comap]
    rfl
  -- `H = Gal(M / F)` and `C = B^H`, the integral closure of `O` in `F`
  set H := F.fixingSubgroup
  set C := letI : CommSemiring O := CommRing.toCommSemiring
    letI : Semiring B := CommSemiring.toSemiring (self := CommRing.toCommSemiring)
    FixedPoints.subalgebra O B H
  have : IsGaloisGroup H C B := inferInstance
  have hmemC (b : B) : b ∈ C ↔ ∀ σ ∈ H, σ (b : M) = b :=
    ⟨fun hb σ hσ ↦ congrArg Subtype.val (hb ⟨σ, hσ⟩), fun hb σ ↦ Subtype.ext (hb σ σ.2)⟩
  have hCF (c : C) : ((c : B) : M) ∈ F := by
    rw [← IsGalois.fixedField_fixingSubgroup F]
    exact (mem_fixedField_iff _ _).mpr fun σ hσ ↦ (hmemC c).mp c.2 σ hσ
  let ιCF : C →+* F :=
    { toFun := fun c ↦ ⟨((c : B) : M), hCF c⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let _ : Algebra C F := ιCF.toAlgebra
  let _ : Algebra O F := ((algebraMap K F).comp O.subtype).toAlgebra
  have : IsScalarTower O K F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower O F M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower O C F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsIntegralClosure C O F := by
    refine ⟨fun c d h ↦ Subtype.ext (Subtype.ext (congrArg (fun e : F ↦ (e : M)) h)),
      fun {x} ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
    · refine ⟨⟨⟨x, hx.algebraMap (B := M)⟩, (hmemC _).mpr fun σ hσ ↦ ?_⟩, rfl⟩
      exact (mem_fixingSubgroup_iff F σ).mp hσ (x : M) x.2
    · rintro ⟨c, rfl⟩
      exact isIntegral_algebraMap_iff.mp (c : B).2
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain O K F C
  have : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective C B).mpr Subtype.val_injective
  have : Module.IsTorsionFree C B := FaithfulSMul.to_isTorsionFree C B
  have : Module.Flat C B := @Module.Flat.instOfIsDedekindDomainOfIsTorsionFree C B _ _ _ _ _
  have : Module.IsTorsionFree O C := Module.IsTorsionFree.of_faithfulSMul C O B
  have : Module.Finite C B := Module.Finite.of_restrictScalars_finite O C B
  -- `Q = P ∩ C`, written with the ring structure of `C` used by `Ideal.ramificationIdx`
  set Q := @Ideal.under C CommRing.toCommSemiring B _ _ P
  have : Q.IsMaximal := Ideal.IsMaximal.under C P
  have hQ (c : C) : c ∈ Q ↔ W.valuation (((c : B) : M) : Ω) < 1 := hP c
  have hCW (c : C) : (((c : B) : M) : Ω) ∈ W := mem_of_isIntegral hw (c : B).2
  have halg (a : O) : ((((algebraMap O C a : C) : B) : M) : Ω) = algebraMap K Ω a := by
    rw [IsScalarTower.algebraMap_apply K M Ω]
    rfl
  -- `Q` is unramified over `O`: its values are at most that of a uniformizer `π`
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let ιC : C →+* Ω := (algebraMap M Ω).comp ((B.val : B →ₐ[O] M).toRingHom.comp
    (C.val : C →ₐ[O] B).toRingHom)
  have he : Q.ramificationIdx O = 1 := by
    refine ramificationIdx_eq_one_of_le (W.valuation.comap ιC) Q hπ ?_ ?_ fun c hc ↦ ?_
    · rw [Valuation.comap_apply, Valuation.ne_zero_iff]
      change ((((algebraMap O C π : C) : B) : M) : Ω) ≠ 0
      rw [halg, map_ne_zero]
      exact fun h ↦ hπ.ne_zero (Subtype.ext h)
    · rw [Valuation.comap_apply, ← ValuationSubring.mem_nonunits_iff]
      change ((((algebraMap O C π : C) : B) : M) : Ω) ∈ W.nonunits
      rw [halg, ← mem_nonunits_comap, hWO]
      exact ValuationSubring.coe_mem_nonunits_iff.mpr hπ.not_isUnit
    rw [Valuation.comap_apply, Valuation.comap_apply]
    change W.valuation (((c : B) : M) : Ω) ≤ W.valuation ((((algebraMap O C π : C) : B) : M) : Ω)
    rw [halg]
    have hc' := (hQ c).mp hc
    by_cases hc0 : (((c : B) : M) : Ω) = 0
    · rw [hc0, map_zero]
      exact zero_le
    obtain ⟨k, hk⟩ := hval _ (hCF c) fun h ↦ hc0 (congrArg (fun z : M ↦ (z : Ω)) h)
    rw [hk] at hc' ⊢
    exact valuation_le_of_lt_one W hWO hπ hc'
  -- the residue field of `Q` is separable over that of `O`: it embeds into that of `W`
  have hsepQ : Algebra.IsSeparable (O ⧸ maximalIdeal O) (C ⧸ Q) := by
    let _ : Algebra (ResidueField O) (ResidueField W) := residueAlgebra hWO
    let φ₀ : C →+* W := ιC.codRestrict W hCW
    have hφ₀ (c : C) : φ₀ c = ⟨_, hCW c⟩ := rfl
    refine isSeparable_quotient_of_ringHom Q ((residue W).comp φ₀) (fun c hc ↦ ?_)
      (fun a ↦ ?_) fun c ↦ ?_
    · rw [RingHom.comp_apply, residue_eq_zero_iff, hφ₀, ← ValuationSubring.coe_mem_nonunits_iff,
        ValuationSubring.mem_nonunits_iff]
      exact (hQ c).mp hc
    · rw [RingHom.comp_apply, residueAlgebra_algebraMap_residue, hφ₀]
      exact congrArg (residue W) (Subtype.ext ((halg a).trans (coe_toMap hWO a).symm))
    · rw [RingHom.comp_apply, hφ₀]
      exact hsep _ (hCF c) (hCW c)
  -- the inertia group of `P` lies in `H`, and contains `τ`
  refine inertia_le_of_ramificationIdx_eq_one (A := O) (B := B) (C := C) Gal(M/K) H
    (maximalIdeal O) P he (Ideal.mem_inertia.mpr fun b ↦ ?_)
  rw [hP]
  exact hτ (b : M) (mem_of_isIntegral hw b.2)

/-- **Inertia fixes the separable elements of an unramified subextension.** Let `Ω / K` be
normal, `W` a valuation subring of `Ω` over the discrete valuation ring `O`, and `E` an
intermediate field on which `W` is unramified over `O`: every value of `W` on `E^×` is a value on
`K^×`, and the residues of the elements of `W ∩ E` are separable over the residue field of `O`.
Then an automorphism `σ` of `Ω / K` that acts trivially on the residue field of `W` fixes every
element of `E` separable over `K`.

Apply `mem_fixingSubgroup_of_unramified` to the normal closure `M` of `K(y)` in `Ω`, which is
finite Galois over `K`, the field `K(y)` and the restriction of `σ` to `M`. -/
theorem apply_eq_of_isSeparable [Normal K Ω] (W : ValuationSubring Ω)
    (hWO : W.comap (algebraMap K Ω) = O) (E : IntermediateField K Ω)
    (hval : ∀ z ∈ E, z ≠ 0 → ∃ c : K, W.valuation z = W.valuation (algebraMap K Ω c))
    (hsep : ∀ z ∈ E, ∀ hz : z ∈ W, letI := residueAlgebra hWO
      IsSeparable (ResidueField O) (residue W ⟨z, hz⟩))
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ z ∈ W, W.valuation (σ z - z) < 1) {y : Ω} (hyE : y ∈ E)
    (hy : IsSeparable K y) : σ y = y := by
  -- the normal closure `M` of `K(y)` in `Ω` is finite Galois over `K`
  have : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hy.isIntegral
  set M := normalClosure K K⟮y⟯ Ω
  have hyM : y ∈ M := le_normalClosure K⟮y⟯ (mem_adjoin_simple_self K y)
  have : Algebra.IsSeparable K M := by
    rw [← le_separableClosure_iff]
    calc M ≤ normalClosure K (separableClosure K Ω) Ω :=
          normalClosure_mono _ _ (adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr hy))
      _ = separableClosure K Ω := separableClosure.normalClosure_eq_self K Ω
  have : IsGalois K M := {}
  -- the field `F = K(y)` inside `M` lies in `E`
  set F : IntermediateField K M := K⟮(⟨y, hyM⟩ : M)⟯
  have hFE (z : M) (hz : z ∈ F) : (z : Ω) ∈ E := by
    have h : F.map M.val ≤ E := by
      rw [adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
      exact hyE
    exact h ⟨z, hz, rfl⟩
  -- the restriction `τ` of `σ` to `M` fixes `F`
  set τ : Gal(M/K) := σ.restrictNormal M
  have hτ (z : M) : ((τ z : M) : Ω) = σ z := AlgEquiv.restrictNormal_commutes σ M z
  have hτF := mem_fixingSubgroup_of_unramified W hWO M F
    (fun z hz hz0 ↦ hval _ (hFE z hz) (fun h ↦ hz0 (Subtype.ext h)))
    (fun z hz ↦ hsep _ (hFE z hz)) fun z hz ↦ by
      rw [hτ]
      exact hσ _ hz
  have h := hτ ⟨y, hyM⟩
  rw [(mem_fixingSubgroup_iff F τ).mp hτF ⟨y, hyM⟩ (mem_adjoin_simple_self K _)] at h
  exact h.symm

/-- **Unramified subextensions lie in the inertia field.** Let `Ω / K` be normal, `W` a valuation
subring of `Ω` over the discrete valuation ring `O`, and `E` an intermediate field on which `W` is
unramified over `O`: every value of `W` on `E^×` is a value on `K^×`, and the residues of the
elements of `W ∩ E` are separable over the residue field of `O`. Then the inertia group of `W`
fixes `E`.

For `x ∈ E` some `y = x^{q^n}`, with `q` the characteristic exponent, lies in the separable
closure of `K` in `Ω`, over which `Ω` is purely inseparable. An element of the inertia group fixes
`y` (`apply_eq_of_isSeparable`), so it fixes `x`. -/
theorem le_fixedField_inertiaSubgroup [Normal K Ω] (W : ValuationSubring Ω)
    (hWO : W.comap (algebraMap K Ω) = O) (E : IntermediateField K Ω)
    (hval : ∀ z ∈ E, z ≠ 0 → ∃ c : K, W.valuation z = W.valuation (algebraMap K Ω c))
    (hsep : ∀ z ∈ E, ∀ hz : z ∈ W, letI := residueAlgebra hWO
      IsSeparable (ResidueField O) (residue W ⟨z, hz⟩)) :
    E ≤ fixedField ((W.inertiaSubgroup K).map (W.decompositionSubgroup K).subtype) := by
  intro x hx
  rw [mem_fixedField_iff]
  intro σ hσ
  obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.mp hσ
  have hτW (z : Ω) (hz : z ∈ W) : W.valuation ((τ : Ω ≃ₐ[K] Ω) z - z) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff]
    exact (mem_inertiaSubgroup_iff_sub_mem_nonunits τ).mp hτ ⟨z, hz⟩
  set S := separableClosure K Ω
  set q := ringExpChar S
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap S Ω).injective q
  obtain ⟨n, s, hs⟩ := IsPurelyInseparable.pow_mem S q x
  have hy : IsSeparable K (x ^ q ^ n) := by
    rw [← hs]
    exact mem_separableClosure_iff.mp s.2
  have h := apply_eq_of_isSeparable W hWO E hval hsep τ hτW (pow_mem hx _) hy
  rw [map_pow] at h
  exact iterateFrobenius_inj Ω q n h

omit [IsDiscreteValuationRing O] in
/-- Let `K ⊆ L ⊆ Ω` be fields, `W` a valuation subring of `Ω` and `O_L = W ∩ L`, lying over
`O = W ∩ K`. If the residue field of `O_L` is separable over that of `O`, then so are the residues
in `κ(W)` of the elements of `W ∩ L`: `κ(O_L)` embeds into `κ(W)` over `κ(O)`. -/
theorem isSeparable_residue_algebraMap {L : Type*} [Field L] [Algebra K L] [Algebra L Ω]
    [IsScalarTower K L Ω] {OL : ValuationSubring L} (hO : OL.comap (algebraMap K L) = O)
    (hsep : letI := residueAlgebra hO
      Algebra.IsSeparable (ResidueField O) (ResidueField OL))
    {W : ValuationSubring Ω} (hW : W.comap (algebraMap L Ω) = OL)
    (hWO : W.comap (algebraMap K Ω) = O) {x : L} (hx : algebraMap L Ω x ∈ W) :
    letI := residueAlgebra hWO
    IsSeparable (ResidueField O) (residue W ⟨algebraMap L Ω x, hx⟩) := by
  let _ : Algebra (ResidueField O) (ResidueField OL) := residueAlgebra hO
  let _ : Algebra (ResidueField O) (ResidueField W) := residueAlgebra hWO
  have : Algebra.IsSeparable (ResidueField O) (ResidueField OL) := hsep
  have : IsLocalHom (toMap hW) := isLocalHom_toMap hW
  let f : ResidueField OL →ₐ[ResidueField O] ResidueField W :=
    { ResidueField.map (toMap hW) with
      commutes' := fun r ↦ by
        obtain ⟨a, rfl⟩ := residue_surjective r
        change ResidueField.map (toMap hW) _ = _
        rw [residueAlgebra_algebraMap_residue, residueAlgebra_algebraMap_residue,
          ResidueField.map_residue]
        exact congrArg (residue W) (Subtype.ext (IsScalarTower.algebraMap_apply K L Ω a).symm) }
  have hxOL : x ∈ OL := by
    rw [← hW]
    exact hx
  have hf : f (residue OL ⟨x, hxOL⟩) = residue W ⟨algebraMap L Ω x, hx⟩ :=
    ResidueField.map_residue (toMap hW) ⟨x, hxOL⟩
  rw [← hf]
  exact (Algebra.IsSeparable.isSeparable (ResidueField O) _).map f f.toRingHom.injective

end SectionConjecture.Standard.UnramifiedInertia
