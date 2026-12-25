import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.Standard.DecompositionResidue
import SectionConjecture.Standard.InertiaNorm
import SectionConjecture.Standard.ValuationConjugate

/-!
# The inertia field is unramified

Let `Ω` be an algebraic closure of a field `k`, `W` a valuation subring of `Ω` such that `W ∩ k`
is a discrete valuation ring, and `T` the inertia field of `W`: the elements of the separable
closure `K^s` of `k` in `Ω` fixed by the inertia group of `W`. Then `W ∩ T` is a discrete
valuation ring, and a uniformizer of `W ∩ k` is one of `W ∩ T` (`isDiscreteValuationRing_comap`).
This proves `Standard.isDiscreteValuationRing_inertiaField` (`Standard/InertiaFieldRing.lean`).

The proof reduces to finite Galois extensions, where it is a counting argument that needs no
hypothesis on the residue fields.

* `ramificationIdx_under_eq_one`: let `B / A` be a finite flat extension of domains with Galois
  group `G`, `P` a prime of `B` over a maximal ideal `p` of `A`, `I` its inertia group and `C`
  a ring with `B / C` flat and Galois with group `I`. Then `P ∩ C` is unramified over `A`.
  Write `e, f` for the ramification index and inertia degree of `P` over `p`, `e', f'` for those
  of `P` over `P ∩ C`, `e_C, f_C` for those of `P ∩ C` over `p`, and `s` for the order of
  `Aut(κ(P) / κ(p))`. The fundamental identity and `D / I ≅ Aut(κ(P) / κ(p))`, for the
  stabilizer `D` of `P`, give `e f = |D| = |I| s`. Since `P` is the only prime of `B` over
  `P ∩ C`, also `|I| = e' f'`. The group `I` acts trivially on `κ(P)` and maps onto
  `Aut(κ(P) / κ(P ∩ C))`, so `Aut(κ(P) / κ(p))` embeds into the `κ(p)`-embeddings of
  `κ(P ∩ C)` into `κ(P)`, and `s ≤ f_C`. With `e = e_C e'` and `f = f_C f'` this gives
  `e_C f_C e' f' = e' f' s ≤ e' f' f_C`, hence `e_C = 1`.
* `exists_valuation_eq_zpow`: for `L / k` finite Galois and `w` a valuation subring of `L` over
  the discrete valuation ring `A = w ∩ k`, apply this to the integral closure `B` of `A` in `L`,
  the centre `P` of `w` on `B` and `C = B^I`, the integral closure of `A` in the fixed field of
  `I`. An element of `L` fixed by the elements of `Gal(L / k)` that preserve `w` and act
  trivially on its residue field is fixed by `I`, so its valuation is a power of that of a
  uniformizer of `A`.
* `exists_mem_inertiaSubgroup_restrict_eq`: an element of the inertia group of `W ∩ M`, for
  `M ⊆ K^s` finite Galois over `k`, is the restriction of an element of the inertia group of
  `W`. Lift it to `K^s`, move it into the decomposition group (`exists_smul_eq_of_comap_eq`) and
  correct its action on the residue field (`exists_galois_residue_eq`); then extend it to `Ω`.
  Since `Ω / K^s` is purely inseparable, an automorphism of `Ω` that is inertial on `K^s` is
  inertial on `Ω` (`mem_inertiaSubgroup_map_of_separableClosure`).
-/

namespace SectionConjecture.Standard.InertiaFieldUnramified

open Ideal
open scoped Pointwise

section Counting

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [IsDomain A] [IsDomain B]
  [IsDomain C] [Algebra A B] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
  [Module.Finite A B] [Module.Flat A B] [Module.Flat C B]
  (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
  (p : Ideal A) [p.IsMaximal] (P : Ideal B) [P.IsPrime] [P.LiesOver p]
  [IsGaloisGroup (P.inertia G) C B]

include p G in
/-- **The inertia field of a finite Galois extension is unramified.** Let `B / A` be a finite
flat extension of domains with Galois group `G`, `P` a prime of `B` over a maximal ideal `p` of
`A`, and `C` an `A`-algebra under `B` such that `B / C` is flat with Galois group the inertia
group of `P`. Then `P ∩ C` is unramified over `A`. No separability of residue fields is
assumed. -/
theorem ramificationIdx_under_eq_one : (P.under C).ramificationIdx A = 1 := by
  classical
  set I := P.inertia G
  set PE := P.under C
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p
  have : Module.Finite C B := Module.Finite.of_restrictScalars_finite A C B
  have : PE.IsMaximal := Ideal.IsMaximal.under C P
  have : PE.LiesOver p := ⟨by rw [Ideal.under_under, ← P.over_def p]⟩
  -- the fundamental identity and the orbit of `P`
  have hgef := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B G
  rw [ramificationIdxIn_eq_ramificationIdx p P G, inertiaDegIn_eq_inertiaDeg p P G] at hgef
  have horb : (p.primesOver B).ncard * Nat.card (MulAction.stabilizer G P) = Nat.card G := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver A B G p P]
    simpa using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G P)
  have hD : Nat.card (MulAction.stabilizer G P) =
      Nat.card I * Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) := by
    have h := Nat.card_congr (Ideal.Quotient.stabilizerQuotientInertiaEquiv G p P).toEquiv
    rw [← h, ← ((P.inertia G).subgroupOf (MulAction.stabilizer G P)).card_mul_index,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inertia_le_stabilizer (M := G) P)).toEquiv,
      AddSubgroup.subgroupOf_inertia]
    rfl
  -- the extension `C ⊆ B`, with group `I`, has `P` as its only prime over `PE`
  have hI := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn PE B I
  rw [ramificationIdxIn_eq_ramificationIdx PE P I, inertiaDegIn_eq_inertiaDeg PE P I] at hI
  have hone : PE.primesOver B = {P} := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver C B I PE P]
    ext Q
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact inertia_le_stabilizer (M := G) P g.2
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  rw [hone, Set.ncard_singleton, one_mul] at hI
  -- `I` acts trivially on `B / P`, and is onto `Aut((B / P) / (C / PE))`
  have htriv : ∀ χ : (B ⧸ P) ≃ₐ[C ⧸ PE] (B ⧸ P), χ = 1 := by
    intro χ
    obtain ⟨g, rfl⟩ := Ideal.Quotient.stabilizerHom_surjective I PE P χ
    have hg : g ∈ (Ideal.Quotient.stabilizerHom P PE I).ker := by
      rw [Ideal.Quotient.ker_stabilizerHom]
      exact fun x ↦ g.1.2 x
    exact MonoidHom.mem_ker.mp hg
  -- so `Aut((B / P) / (A / p))` embeds into `Hom_{A / p}(C / PE, B / P)`
  let := Ideal.Quotient.field p
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field PE
  have : IsScalarTower (A ⧸ p) (C ⧸ PE) (B ⧸ P) := IsScalarTower.of_algebraMap_eq <| by
    rintro ⟨x⟩
    simp [Submodule.Quotient.quot_mk_eq_mk, IsScalarTower.algebraMap_apply A (C ⧸ PE) (B ⧸ P)]
  have : Module.Finite (A ⧸ p) (C ⧸ PE) :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom (A ⧸ p) (C ⧸ PE) (B ⧸ P)).toLinearMap
      (RingHom.injective _)
  have hs : Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) ≤ PE.inertiaDeg A := by
    rw [inertiaDeg_eq_of_isMaximal p PE]
    refine le_trans (Nat.card_le_card_of_injective (fun χ : (B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P) ↦
      (χ : (B ⧸ P) →ₐ[A ⧸ p] (B ⧸ P)).comp (IsScalarTower.toAlgHom (A ⧸ p) (C ⧸ PE) (B ⧸ P)))
      fun χ₁ χ₂ h ↦ ?_) (card_algHom_le_finrank _ _ _)
    have hc (c : C ⧸ PE) : χ₁ (algebraMap _ _ c) = χ₂ (algebraMap _ _ c) := by
      simpa using DFunLike.congr_fun h c
    have key := htriv (AlgEquiv.ofRingEquiv (f := (χ₁.trans χ₂.symm).toRingEquiv) fun c ↦ by
      change χ₂.symm (χ₁ (algebraMap _ _ c)) = _
      rw [hc, AlgEquiv.symm_apply_apply])
    ext y
    have hy := AlgEquiv.congr_fun key y
    change χ₂.symm (χ₁ y) = y at hy
    exact (AlgEquiv.symm_apply_eq χ₂).mp hy
  -- the towers, and the count
  have he := ramificationIdx_tower (R := A) PE P
  have hf := inertiaDeg_tower (R := A) PE P
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hg0 : (p.primesOver B).ncard ≠ 0 := by
    intro h
    rw [h, zero_mul] at hgef
    omega
  have hef : P.ramificationIdx A * P.inertiaDeg A =
      P.ramificationIdx C * P.inertiaDeg C * Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) := by
    rw [hI, ← hD]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) (hgef.trans horb.symm)
  have hef0 : P.ramificationIdx A * P.inertiaDeg A ≠ 0 := by
    intro h
    rw [h, mul_zero] at hgef
    omega
  rw [he, hf] at hef hef0
  have hX : 0 < P.ramificationIdx C * P.inertiaDeg C * PE.inertiaDeg A := by
    refine Nat.pos_of_ne_zero fun h ↦ hef0 ?_
    rw [show PE.ramificationIdx A * P.ramificationIdx C * (PE.inertiaDeg A * P.inertiaDeg C) =
      PE.ramificationIdx A * (P.ramificationIdx C * P.inertiaDeg C * PE.inertiaDeg A) by ring,
      h, mul_zero]
  have h1 : PE.ramificationIdx A * (P.ramificationIdx C * P.inertiaDeg C * PE.inertiaDeg A) ≤
      1 * (P.ramificationIdx C * P.inertiaDeg C * PE.inertiaDeg A) := by
    calc _ = P.ramificationIdx C * P.inertiaDeg C * Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) := by
          rw [← hef]
          ring
      _ ≤ _ := by
          rw [one_mul]
          exact Nat.mul_le_mul_left _ hs
  have h2 := Nat.le_of_mul_le_mul_right h1 hX
  have h3 : PE.ramificationIdx A ≠ 0 := fun h ↦ hef0 (by rw [h]; ring)
  omega

end Counting

section Localization

open IsLocalRing

/-- If a nonzero prime `Q` of a Dedekind domain `C` over a discrete valuation ring `A` is
unramified over `A`, then a uniformizer `π` of `A` is one of `C_Q`: every nonzero `c ∈ C` is
`c s = t π^n` with `s, t ∉ Q`. -/
theorem exists_mul_eq_mul_pow {A C : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing C] [IsDedekindDomain C] [Algebra A C] (Q : Ideal C)
    [Q.IsPrime] (hQ : Q.under A = maximalIdeal A) (hQ0 : Q ≠ ⊥) (he : Q.ramificationIdx A = 1)
    {π : A} (hπ : Irreducible π) {c : C} (hc : c ≠ 0) :
    ∃ (n : ℕ) (s t : C), s ∉ Q ∧ t ∉ Q ∧ c * s = t * algebraMap A C π ^ n := by
  classical
  rw [ramificationIdx_def, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one, Module.length_eq_one_iff,
    isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def, IsLocalRing.isMaximal_iff, hQ,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ, Ideal.map_span,
    Set.image_singleton] at he
  have : IsDiscreteValuationRing (Localization.AtPrime Q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hQ0 _
  have hπ' : Irreducible (algebraMap A (Localization.AtPrime Q) π) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr he.symm
  have hinj := IsLocalization.injective (Localization.AtPrime Q) Q.primeCompl_le_nonZeroDivisors
  have hc' : algebraMap C (Localization.AtPrime Q) c ≠ 0 := (map_ne_zero_iff _ hinj).mpr hc
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hπ'
  obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.mk'_surjective Q.primeCompl (u : Localization.AtPrime Q)
  dsimp only at hts
  refine ⟨n, s, t, s.2, fun ht ↦ ?_, hinj ?_⟩
  · have hm := (IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime Q) Q t s).mpr ht
    rw [hts] at hm
    exact (IsLocalRing.mem_maximalIdeal _).mp hm u.isUnit
  · rw [map_mul, map_mul, map_pow, hu, ← hts, ← IsScalarTower.algebraMap_apply]
    calc _ = IsLocalization.mk' (Localization.AtPrime Q) t s * algebraMap C _ s *
          algebraMap A (Localization.AtPrime Q) π ^ n := by ring
      _ = _ := by rw [IsLocalization.mk'_spec]

end Localization

section FiniteLevel

open IsLocalRing FundamentalInequality

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
  {w : ValuationSubring L} {A : ValuationSubring k} (hw : w.comap (algebraMap k L) = A)
  [IsDiscreteValuationRing A]

include hw in
/-- Let `L / k` be finite Galois and `w` a valuation subring of `L` over the discrete valuation
ring `A = w ∩ k`, with uniformizer `π`. If `x ≠ 0` is fixed by every element of `Gal(L / k)`
that preserves `w` and acts trivially on its residue field, then `v_w(x)` is a power of
`v_w(π)`. -/
theorem exists_valuation_eq_zpow {x : L} (hx0 : x ≠ 0)
    (hx : ∀ σ : Gal(L/k), (∀ y, σ y ∈ w ↔ y ∈ w) → (∀ y ∈ w, w.valuation (σ y - y) < 1) →
      σ x = x)
    {π : A} (hπ : Irreducible π) :
    ∃ n : ℤ, w.valuation x = w.valuation (algebraMap k L π) ^ n := by
  classical
  let _ : Algebra A L := ((algebraMap k L).comp A.subtype).toAlgebra
  have : IsScalarTower A k L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr
    ((algebraMap k L).injective.comp Subtype.val_injective)
  have : SMulCommClass Gal(L/k) A L := ⟨fun g a x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, AlgEquiv.smul_def, AlgEquiv.smul_def, map_mul,
      IsScalarTower.algebraMap_apply A k L, AlgEquiv.commutes]⟩
  set B := integralClosure A L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension k L
  have : IsGaloisGroup Gal(L/k) A B := IsGaloisGroup.of_isFractionRing Gal(L/k) A B k L
  have : Module.Finite A B := IsIntegralClosure.finite A k L B
  have : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A L
  have : Module.Flat A B := inferInstance
  set P := closureIdeal hw
  have : P.IsMaximal := isMaximal_closureIdeal hw
  have : P.LiesOver (maximalIdeal A) := ⟨by
    ext a
    rw [Ideal.under, Ideal.mem_comap, mem_closureIdeal, ← ValuationSubring.coe_mem_nonunits_iff]
    change _ ↔ algebraMap k L a ∈ w.nonunits
    rw [← mem_nonunits_comap, hw]⟩
  set I := P.inertia Gal(L/k)
  set C := letI : CommSemiring A := CommRing.toCommSemiring
    letI : Semiring B := CommSemiring.toSemiring (self := CommRing.toCommSemiring)
    FixedPoints.subalgebra A B I
  have : IsGaloisGroup I C B := inferInstance
  -- `C` is the integral closure of `A` in the fixed field `E` of `I`, so it is a Dedekind domain
  set E := IntermediateField.fixedField I
  have hmemC (b : B) : b ∈ C ↔ ∀ σ ∈ I, σ (b : L) = b :=
    ⟨fun hb σ hσ ↦ congrArg Subtype.val (hb ⟨σ, hσ⟩), fun hb σ ↦ Subtype.ext (hb σ σ.2)⟩
  let ιCE : C →+* E :=
    { toFun := fun c ↦ ⟨((c : B) : L), (IntermediateField.mem_fixedField_iff _ _).mpr
        fun σ hσ ↦ (hmemC c).mp c.2 σ hσ⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let _ : Algebra C E := ιCE.toAlgebra
  let _ : Algebra A E := ((algebraMap k E).comp A.subtype).toAlgebra
  have : IsScalarTower A k E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsIntegralClosure C A E := by
    refine ⟨fun c d h ↦
      Subtype.ext (Subtype.ext (congrArg (fun e : E ↦ (e : L)) h)), fun {x} ↦ ⟨fun hx ↦ ?_,
      ?_⟩⟩
    · have hxL : IsIntegral A (x : L) := hx.algebraMap (B := L)
      refine ⟨⟨⟨x, hxL⟩, (hmemC _).mpr fun σ hσ ↦ ?_⟩, rfl⟩
      exact (IntermediateField.mem_fixedField_iff _ _).mp x.2 σ hσ
    · rintro ⟨c, rfl⟩
      have hc : IsIntegral A (algebraMap E L (algebraMap C E c)) := (c : B).2
      exact isIntegral_algebraMap_iff.mp hc
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A k E C
  have : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective C B).mpr Subtype.val_injective
  have : Module.IsTorsionFree C B := FaithfulSMul.to_isTorsionFree C B
  have : Module.Flat C B := @Module.Flat.instOfIsDedekindDomainOfIsTorsionFree C B _ _ _ _ _
  -- the inertia field is unramified
  set PE := P.under C
  have hPE := ramificationIdx_under_eq_one (C := C) Gal(L/k) (maximalIdeal A) P
  have hunder : PE.under A = maximalIdeal A := by
    rw [Ideal.under_under, ← P.over_def (maximalIdeal A)]
  have hπ0 : algebraMap A C π ≠ 0 := by
    intro h
    have h' : ((algebraMap A C π : B) : L) = 0 := by rw [h]; rfl
    exact hπ.ne_zero (Subtype.ext ((algebraMap k L).injective (h'.trans (map_zero _).symm)))
  have hπPE : algebraMap A C π ∈ PE := by
    rw [← Ideal.mem_comap, ← Ideal.under, hunder]
    exact hπ.not_isUnit
  have hPE0 : PE ≠ ⊥ := fun h ↦ hπ0 (by rwa [h, Ideal.mem_bot] at hπPE)
  have key := fun c hc ↦ exists_mul_eq_mul_pow PE hunder hPE0 hPE hπ (c := c) hc
  -- the elements of `C` outside `PE` are units of `w`
  have hBw (b : B) : (b : L) ∈ w := mem_of_isIntegral hw b.2
  have hP (b : B) : b ∈ P ↔ w.valuation (b : L) < 1 := by
    rw [mem_closureIdeal, ValuationSubring.mem_nonunits_iff]
  have hv1 (d : C) (hd : d ∉ PE) : w.valuation ((d : B) : L) = 1 :=
    le_antisymm ((w.valuation_le_one_iff _).mpr (hBw d))
      (not_lt.mp fun h ↦ hd (Ideal.mem_comap.mpr ((hP _).mpr h)))
  -- the inertia group of `P` acts trivially on the residue field of `w`
  have hsub : ∀ σ ∈ I, ∀ y ∈ w, w.valuation (σ y - y) < 1 := by
    intro σ hσ y hy
    obtain ⟨s, b, hs, hb, hvs, hys⟩ := exists_mul_eq hw hy
    have hσb : w.valuation (σ b - b) < 1 := (hP _).mp (hσ ⟨b, hb⟩)
    have hσs : w.valuation (σ s - s) < 1 := (hP _).mp (hσ ⟨s, hs⟩)
    have hvσs : w.valuation (σ s) = 1 := by
      refine le_antisymm ((w.valuation_le_one_iff _).mpr (hBw (σ • ⟨s, hs⟩)))
        (not_lt.mp fun hlt ↦ ?_)
      have h2 : w.valuation s < 1 := by
        rw [show s = σ s - (σ s - s) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt hσs)
      rw [hvs] at h2
      exact lt_irrefl _ h2
    have key2 : (σ y - y) * σ s = (σ b - b) - y * (σ s - s) := by
      rw [← hys, map_mul]
      ring
    have h3 : w.valuation ((σ y - y) * σ s) < 1 := by
      rw [key2]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hσb ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).mpr hy)) hσs
    rwa [map_mul, hvσs, mul_one] at h3
  have hmemI : ∀ σ ∈ I, ∀ z ∈ w, σ z ∈ w := fun σ hσ z hz ↦ by
    have h := (w.valuation_le_one_iff _).mp (le_of_lt (hsub σ hσ z hz))
    simpa using w.add_mem _ _ h hz
  have hfix : ∀ σ ∈ I, σ x = x := fun σ hσ ↦ hx σ (fun y ↦ ⟨fun h ↦ by
    have h' := hmemI σ⁻¹ (inv_mem hσ) (σ y) h
    rwa [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] at h', hmemI σ hσ y⟩) (hsub σ hσ)
  -- clear the denominator of `x`
  obtain ⟨a, ha0, hax⟩ := ((IsFractionRing.isAlgebraic_iff A k L).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have hcC : (⟨a • x, hax⟩ : B) ∈ C := (hmemC _).mpr fun σ hσ ↦ by
    change σ (a • x) = a • x
    rw [Algebra.smul_def, map_mul, hfix σ hσ, IsScalarTower.algebraMap_apply A k L,
      AlgEquiv.commutes]
  have haL : algebraMap A L a ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A L)).mpr ha0
  have hc0 : (⟨⟨a • x, hax⟩, hcC⟩ : C) ≠ 0 := fun h ↦ by
    have h' : a • x = 0 := congrArg (fun d : C ↦ ((d : B) : L)) h
    rw [Algebra.smul_def] at h'
    exact mul_ne_zero haL hx0 h'
  obtain ⟨n, s, t, hs, ht, hcst⟩ := key _ hc0
  have hval := congrArg (fun d : C ↦ w.valuation ((d : B) : L)) hcst
  change w.valuation (a • x * ((s : B) : L)) =
    w.valuation (((t : B) : L) * algebraMap k L π ^ n) at hval
  rw [map_mul, map_mul, hv1 s hs, hv1 t ht, mul_one, one_mul, map_pow, Algebra.smul_def,
    map_mul] at hval
  -- the valuation of `a`
  have hAw (z : A) : algebraMap k L z ∈ w := by
    subst hw
    exact z.2
  obtain ⟨m, u0, hu0⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
  have hvu : w.valuation (algebraMap k L ((u0 : A) : k)) = 1 := by
    have h1 := (w.valuation_le_one_iff _).mpr (hAw (u0 : A))
    have h2 := (w.valuation_le_one_iff _).mpr (hAw ((u0⁻¹ : Aˣ) : A))
    have h3 : w.valuation (algebraMap k L ((u0 : A) : k)) *
        w.valuation (algebraMap k L (((u0⁻¹ : Aˣ) : A) : k)) = 1 := by
      rw [← map_mul, ← map_mul, ← Subring.coe_mul, Units.mul_inv]
      simp
    exact le_antisymm h1 (h3.symm.le.trans (mul_le_of_le_one_right' h2))
  have hva : w.valuation (algebraMap A L a) = w.valuation (algebraMap k L π) ^ m := by
    have : algebraMap A L a = algebraMap k L ((u0 : A) : k) * algebraMap k L π ^ m := by
      rw [hu0, map_mul, map_pow]
      rfl
    rw [this, map_mul, hvu, one_mul, map_pow]
  have hvπ : w.valuation (algebraMap k L π) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact fun h ↦ hπ.ne_zero (Subtype.ext h)
  refine ⟨n - m, ?_⟩
  rw [zpow_sub₀ hvπ, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ hvπ), ← hval, hva,
    mul_comm]

include hw in
/-- `exists_valuation_eq_zpow` in the form `x = u π^n` with `u` a unit of `w`. -/
theorem exists_mem_mul_zpow {x : L} (hx0 : x ≠ 0)
    (hx : ∀ σ : Gal(L/k), (∀ y, σ y ∈ w ↔ y ∈ w) → (∀ y ∈ w, w.valuation (σ y - y) < 1) →
      σ x = x)
    {π : A} (hπ : Irreducible π) :
    ∃ (n : ℤ) (u : L), u ∈ w ∧ u⁻¹ ∈ w ∧ x = u * algebraMap k L π ^ n := by
  obtain ⟨n, hn⟩ := exists_valuation_eq_zpow hw hx0 hx hπ
  have hπ0 : algebraMap k L π ^ n ≠ 0 :=
    zpow_ne_zero _ ((map_ne_zero _).mpr fun h ↦ hπ.ne_zero (Subtype.ext h))
  have hv : w.valuation (x * (algebraMap k L π ^ n)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, ← hn, mul_inv_cancel₀]
    exact (Valuation.ne_zero_iff _).mpr hx0
  refine ⟨n, x * (algebraMap k L π ^ n)⁻¹, (w.valuation_le_one_iff _).mp hv.le,
    (w.valuation_le_one_iff _).mp (by rw [map_inv₀, hv, inv_one]), ?_⟩
  rw [inv_mul_cancel_right₀ hπ0]

end FiniteLevel

section Infinite

open ValuationSubring IsLocalRing
open scoped Pointwise

/-- An automorphism `τ` with `τ y ∈ W ↔ y ∈ W` for all `y` lies in the decomposition group. -/
theorem mem_decompositionSubgroup_of_forall_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {W : ValuationSubring L} {τ : L ≃ₐ[K] L} (h : ∀ x, τ x ∈ W ↔ x ∈ W) :
    τ ∈ W.decompositionSubgroup K := by
  refine MulAction.mem_stabilizer_iff.mpr ?_
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h]
  change τ (τ.symm x) ∈ W ↔ _
  rw [AlgEquiv.apply_symm_apply]

/-- `Standard.exists_mem_inertiaSubgroup_inv_mul_mem_fixingSubgroup` for a Galois extension
`L / K`: an element `τ` of the decomposition group of `W` that acts trivially on the residue field
of `W ∩ E` agrees on `E` with an element of the inertia group of `W`. -/
theorem exists_mem_inertiaSubgroup_inv_mul_mem_fixingSubgroup_of_isGalois {K L : Type*}
    [Field K] [Field L] [Algebra K L] [IsGalois K L] (E : IntermediateField K L)
    (W : ValuationSubring L) (τ : L ≃ₐ[K] L) (hτ : τ ∈ decompositionSubgroup K W)
    (h : ∀ x ∈ E, x ∈ W → τ x - x ∈ W.nonunits) :
    ∃ τ' ∈ inertiaSubgroup K W, τ⁻¹ * (τ' : L ≃ₐ[K] L) ∈ E.fixingSubgroup := by
  set τD : decompositionSubgroup K W := ⟨τ, hτ⟩
  set φ := MulSemiringAction.toRingAut (decompositionSubgroup K W)
    (IsLocalRing.ResidueField W) τD⁻¹
  have hφ (a : E) (ha : algebraMap E L a ∈ W) :
      φ (IsLocalRing.residue W ⟨_, ha⟩) = IsLocalRing.residue W ⟨_, ha⟩ := by
    change τD⁻¹ • IsLocalRing.residue W ⟨_, ha⟩ = _
    rw [inv_smul_eq_iff, ← IsLocalRing.ResidueField.residue_smul]
    refine (Ideal.Quotient.eq.mpr ?_).symm
    rw [← ValuationSubring.coe_mem_nonunits_iff]
    exact h a a.2 ha
  obtain ⟨ρ, hρW, hρres⟩ := exists_galois_residue_eq W φ hφ
  set ρK : L ≃ₐ[K] L := ρ.restrictScalars K
  have hρK : ρK ∈ decompositionSubgroup K W := restrictScalars_mem_decompositionSubgroup K hρW
  refine ⟨τD * ⟨ρK, hρK⟩, ?_, ?_⟩
  · refine MonoidHom.mem_ker.mpr (RingEquiv.ext fun r ↦ ?_)
    obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective r
    change (τD * ⟨ρK, hρK⟩) • IsLocalRing.residue W ⟨x, hx⟩ = IsLocalRing.residue W ⟨x, hx⟩
    rw [mul_smul, ← IsLocalRing.ResidueField.residue_smul]
    have hρx : ρ x ∈ W := (hρW x).mpr hx
    have hsmul : (⟨ρK, hρK⟩ : decompositionSubgroup K W) • (⟨x, hx⟩ : W) = ⟨ρ x, hρx⟩ := rfl
    rw [hsmul, hρres x hx hρx]
    exact smul_inv_smul τD (IsLocalRing.residue W ⟨x, hx⟩)
  · rw [Subgroup.coe_mul, inv_mul_cancel_left, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx ↦ ρ.commutes ⟨x, hx⟩

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]

/-- An automorphism of `Ω / k` that acts on the separable closure `K^s` of `k` in `Ω` as an
element of the inertia group of `W ∩ K^s` lies in the inertia group of `W`: `Ω / K^s` is purely
inseparable. -/
theorem mem_inertiaSubgroup_map_of_separableClosure {W : ValuationSubring Ω} (τ : Ω ≃ₐ[k] Ω)
    (h1 : ∀ y : separableClosure k Ω, τ y ∈ W ↔ (y : Ω) ∈ W)
    (h2 : ∀ y : separableClosure k Ω, (y : Ω) ∈ W → W.valuation (τ y - y) < 1) :
    τ ∈ (W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype := by
  set S := separableClosure k Ω
  set q := ringExpChar S
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap S Ω).injective q
  have hq : ∀ n, q ^ n ≠ 0 := fun n ↦ pow_ne_zero n (expChar_pos Ω q).ne'
  have hpow (y : Ω) : ∃ n, ∃ s : S, (s : Ω) = y ^ q ^ n := by
    obtain ⟨n, s, hs⟩ := IsPurelyInseparable.pow_mem S q y
    exact ⟨n, s, hs⟩
  have hmem (z : Ω) (n : ℕ) : z ^ q ^ n ∈ W ↔ z ∈ W := by
    rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow]
    refine ⟨fun h ↦ not_lt.mp fun hlt ↦ ?_, fun h ↦ pow_le_one₀ zero_le h⟩
    exact (not_lt.mpr h) (one_lt_pow₀ hlt (hq n))
  rw [mem_inertiaSubgroup_map_iff]
  refine ⟨fun y ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨n, s, hs⟩ := hpow y
    rw [← hmem (τ y) n, ← map_pow, ← hs, h1, hs, hmem]
  · obtain ⟨n, s, hs⟩ := hpow y
    have hsW : (s : Ω) ∈ W := by rw [hs, hmem]; exact hy
    have h := h2 s hsW
    rw [hs, map_pow, ← sub_pow_expChar_pow, map_pow] at h
    exact not_le.mp fun hle ↦ (not_lt.mpr (one_le_pow₀ hle)) h

local notation "𝒮" => separableClosure k Ω

omit [Algebra.IsAlgebraic k Ω] in
/-- **Lifting inertia.** Let `M ⊆ K^s` be normal over `k`, where `K^s` is the separable closure of
`k` in a normal extension `Ω`. An automorphism `σ` of `M / k` in the inertia group of `W ∩ M` is
the restriction of an element of the inertia group of `W` in `Aut(Ω / k)`. -/
theorem exists_mem_inertiaSubgroup_restrict_eq [Normal k Ω] (W : ValuationSubring Ω)
    (M : IntermediateField k (𝒮)) [Normal k M] (σ : Gal(M/k))
    (h1 : ∀ y : M, ((σ y : 𝒮) : Ω) ∈ W ↔
      ((y : 𝒮) : Ω) ∈ W)
    (h2 : ∀ y : M, ((y : 𝒮) : Ω) ∈ W →
      W.valuation (((σ y : 𝒮) : Ω) - ((y : 𝒮) : Ω)) < 1) :
    ∃ τ ∈ (W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype,
      ∀ y : M, τ ((y : 𝒮) : Ω) = ((σ y : 𝒮) : Ω) := by
  classical
  set WS := W.comap (algebraMap 𝒮 Ω)
  have hnu (z : 𝒮) : WS.valuation z < 1 ↔ W.valuation (z : Ω) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, FundamentalInequality.mem_nonunits_comap,
      ValuationSubring.mem_nonunits_iff]
    rfl
  -- lift `σ` to `K^s`
  obtain ⟨τ₀, hτ₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := M) 𝒮 σ
  have hτ₀m (y : M) : τ₀ (y : 𝒮) = (σ y : 𝒮) := by
    rw [← hτ₀]
    exact (AlgEquiv.restrictNormalHom_apply M τ₀ y).symm
  have hτ₀W (z : 𝒮) : τ₀ z ∈ WS ↔ z ∈ τ₀⁻¹ • WS := by
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def]
  -- correct it into the decomposition group of `W ∩ K^s`
  have hcomap : WS.comap (algebraMap M 𝒮) = (τ₀⁻¹ • WS).comap (algebraMap M 𝒮) := by
    ext y
    change ((y : 𝒮) : Ω) ∈ W ↔ (y : 𝒮) ∈ τ₀⁻¹ • WS
    rw [← hτ₀W, hτ₀m]
    exact (h1 y).symm
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_comap_eq hcomap
  set τ₁ : Gal(𝒮/k) := τ₀ * ρ.restrictScalars k
  have hτ₁ (z : 𝒮) : τ₁ z ∈ WS ↔ z ∈ WS := by
    change τ₀ (ρ z) ∈ WS ↔ _
    rw [hτ₀W, ← hρ, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
      AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have hτ₁m (y : M) : τ₁ (y : 𝒮) = (σ y : 𝒮) := by
    change τ₀ (ρ (algebraMap M 𝒮 y)) = _
    rw [ρ.commutes]
    exact hτ₀m y
  -- correct its action on the residue field
  obtain ⟨τ', hτ'I, hτ'M⟩ := exists_mem_inertiaSubgroup_inv_mul_mem_fixingSubgroup_of_isGalois M WS
    τ₁ (mem_decompositionSubgroup_of_forall_iff hτ₁) fun z hz hzW ↦ by
      rw [ValuationSubring.mem_nonunits_iff, hnu]
      have h := h2 ⟨z, hz⟩ hzW
      rw [← hτ₁m ⟨z, hz⟩] at h
      exact h
  have hτ'm (y : M) : (τ' : Gal(𝒮/k)) (y : 𝒮) = (σ y : 𝒮) := by
    have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ'M (y : 𝒮) y.2
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at h
    rw [h, hτ₁m]
  -- extend it to `Ω`
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := 𝒮) Ω
    (τ' : Gal(𝒮/k))
  have hτs (z : 𝒮) : τ (z : Ω) = ((τ' : Gal(𝒮/k)) z : Ω) := by
    rw [← hτ]
    exact (AlgEquiv.restrictNormalHom_apply 𝒮 τ z).symm
  have hτ'' := (mem_inertiaSubgroup_map_iff (V := WS)).mp ⟨τ', hτ'I, rfl⟩
  refine ⟨τ, mem_inertiaSubgroup_map_of_separableClosure τ (fun z ↦ ?_) (fun z hz ↦ ?_),
    fun y ↦ ?_⟩
  · rw [hτs]
    exact hτ''.1 z
  · rw [hτs]
    exact (hnu _).mp (hτ''.2 z hz)
  · rw [hτs, hτ'm]

end Infinite

section Final

open ValuationSubring

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

local notation "𝒮" => separableClosure k Ω

/-- Every nonzero element `x` of the inertia field `T` of `W` is `u π^n` with `u` a unit of `W`,
for a uniformizer `π` of the discrete valuation ring `W ∩ k`. -/
theorem exists_mem_mul_zpow_of_mem_inertiaField [IsAlgClosure k Ω] (W : ValuationSubring Ω)
    [IsDiscreteValuationRing (W.comap (algebraMap k Ω))] {π : W.comap (algebraMap k Ω)}
    (hπ : Irreducible π) {x : Ω}
    (hx : x ∈ IntermediateField.fixedField
      ((W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype) ⊓ separableClosure k Ω)
    (hx0 : x ≠ 0) :
    ∃ (n : ℤ) (u : Ω), u ∈ W ∧ u⁻¹ ∈ W ∧ x = u * algebraMap k Ω π ^ n := by
  classical
  have hxS : x ∈ 𝒮 := hx.2
  let M := FiniteGaloisIntermediateField.adjoin k {(⟨x, hxS⟩ : 𝒮)}
  have hxM : (⟨x, hxS⟩ : 𝒮) ∈ M.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin k _ rfl
  set w := (W.comap (algebraMap 𝒮 Ω)).comap (algebraMap M 𝒮)
  have hw : w.comap (algebraMap k M) = W.comap (algebraMap k Ω) := by
    ext a
    simp only [w, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  have hnu (z : M) : w.valuation z < 1 ↔ W.valuation ((z : 𝒮) : Ω) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, FundamentalInequality.mem_nonunits_comap,
      FundamentalInequality.mem_nonunits_comap, ValuationSubring.mem_nonunits_iff]
    rfl
  have hx0' : (⟨⟨x, hxS⟩, hxM⟩ : M) ≠ 0 := fun h ↦ hx0 (congrArg (fun y : M ↦ ((y : 𝒮) : Ω)) h)
  have hfix : ∀ σ : Gal(M/k), (∀ y, σ y ∈ w ↔ y ∈ w) →
      (∀ y ∈ w, w.valuation (σ y - y) < 1) → σ ⟨⟨x, hxS⟩, hxM⟩ = ⟨⟨x, hxS⟩, hxM⟩ := by
    intro σ h1 h2
    obtain ⟨τ, hτ, hτσ⟩ := exists_mem_inertiaSubgroup_restrict_eq W M.toIntermediateField σ
      (fun y ↦ h1 y) fun y hy ↦ by
        have h := (hnu _).mp (h2 y hy)
        push_cast at h
        exact h
    have hτx : τ x = x := (IntermediateField.mem_fixedField_iff _ _).mp hx.1 τ hτ
    apply Subtype.ext
    apply Subtype.ext
    rw [← hτσ]
    exact hτx
  obtain ⟨n, u, hu, hu', hxu⟩ := exists_mem_mul_zpow hw hx0' hfix hπ
  refine ⟨n, ((u : 𝒮) : Ω), hu, ?_, ?_⟩
  · have h : (((u⁻¹ : M) : 𝒮) : Ω) = ((u : 𝒮) : Ω)⁻¹ := by simp
    rw [← h]
    exact hu'
  · have h := congrArg ((algebraMap 𝒮 Ω).comp (algebraMap M 𝒮)) hxu
    rw [map_mul, map_zpow₀] at h
    exact h

/-- **The inertia field is unramified.** If `W ∩ k` is a discrete valuation ring, so is the
valuation ring `W ∩ T` of the inertia field `T` of `W`, for a valuation subring `W` of an algebraic
closure `Ω` of `k`; a uniformizer of `W ∩ k` is one of `W ∩ T`. -/
theorem isDiscreteValuationRing_comap [IsAlgClosure k Ω] (W : ValuationSubring Ω)
    [IsDiscreteValuationRing (W.comap (algebraMap k Ω))] :
    IsDiscreteValuationRing (W.comap (algebraMap (IntermediateField.fixedField
      ((W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype) ⊓ separableClosure k Ω :
        IntermediateField k Ω) Ω)) := by
  classical
  set T : IntermediateField k Ω := IntermediateField.fixedField
    ((W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype) ⊓ separableClosure k Ω
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (W.comap (algebraMap k Ω))
  set v := W.valuation (algebraMap k Ω π)
  have hv1 : v < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ← FundamentalInequality.mem_nonunits_comap,
      ValuationSubring.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff]
    exact hπ.not_isUnit
  have hv0 : 0 < v := by
    refine zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr ?_))
    exact fun h ↦ hπ.ne_zero (Subtype.ext h)
  set R := W.comap (algebraMap T Ω)
  -- the valuation of a nonzero element of `W ∩ T` is a power of that of `π`
  have hval (r : R) (hr : r ≠ 0) : ∃ n : ℕ, W.valuation ((r : T) : Ω) = v ^ n := by
    have hr0 : ((r : T) : Ω) ≠ 0 := fun h ↦ hr (Subtype.ext (Subtype.ext h))
    obtain ⟨n, u, hu, hu', hru⟩ := exists_mem_mul_zpow_of_mem_inertiaField W hπ (r : T).2 hr0
    have hu0 : u ≠ 0 := fun h ↦ hr0 (by rw [hru, h, zero_mul])
    have hvu : W.valuation u = 1 := by
      have h1 := (W.valuation_le_one_iff _).mpr hu
      have h2 := (W.valuation_le_one_iff _).mpr hu'
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu0))] at h2
      exact le_antisymm h1 h2
    have hrv : W.valuation ((r : T) : Ω) = v ^ n := by
      rw [hru, map_mul, hvu, one_mul, map_zpow₀]
    have hle : W.valuation ((r : T) : Ω) ≤ 1 := (W.valuation_le_one_iff _).mpr r.2
    rcases n with m | m
    · exact ⟨m, by rw [hrv, Int.ofNat_eq_natCast, zpow_natCast]⟩
    · rw [hrv, zpow_negSucc] at hle
      exact absurd hle (not_le.mpr ((one_lt_inv₀ (pow_pos hv0 _)).mpr
        (pow_lt_one₀ zero_le hv1 (Nat.succ_ne_zero m))))
  -- an element of `W ∩ T` of valuation one is a unit
  have hunit (r : R) (hr : W.valuation ((r : T) : Ω) = 1) : IsUnit r := by
    have hr0 : (r : T) ≠ 0 := fun h ↦ by
      rw [h, ZeroMemClass.coe_zero, map_zero] at hr
      exact zero_ne_one hr
    have hr' : W.valuation (algebraMap T Ω (r : T)) = 1 := hr
    have hmem : (r : T)⁻¹ ∈ R := by
      change algebraMap T Ω (r : T)⁻¹ ∈ W
      rw [← W.valuation_le_one_iff, map_inv₀, map_inv₀, hr', inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ hr0)⟩
  -- `π` is irreducible in `W ∩ T`
  have hπR : algebraMap T Ω (algebraMap k T π) ∈ W := by
    rw [← IsScalarTower.algebraMap_apply, ← W.valuation_le_one_iff]
    exact hv1.le
  set πT : R := ⟨algebraMap k T π, hπR⟩
  have hvπT : W.valuation ((πT : T) : Ω) = v := by
    change W.valuation (algebraMap T Ω (algebraMap k T π)) = _
    rw [← IsScalarTower.algebraMap_apply]
  have hcoe (a b : R) : W.valuation (((a * b : R) : T) : Ω) =
      W.valuation ((a : T) : Ω) * W.valuation ((b : T) : Ω) := by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, map_mul]
  have hπT0 : πT ≠ 0 := fun h ↦ by
    have h' := hvπT
    rw [h, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, map_zero] at h'
    exact hv0.ne h'
  have hirr : Irreducible πT := by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
      have h := congrArg (fun z : R ↦ W.valuation ((z : T) : Ω)) hb
      simp only [hcoe, hvπT, OneMemClass.coe_one, map_one] at h
      have hb1 : W.valuation ((b : T) : Ω) ≤ 1 := (W.valuation_le_one_iff _).mpr b.2
      exact ne_of_lt ((mul_le_of_le_one_right' hb1).trans_lt hv1) h
    · have ha0 : a ≠ 0 := fun h ↦ hπT0 (by rw [hab, h, zero_mul])
      have hb0 : b ≠ 0 := fun h ↦ hπT0 (by rw [hab, h, mul_zero])
      obtain ⟨i, hi⟩ := hval a ha0
      obtain ⟨j, hj⟩ := hval b hb0
      have h := congrArg (fun z : R ↦ W.valuation ((z : T) : Ω)) hab
      simp only [hcoe, hvπT, hi, hj, ← pow_add] at h
      have hij : 1 = i + j := pow_right_injective₀ hv0 hv1.ne (by simpa using h)
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · exact Or.inl (hunit a (by rw [hi, hi0, pow_zero]))
      · exact Or.inr (hunit b (by rw [hj, show j = 0 by omega, pow_zero]))
  -- every nonzero element of `W ∩ T` is a unit times a power of `π`
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨πT, hirr, fun {r} hr ↦ ?_⟩
  obtain ⟨n, hn⟩ := hval r hr
  have hπn0 : (πT : T) ^ n ≠ 0 := pow_ne_zero _ fun h ↦ hπT0 (Subtype.ext h)
  have hvq : W.valuation (((r : T) * ((πT : T) ^ n)⁻¹ : T) : Ω) = 1 := by
    change W.valuation (algebraMap T Ω ((r : T) * ((πT : T) ^ n)⁻¹)) = 1
    rw [map_mul, map_inv₀, map_pow, map_mul, map_inv₀, map_pow]
    change W.valuation ((r : T) : Ω) * (W.valuation ((πT : T) : Ω) ^ n)⁻¹ = 1
    rw [hn, hvπT, mul_inv_cancel₀ (pow_ne_zero _ hv0.ne')]
  obtain ⟨u, hu⟩ := hunit ⟨_, (W.valuation_le_one_iff _).mp hvq.le⟩ hvq
  refine ⟨n, u, Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, hu, SubmonoidClass.coe_pow]
  change (πT : T) ^ n * ((r : T) * ((πT : T) ^ n)⁻¹) = r
  rw [mul_comm (r : T), mul_inv_cancel_left₀ hπn0]

end Final

end SectionConjecture.Standard.InertiaFieldUnramified
