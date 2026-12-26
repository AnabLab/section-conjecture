import Mathlib.FieldTheory.Finite.Extension
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois

/-!
# Residue degrees in a constant extension

Let `F = K k'` be a constant extension of a function field `K` over a finite field `k`. It is
unramified, so the decomposition group of a place `P` of `F` has order `f(P)`. It acts faithfully
on the constants `k'`, and an element that induces the Frobenius of the residue extension acts on
`k'` as `c ↦ c ^ (q ^ deg (P ∩ K))` (H. Stichtenoth, *Algebraic Function Fields and Codes*,
2nd ed., Section 3.6). Hence `f(P)` divides `t` whenever `[k' : k]` divides `t deg (P ∩ K)`.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open TauCeti

variable {k K F k' : Type} [Field k] [Field K] [Field F] [Field k'] [Algebra k K] [Algebra k F]
  [Algebra K F] [IsScalarTower k K F] [Algebra k k'] [Algebra k' F] [IsScalarTower k k' F]
  [FiniteDimensional k k']

section

variable [Algebra.IsSeparable k k']

/-- A constant extension is unramified at the places over the smaller constants. -/
theorem ramificationIdx_eq_one (hcomp : constantCompositum K k' F = ⊤) (P : Place k F) :
    Place.ramificationIdx K P = 1 := by
  have := Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) hcomp
    (Place.constantsEquiv k k' F P)
  rwa [Place.ramificationIdx_def, Place.valuation_constantsEquiv,
    ← Place.ramificationIdx_def] at this

/-- In a constant extension the decomposition group has the order of the residue degree. -/
theorem card_stabilizer_eq_relativeDegree [FiniteDimensional K F] [IsGalois K F]
    (hcomp : constantCompositum K k' F = ⊤) (P : Place k F) :
    Nat.card (MulAction.stabilizer Gal(F/K) P) = Place.relativeDegree k K P := by
  have h1 := Place.ncard_mul_card_stabilizer_eq_finrank (k := k) (F := K) P
  have h2 := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k) (F := K) P
  have h3 : 0 < Module.finrank K F := Module.finrank_pos
  rw [ramificationIdx_eq_one hcomp, one_mul] at h2
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1; omega)
    (h1.trans h2.symm)

end

omit [IsScalarTower k k' F] [FiniteDimensional k k'] in
/-- An automorphism of a constant extension is determined by its action on the constants. -/
theorem eq_one_of_constants (hcomp : constantCompositum K k' F = ⊤) (σ : Gal(F/K))
    (h : ∀ c : k', σ (algebraMap k' F c) = algebraMap k' F c) : σ = 1 := by
  have hle : constantCompositum K k' F ≤
      IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [constantCompositum_le_iff]
    rintro c ⟨τ, hτ⟩
    have : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(F/K) (algebraMap k' F c) := by
      rw [Subgroup.zpowers_le]
      exact h c
    exact this hτ
  rw [hcomp] at hle
  ext x
  exact hle (IntermediateField.mem_top (x := x)) ⟨σ, Subgroup.mem_zpowers σ⟩

/-- Constants with the same residue at a place are equal. -/
theorem eq_of_isAlgebraic_of_valuation_lt_one (P : Place k F) {x y : F} (hx : IsAlgebraic k x)
    (hy : IsAlgebraic k y) (h : P.valuation (x - y) < 1) : x = y := by
  by_contra hne
  exact h.ne (P.valuation_eq_one_of_isAlgebraic (hx.sub hy) (sub_ne_zero.mpr hne))

section Action

variable [FiniteDimensional K F] (P : Place k F)

omit [IsScalarTower k k' F] [FiniteDimensional k k'] in
/-- The decomposition group acts on the residue field over the residue field below. -/
theorem residueField_smul_algebraMap (σ : P.integers.decompositionSubgroup K)
    (a : (P.restrict k K).ResidueField) :
    σ • algebraMap (P.restrict k K).ResidueField P.ResidueField a =
      algebraMap (P.restrict k K).ResidueField P.ResidueField a := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  rw [IsLocalRing.ResidueField.algebraMap_residue, ← IsLocalRing.ResidueField.residue_smul]
  congr 1
  apply Subtype.ext
  change (σ : Gal(F/K)) (algebraMap (P.restrict k K).integers P.integers a : F) = _
  rw [Place.coe_algebraMap_integers, AlgEquiv.commutes]

/-- The two actions on the residue field commute. -/
instance : SMulCommClass (P.integers.decompositionSubgroup K) (P.restrict k K).ResidueField
    P.ResidueField where
  smul_comm σ a b := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', residueField_smul_algebraMap]

variable [Finite k] [IsGalois K F]

/-- In a constant extension some element of the decomposition group induces the Frobenius of the
residue field extension. -/
theorem exists_frobenius (hK : IsFunctionField k K) (hcomp : constantCompositum K k' F = ⊤) :
    ∃ σ : P.integers.decompositionSubgroup K, ∀ x : P.ResidueField,
      σ • x = x ^ Nat.card (P.restrict k K).ResidueField := by
  have : FiniteDimensional k (P.restrict k K).ResidueField :=
    (P.restrict k K).finiteDimensional_residueField hK
  have : Finite (P.restrict k K).ResidueField := Module.finite_of_finite k
  have : Finite P.ResidueField := Module.finite_of_finite (P.restrict k K).ResidueField
  have := Fintype.ofFinite (P.restrict k K).ResidueField
  let ρ := MulSemiringAction.toAlgAut (P.integers.decompositionSubgroup K)
    (P.restrict k K).ResidueField P.ResidueField
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    refine Subtype.ext (eq_one_of_constants hcomp _ fun c => ?_)
    have hc : IsAlgebraic k (algebraMap k' F c) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap
    have hcP : algebraMap k' F c ∈ P.integers :=
      P.mem_integers_iff_ord_nonneg.mpr (P.ord_eq_zero_of_isAlgebraic hc).ge
    refine eq_of_isAlgebraic_of_valuation_lt_one P
      (hc.algHom ((σ : Gal(F/K)).restrictScalars k : F →ₐ[k] F)) hc ?_
    have h : σ • IsLocalRing.residue P.integers ⟨_, hcP⟩ =
      IsLocalRing.residue P.integers ⟨_, hcP⟩ := DFunLike.congr_fun hσ _
    rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
      Place.residue_eq_zero_iff_valuation_lt_one] at h
    exact h
  have hcard : Nat.card (P.integers.decompositionSubgroup K) =
      Nat.card (P.ResidueField ≃ₐ[(P.restrict k K).ResidueField] P.ResidueField) := by
    rw [← Place.stabilizer_eq_decompositionSubgroup, card_stabilizer_eq_relativeDegree hcomp,
      IsGalois.card_aut_eq_finrank]
    rfl
  obtain ⟨σ, hσ⟩ := ((Nat.bijective_iff_injective_and_card ρ).mpr ⟨hρ, hcard⟩).surjective
    (FiniteField.frobeniusAlgEquivOfAlgebraic (P.restrict k K).ResidueField P.ResidueField)
  refine ⟨σ, fun x => (DFunLike.congr_fun hσ x).trans ?_⟩
  rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, Nat.card_eq_fintype_card]

/-- In a constant extension by `k'` the residue degree of a place `P` divides every `t` such that
`[k' : k]` divides `t deg (P ∩ K)`. -/
theorem relativeDegree_dvd (hK : IsFunctionField k K) (hcomp : constantCompositum K k' F = ⊤)
    {t : ℕ} (ht : Module.finrank k k' ∣ t * (P.restrict k K).degree) :
    Place.relativeDegree k K P ∣ t := by
  have : FiniteDimensional k (P.restrict k K).ResidueField :=
    (P.restrict k K).finiteDimensional_residueField hK
  have : Finite (P.restrict k K).ResidueField := Module.finite_of_finite k
  have : Finite P.ResidueField := Module.finite_of_finite (P.restrict k K).ResidueField
  have := Fintype.ofFinite (P.restrict k K).ResidueField
  have : Finite k' := Module.finite_of_finite k
  have := Fintype.ofFinite k'
  obtain ⟨σ, hσ⟩ := exists_frobenius P hK hcomp
  -- `σ` raises constants to the power `q ^ deg`
  have hc : ∀ c : k', (σ : Gal(F/K)) (algebraMap k' F c) =
      algebraMap k' F (c ^ Nat.card (P.restrict k K).ResidueField) := fun c => by
    have hc : ∀ c : k', IsAlgebraic k (algebraMap k' F c) := fun c =>
      (Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap
    have hcP : algebraMap k' F c ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr
      (P.ord_eq_zero_of_isAlgebraic (hc c)).ge
    refine eq_of_isAlgebraic_of_valuation_lt_one P
      ((hc c).algHom ((σ : Gal(F/K)).restrictScalars k : F →ₐ[k] F)) (hc _) ?_
    have h := hσ (IsLocalRing.residue P.integers ⟨_, hcP⟩)
    rw [← IsLocalRing.ResidueField.residue_smul, ← map_pow, ← sub_eq_zero, ← map_sub,
      Place.residue_eq_zero_iff_valuation_lt_one] at h
    rw [map_pow]
    exact h
  have hpow : ∀ (i : ℕ) (c : k'), ((σ : Gal(F/K)) ^ i) (algebraMap k' F c) =
      algebraMap k' F (c ^ Nat.card (P.restrict k K).ResidueField ^ i) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro c; rw [pow_succ, AlgEquiv.mul_apply, hc, ih, ← pow_mul, pow_succ']
  obtain ⟨s, hs⟩ := ht
  have hσt : σ ^ t = 1 := by
    refine Subtype.ext (eq_one_of_constants (k' := k') hcomp _ fun c => ?_)
    rw [SubgroupClass.coe_pow, hpow, Module.natCard_eq_pow_finrank (K := k)
      (V := (P.restrict k K).ResidueField), ← Place.degree_eq_finrank, ← pow_mul, mul_comm _ t,
      hs, pow_mul, ← Module.natCard_eq_pow_finrank (K := k) (V := k'), Nat.card_eq_fintype_card,
      FiniteField.pow_card_pow]
  have hφ : FiniteField.frobeniusAlgEquivOfAlgebraic (P.restrict k K).ResidueField
      P.ResidueField ^ t = 1 := by
    have h : MulSemiringAction.toAlgAut (P.integers.decompositionSubgroup K)
        (P.restrict k K).ResidueField P.ResidueField σ =
        FiniteField.frobeniusAlgEquivOfAlgebraic (P.restrict k K).ResidueField P.ResidueField := by
      ext x
      rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ← Nat.card_eq_fintype_card]
      exact hσ x
    rw [← h, ← map_pow, hσt, map_one]
  have h := orderOf_dvd_of_pow_eq_one hφ
  rwa [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] at h

end Action

end SectionConjecture.Standard.HasseNorm
