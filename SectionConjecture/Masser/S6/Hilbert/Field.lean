import SectionConjecture.Masser.S6.Hilbert.Graded
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Discriminant
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The function field of a finite extension of a polynomial ring

Let `𝔅 = k[Y₀, …, Y_r]`, `k` of characteristic zero, and let `A ⊇ 𝔅` be a domain, finite over
`𝔅`, generated as a `k`-algebra by a subspace `V`. Write `𝕂, 𝕃` for the fraction fields.

* Some `u ∈ V` is a primitive element of `𝕃/𝕂`: the proper intermediate fields are finitely
  many, and each meets `V` in a proper subspace.
* For such a `u`, with `F` the minimal polynomial of `u` over `𝔅` (which is integrally closed),
  there is `d ≠ 0` in `𝔅` (the discriminant) such that `d a` is a polynomial in `u` over `𝔅`
  of degree `< e = [𝕃 : 𝕂]` for every `a ∈ A`; this polynomial `repA a` is unique, and
  `a ↦ repA a` is `k`-linear.
* There are `s ≠ 0` in `𝔅` and `U, V ∈ 𝔅[X]` with `U F + V F' = s`.
-/

open MvPolynomial

open scoped Polynomial

set_option linter.unusedSectionVars false

namespace SectionConjecture.Masser.Hilbert

noncomputable section

variable (k : Type*) [Field k] (r : ℕ)

set_option hygiene false in
local notation "𝔅" => MvPolynomial (Fin (r + 1)) k

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra k A] [Algebra 𝔅 A]
  [IsScalarTower k 𝔅 A] [FaithfulSMul 𝔅 A]

set_option hygiene false in
local notation "𝕂" => FractionRing 𝔅
set_option hygiene false in
local notation "𝕃" => FractionRing A

attribute [local instance] FractionRing.liftAlgebra

variable {k r}

lemma algebraMap_smul_eq (c : k) (a : A) :
    algebraMap A 𝕃 (c • a) = algebraMap 𝕂 𝕃 (algebraMap 𝔅 𝕂 (C c)) * algebraMap A 𝕃 a := by
  rw [← IsScalarTower.algebraMap_apply 𝔅 𝕂 𝕃, IsScalarTower.algebraMap_apply 𝔅 A 𝕃, ← map_mul,
    ← Algebra.smul_def, ← MvPolynomial.algebraMap_eq, algebraMap_smul]

/-- The elements of `V` lying in an intermediate field. -/
def subspaceIn (V : Submodule k A) (E : IntermediateField 𝕂 𝕃) : Submodule k V where
  carrier := {v | algebraMap A 𝕃 v ∈ E}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Submodule.coe_add, map_add] at *
    exact E.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c v hv := by
    simp only [Set.mem_setOf_eq, Submodule.coe_smul] at *
    rw [algebraMap_smul_eq (r := r)]
    exact E.mul_mem (E.algebraMap_mem _) hv

lemma eq_top_of_subspaceIn (V : Submodule k A) (hV : Algebra.adjoin k (V : Set A) = ⊤)
    (E : IntermediateField 𝕂 𝕃) (hE : subspaceIn V E = ⊤) : E = ⊤ := by
  let S : Subalgebra k A :=
    { carrier := {a | algebraMap A 𝕃 a ∈ E}
      mul_mem' := fun ha hb => by
        simp only [Set.mem_setOf_eq, map_mul] at *
        exact E.mul_mem ha hb
      add_mem' := fun ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact E.add_mem ha hb
      algebraMap_mem' := fun c => by
        simp only [Set.mem_setOf_eq]
        have : algebraMap k A c = c • (1 : A) := Algebra.algebraMap_eq_smul_one c
        rw [this, algebraMap_smul_eq (r := r), map_one, mul_one]
        exact E.algebraMap_mem _ }
  have hVS : (V : Set A) ⊆ S := fun v hv => by
    have : (⟨v, hv⟩ : V) ∈ subspaceIn V E := hE ▸ Submodule.mem_top
    exact this
  have hall : ∀ a : A, algebraMap A 𝕃 a ∈ E := fun a => by
    have : a ∈ Algebra.adjoin k (V : Set A) := hV ▸ Algebra.mem_top
    exact Algebra.adjoin_le hVS this
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  exact E.div_mem (hall a) (hall b)

variable [Algebra.IsIntegral 𝔅 A] [Module.Finite 𝔅 A]

scoped instance : FiniteDimensional 𝕂 𝕃 := inferInstance

variable [CharZero k]

scoped instance charZero_fractionRing : CharZero 𝕂 :=
  charZero_of_injective_algebraMap (algebraMap k 𝕂).injective

scoped instance : Algebra.IsSeparable 𝕂 𝕃 := inferInstance

/-- A primitive element of `𝕃/𝕂` in a generating subspace. -/
theorem exists_primitive (V : Submodule k A) (hV : Algebra.adjoin k (V : Set A) = ⊤) :
    ∃ u ∈ V, IntermediateField.adjoin 𝕂 {algebraMap A 𝕃 u} = ⊤ := by
  classical
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have : Finite (IntermediateField 𝕂 𝕃) :=
    Field.finite_intermediateField_of_exists_primitive_element 𝕂 𝕃
      (Field.exists_primitive_element 𝕂 𝕃)
  let s : Finset (Submodule k V) :=
    (Set.toFinite {E : IntermediateField 𝕂 𝕃 | E ≠ ⊤}).toFinset.image (subspaceIn V)
  have hs : ⊤ ∉ s := by
    simp only [s, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_exists,
      not_and]
    exact fun E hE h => hE (eq_top_of_subspaceIn V hV E h)
  have hcov := Subspace.biUnion_ne_univ_of_top_notMem hs
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ ⋃ p ∈ s, (p : Set V) := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hcov (Set.eq_univ_of_forall h)
  refine ⟨v, v.2, ?_⟩
  by_contra hne
  apply hv
  rw [Set.mem_iUnion₂]
  refine ⟨subspaceIn V (IntermediateField.adjoin 𝕂 {algebraMap A 𝕃 v}),
    Finset.mem_image.mpr ⟨_, by simpa using hne, rfl⟩, ?_⟩
  exact IntermediateField.mem_adjoin_simple_self 𝕂 _

section Primitive

variable {u : A} (hu : IntermediateField.adjoin 𝕂 {algebraMap A 𝕃 u} = ⊤)

variable (r) in
lemma isIntegral_algebraMap_fractionRing (a : A) : IsIntegral 𝔅 (algebraMap A 𝕃 a) :=
  (Algebra.IsIntegral.isIntegral a).map (IsScalarTower.toAlgHom 𝔅 A 𝕃)

/-- The power basis `1, u, …, u^{e-1}` of `𝕃/𝕂`. -/
def primBasis : PowerBasis 𝕂 𝕃 :=
  PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral _) hu

@[simp]
lemma primBasis_gen : (primBasis hu).gen = algebraMap A 𝕃 u :=
  PowerBasis.ofAdjoinSimpleEqTop_gen _ _

lemma primBasis_dim : (primBasis hu).dim = Module.finrank 𝕂 𝕃 :=
  (primBasis hu).finrank.symm

/-- The minimal polynomial of `u` over `𝔅` (the unused argument fixes the base). -/
@[nolint unusedArguments]
def primPoly (_ : IntermediateField.adjoin 𝕂 {algebraMap A 𝕃 u} = ⊤) : 𝔅[X] :=
  minpoly 𝔅 (algebraMap A 𝕃 u)

lemma primPoly_monic : (primPoly hu).Monic :=
  minpoly.monic (isIntegral_algebraMap_fractionRing r u)

lemma aeval_primPoly : Polynomial.aeval (algebraMap A 𝕃 u) (primPoly hu) = 0 :=
  minpoly.aeval _ _

lemma map_primPoly : (primPoly hu).map (algebraMap 𝔅 𝕂) = minpoly 𝕂 (algebraMap A 𝕃 u) :=
  (minpoly.isIntegrallyClosed_eq_field_fractions' 𝕂 (isIntegral_algebraMap_fractionRing r u)).symm

lemma natDegree_primPoly : (primPoly hu).natDegree = (primBasis hu).dim := by
  rw [primBasis, PowerBasis.ofAdjoinSimpleEqTop_dim, ← map_primPoly hu,
    (primPoly_monic hu).natDegree_map]

lemma eq_of_aeval_eq {g h : 𝔅[X]} (hg : g.natDegree < (primBasis hu).dim)
    (hh : h.natDegree < (primBasis hu).dim)
    (he : Polynomial.aeval (algebraMap A 𝕃 u) g = Polynomial.aeval (algebraMap A 𝕃 u) h) :
    g = h := by
  rw [← sub_eq_zero]
  set p := (g - h).map (algebraMap 𝔅 𝕂)
  have hp : Polynomial.aeval (algebraMap A 𝕃 u) p = 0 := by
    rw [Polynomial.aeval_map_algebraMap, map_sub, he, sub_self]
  have hinj : Function.Injective (Polynomial.map (algebraMap 𝔅 𝕂)) :=
    Polynomial.map_injective _ (IsFractionRing.injective 𝔅 𝕂)
  by_contra h0
  have hp0 : p ≠ 0 := fun h' => h0 (hinj (by rw [Polynomial.map_zero]; exact h'))
  have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero 𝕂 _ hp0 hp)
  rw [← map_primPoly hu, (primPoly_monic hu).natDegree_map, natDegree_primPoly hu] at this
  have h2 : p.natDegree ≤ (g - h).natDegree := Polynomial.natDegree_map_le
  have h3 := Polynomial.natDegree_sub_le g h
  omega

/-- The discriminant of the power basis, as an element of `𝔅`. -/
lemma exists_discr :
    ∃ d : 𝔅, d ≠ 0 ∧ algebraMap 𝔅 𝕂 d = Algebra.discr 𝕂 (primBasis hu).basis := by
  have hint : IsIntegral 𝔅 (Algebra.discr 𝕂 (primBasis hu).basis) := by
    refine Algebra.discr_isIntegral 𝕂 fun i => ?_
    rw [PowerBasis.coe_basis, primBasis_gen]
    exact (isIntegral_algebraMap_fractionRing r u).pow _
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨d, fun h => ?_, hd⟩
  rw [h, map_zero] at hd
  exact Algebra.discr_not_zero_of_basis 𝕂 _ hd.symm

/-- The discriminant `d`, with `d • A ⊆ 𝔅[u]`. -/
def primDiscr : 𝔅 := (exists_discr hu).choose

lemma primDiscr_ne_zero : primDiscr hu ≠ 0 := (exists_discr hu).choose_spec.1

lemma algebraMap_primDiscr :
    algebraMap 𝔅 𝕂 (primDiscr hu) = Algebra.discr 𝕂 (primBasis hu).basis :=
  (exists_discr hu).choose_spec.2

lemma exists_rep (a : A) : ∃ g : 𝔅[X], g.natDegree < (primBasis hu).dim ∧
    Polynomial.aeval (algebraMap A 𝕃 u) g =
      algebraMap 𝔅 𝕃 (primDiscr hu) * algebraMap A 𝕃 a := by
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin 𝕂 (R := 𝔅) (B := primBasis hu)
    (by rw [primBasis_gen]; exact isIntegral_algebraMap_fractionRing r u)
    (isIntegral_algebraMap_fractionRing r a)
  rw [Algebra.adjoin_singleton_eq_range_aeval, primBasis_gen] at hmem
  obtain ⟨g, hg⟩ := hmem
  refine ⟨g %ₘ primPoly hu, ?_, ?_⟩
  · have := Polynomial.natDegree_modByMonic_lt g (primPoly_monic hu) (fun h => by
      have h1 := natDegree_primPoly hu
      rw [h, Polynomial.natDegree_one] at h1
      exact (primBasis hu).dim_pos.ne h1)
    rwa [natDegree_primPoly hu] at this
  · rw [Polynomial.aeval_modByMonic_eq_self_of_root (aeval_primPoly hu)]
    change Polynomial.aeval _ g = _ at hg
    rw [hg, Algebra.smul_def, ← algebraMap_primDiscr, ← IsScalarTower.algebraMap_apply]

/-- The polynomial `g` of degree `< e` with `g(u) = d a`. -/
def repA (a : A) : 𝔅[X] := (exists_rep hu a).choose

lemma natDegree_repA (a : A) : (repA hu a).natDegree < (primBasis hu).dim :=
  (exists_rep hu a).choose_spec.1

lemma aeval_repA (a : A) : Polynomial.aeval (algebraMap A 𝕃 u) (repA hu a) =
    algebraMap 𝔅 𝕃 (primDiscr hu) * algebraMap A 𝕃 a :=
  (exists_rep hu a).choose_spec.2

lemma repA_add (a b : A) : repA hu (a + b) = repA hu a + repA hu b := by
  refine eq_of_aeval_eq hu (natDegree_repA hu _) ((Polynomial.natDegree_add_le _ _).trans_lt
    (max_lt (natDegree_repA hu a) (natDegree_repA hu b))) ?_
  rw [map_add, aeval_repA, aeval_repA, aeval_repA, map_add, mul_add]

lemma repA_smul (c : k) (a : A) : repA hu (c • a) = Polynomial.C (C c) * repA hu a := by
  refine eq_of_aeval_eq hu (natDegree_repA hu _) ((Polynomial.natDegree_C_mul_le _ _).trans_lt
    (natDegree_repA hu a)) ?_
  rw [map_mul, aeval_repA, aeval_repA, Polynomial.aeval_C, algebraMap_smul_eq (r := r),
    ← IsScalarTower.algebraMap_apply 𝔅 𝕂 𝕃]
  ring

lemma repA_algebraMap_mul (b : 𝔅) (a : A) :
    repA hu (algebraMap 𝔅 A b * a) = (Polynomial.C b * repA hu a) %ₘ primPoly hu := by
  have h1 : primPoly hu ≠ 1 := fun h => by
    have h1 := natDegree_primPoly hu
    rw [h, Polynomial.natDegree_one] at h1
    exact (primBasis hu).dim_pos.ne h1
  have hlt := Polynomial.natDegree_modByMonic_lt (Polynomial.C b * repA hu a)
    (primPoly_monic hu) h1
  rw [natDegree_primPoly hu] at hlt
  refine eq_of_aeval_eq hu (natDegree_repA hu _) hlt ?_
  rw [Polynomial.aeval_modByMonic_eq_self_of_root (aeval_primPoly hu), map_mul, aeval_repA,
    aeval_repA, Polynomial.aeval_C, map_mul, ← IsScalarTower.algebraMap_apply 𝔅 A 𝕃]
  ring

/-- A Bezout relation `U F + V F' = s` with `s ≠ 0` in `𝔅`. -/
lemma exists_bezout : ∃ s : 𝔅, s ≠ 0 ∧ ∃ U V : 𝔅[X],
    U * primPoly hu + V * Polynomial.derivative (primPoly hu) = Polynomial.C s := by
  have hsep : (minpoly 𝕂 (algebraMap A 𝕃 u)).Separable :=
    Algebra.IsSeparable.isSeparable 𝕂 _
  rw [← map_primPoly hu, Polynomial.Separable, Polynomial.derivative_map] at hsep
  obtain ⟨a, b, hab⟩ := hsep
  obtain ⟨c₁, hc₁, h₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors 𝔅) a
  obtain ⟨c₂, hc₂, h₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors 𝔅) b
  set a' := IsLocalization.integerNormalization (nonZeroDivisors 𝔅) a
  set b' := IsLocalization.integerNormalization (nonZeroDivisors 𝔅) b
  have hinj : Function.Injective (Polynomial.map (algebraMap 𝔅 𝕂)) :=
    Polynomial.map_injective _ (IsFractionRing.injective 𝔅 𝕂)
  refine ⟨c₁ * c₂, mul_ne_zero (nonZeroDivisors.ne_zero hc₁) (nonZeroDivisors.ne_zero hc₂),
    Polynomial.C c₂ * a', Polynomial.C c₁ * b', hinj ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h₁, h₂]
  rw [← algebraMap_smul 𝕂 c₁ a, ← algebraMap_smul 𝕂 c₂ b, Polynomial.smul_eq_C_mul,
    Polynomial.smul_eq_C_mul]
  have : Polynomial.C (algebraMap 𝔅 𝕂 c₁ * algebraMap 𝔅 𝕂 c₂) *
      (a * (primPoly hu).map (algebraMap 𝔅 𝕂) +
        b * (Polynomial.derivative (primPoly hu)).map (algebraMap 𝔅 𝕂)) =
      Polynomial.C (algebraMap 𝔅 𝕂 (c₁ * c₂)) := by
    rw [hab, mul_one, map_mul (algebraMap 𝔅 𝕂)]
  rw [← this, Polynomial.C_mul]
  ring

end Primitive

end

end SectionConjecture.Masser.Hilbert
