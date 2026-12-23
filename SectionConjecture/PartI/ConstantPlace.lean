import SectionConjecture.PartI.ConstantSpaces
import SectionConjecture.PartI.GeometricBaseChange
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Prolongation of rational places under extension of constants

The geometric base point used for the Abel map (Lemma 9.3, `lem:fibre`) is
the prolongation of a rational place of the original function field.
-/

namespace SectionConjecture.ConstantExtension

open scoped TensorProduct

noncomputable section

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L]

/-- A place of the field with extended constants prolongs `q` if its valuation ring pulls back
to the valuation ring of `q`. -/
def IsConstantPlace (q : TauCeti.Place K E) (Q : TauCeti.Place k L) : Prop :=
  ∀ x : E, inc (K := K) k L x ∈ Q.integers ↔ x ∈ q.integers

namespace IsConstantPlace

variable {q : TauCeti.Place K E} {Q : TauCeti.Place k L}

/-- An element of the original function field vanishes at the prolongation exactly when
it vanishes at the original place. -/
theorem valuation_lt_one_iff (hQ : IsConstantPlace q Q) (x : E) :
    Q.valuation (inc (K := K) k L x) < 1 ↔ q.valuation x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [q.valuation_lt_one_iff_ord_pos hx, Q.valuation_lt_one_iff_ord_pos
    ((map_ne_zero (inc (K := K) k L)).mpr hx)]
  have he := hQ x⁻¹
  rw [Q.mem_integers_iff_ord_nonneg, q.mem_integers_iff_ord_nonneg,
    map_inv₀, Q.ord_inv, q.ord_inv] at he
  omega

/-- A prolongation remains nontrivial on the original function field. -/
theorem exists_ord_inc_pos (hQ : IsConstantPlace q Q) :
    ∃ x : E, 0 < Q.ord (inc (K := K) k L x) := by
  obtain ⟨x, hx, hord⟩ := q.exists_ne_zero_ord_eq 1
  refine ⟨x, (Q.valuation_lt_one_iff_ord_pos ((map_ne_zero _).mpr hx)).mp
    ((hQ.valuation_lt_one_iff x).mpr ((q.valuation_lt_one_iff_ord_pos hx).mpr ?_))⟩
  omega

variable [IsScalarTower k (k ⊗[K] E) L]

private theorem inc_comp_algebraMap :
    (algebraMap k L).comp (algebraMap K k) =
      (inc (K := K) k L).comp (algebraMap K E) := by
  ext c
  change algebraMap k L (algebraMap K k c) =
    algebraMap (k ⊗[K] E) L (Algebra.TensorProduct.includeRight (algebraMap K E c))
  rw [Algebra.TensorProduct.includeRight.commutes, IsScalarTower.algebraMap_apply K k
    (k ⊗[K] E), ← IsScalarTower.algebraMap_apply k (k ⊗[K] E) L]

variable [IsFractionRing (k ⊗[K] E) L]

/-- A rational place has at most one prolongation to the field with extended constants. -/
theorem eq (hq : q.degree = 1) {P : TauCeti.Place k L} (hP : IsConstantPlace q P)
    (hQ : IsConstantPlace q Q) : P = Q := by
  refine TauCeti.Place.eq_of_integers_le fun x hx ↦ ?_
  have hres : ∀ y ∈ q.integers, ∃ a : K, q.integers.valuation (y - algebraMap K E a) < 1 := by
    intro y hy
    obtain ⟨a, ha⟩ := q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hq y hy
    exact ⟨a, (Valuation.isEquiv_valuation_valuationSubring q.valuation).lt_one_iff_lt_one.mp ha⟩
  have hcomp := compositum (K := K) (E := E) (k := k) (L := L) (N := L) (inc (K := K) k L)
    (fun _ ↦ rfl)
  have hmem : x ∈ (⊤ : Subfield E).map (inc (K := K) k L) ⊔ (algebraMap k L).fieldRange := by
    rw [← RingHom.fieldRange_eq_map, sup_comm, ← hcomp]
    exact ⟨x, rfl⟩
  exact (GeometricBaseChange.mem_iff_mem_of_mem_sup (algebraMap K k)
    (e := inc (K := K) k L) (C := (⊤ : Subfield E)) (W := q.integers)
    inc_comp_algebraMap (fun _ ↦ Subfield.mem_top _) hres P.algebraMap_mem_integers
    Q.algebraMap_mem_integers (fun y _ ↦ hP y) (fun y _ ↦ hQ y) hmem).mp hx

/-- A semilinear automorphism fixing the original function field fixes the prolongation
of any rational place. -/
theorem equivOfRingEquiv_eq (hq : q.degree = 1) (hQ : IsConstantPlace q Q)
    (σ : k ≃+* k) (τ : L ≃+* L)
    (hσ : ∀ a, τ (algebraMap k L a) = algebraMap k L (σ a))
    (hτ : ∀ x : E, τ (inc (K := K) k L x) = inc (K := K) k L x) :
    TauCeti.Place.equivOfRingEquiv σ τ hσ Q = Q := by
  refine IsConstantPlace.eq hq (fun x ↦ ?_) hQ
  rw [TauCeti.Place.mem_integers_iff, TauCeti.Place.valuation_equivOfRingEquiv,
    τ.symm_apply_eq.mpr (hτ x).symm, ← Q.mem_integers_iff]
  exact hQ x

end IsConstantPlace


/-- The residue of a regular function at a rational place, viewed in the ground field. -/
def constantResidue (q : TauCeti.Place K E) (hq : q.degree = 1) : q.integers →ₐ[K] K :=
  (q.residueFieldEquivOfDegreeEqOne hq).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom K q.integers q.ResidueField)

variable (k) in
/-- Evaluation at the rational place on the tensor product of its local ring
with the extended constants. -/
def constantEval (q : TauCeti.Place K E) (hq : q.degree = 1) : k ⊗[K] q.integers →ₐ[k] k :=
  Algebra.TensorProduct.lift (AlgHom.id k k)
    ((Algebra.ofId K k).comp (constantResidue q hq)) fun _ _ ↦ mul_comm _ _

/-- Scalar-extended evaluation on a pure tensor. -/
@[simp]
theorem constantEval_tmul (q : TauCeti.Place K E) (hq : q.degree = 1)
    (a : k) (x : q.integers) :
    constantEval k q hq (a ⊗ₜ[K] x) = a * algebraMap K k (constantResidue q hq x) :=
  Algebra.TensorProduct.lift_tmul _ _ _ a x

variable [IsScalarTower k (k ⊗[K] E) L]

variable (k L) in
/-- The inclusion into the extended function field of the tensor product
of the original local ring with the extended constants. -/
def constantIntegerMap (q : TauCeti.Place K E) : k ⊗[K] q.integers →ₐ[k] L :=
  (IsScalarTower.toAlgHom k (k ⊗[K] E) L).comp
    (Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom K q.integers E))

/-- A pure tensor maps to the product of its constant and function factors. -/
@[simp]
theorem constantIntegerMap_tmul (q : TauCeti.Place K E) (a : k) (x : q.integers) :
    constantIntegerMap k L q (a ⊗ₜ[K] x) = algebraMap k L a * inc (K := K) k L (x : E) := by
  change algebraMap (k ⊗[K] E) L (a ⊗ₜ[K] (x : E)) =
    algebraMap k L a * algebraMap (k ⊗[K] E) L ((1 : k) ⊗ₜ[K] (x : E))
  rw [IsScalarTower.algebraMap_apply k (k ⊗[K] E) L, ← map_mul]
  change _ = algebraMap (k ⊗[K] E) L ((a ⊗ₜ[K] (1 : E)) * ((1 : k) ⊗ₜ[K] (x : E)))
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem residue_eq_iff_valuation_lt_one {A B : Type} [Field A] [Field B] [Algebra A B]
    (P : TauCeti.Place A B) (x : P.integers) (a : A) :
    IsLocalRing.residue P.integers x = algebraMap A P.ResidueField a ↔
      P.valuation ((x : B) - algebraMap A B a) < 1 := by
  have he : ((x - algebraMap A P.integers a : P.integers) : B) =
      (x : B) - algebraMap A B a := by
    rw [← ValuationSubring.algebraMap_apply P.integers, _root_.map_sub,
      ← IsScalarTower.algebraMap_apply A P.integers B, ValuationSubring.algebraMap_apply]
  rw [← he, ← P.residue_eq_zero_iff_valuation_lt_one, _root_.map_sub, sub_eq_zero,
    IsScalarTower.algebraMap_apply A P.integers P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq]

private theorem valuation_sub_constantResidue_lt_one (q : TauCeti.Place K E) (hq : q.degree = 1)
    (x : q.integers) :
    q.valuation ((x : E) - algebraMap K E (constantResidue q hq x)) < 1 := by
  refine (residue_eq_iff_valuation_lt_one q _ _).mp ?_
  rw [← q.residueFieldEquivOfDegreeEqOne_apply hq]
  simp [constantResidue, IsLocalRing.ResidueField.algebraMap_eq]

namespace IsConstantPlace

variable {q : TauCeti.Place K E} {Q : TauCeti.Place k L}

/-- The tensor product of the original local ring with the extended constants maps into
the valuation ring of the prolongation. -/
theorem mem_integers (hQ : IsConstantPlace q Q) (z : k ⊗[K] q.integers) :
    constantIntegerMap k L q z ∈ Q.integers := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [constantIntegerMap_tmul]
    exact Q.integers.mul_mem _ _ (Q.algebraMap_mem_integers a) ((hQ x).mpr x.property)
  | add x y hx hy =>
    rw [map_add]
    exact Q.integers.add_mem _ _ hx hy

/-- At the prolongation, evaluation of functions in the tensor product with the original local
ring is the scalar extension of their evaluation at the rational place. -/
theorem residue_eq (hQ : IsConstantPlace q Q) (hq : q.degree = 1) (z : k ⊗[K] q.integers) :
    IsLocalRing.residue Q.integers ⟨constantIntegerMap k L q z, hQ.mem_integers z⟩ =
      algebraMap k Q.ResidueField (constantEval k q hq z) := by
  refine (residue_eq_iff_valuation_lt_one Q _ _).mpr ?_
  change Q.valuation (constantIntegerMap k L q z - algebraMap k L (constantEval k q hq z)) < 1
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [constantIntegerMap_tmul, constantEval_tmul, map_mul, ← mul_sub]
    have hx := (hQ.valuation_lt_one_iff _).mpr (valuation_sub_constantResidue_lt_one q hq x)
    rw [map_sub, ← RingHom.comp_apply, ← inc_comp_algebraMap, RingHom.comp_apply] at hx
    rw [map_mul]
    exact (mul_le_of_le_one_left' (Q.mem_integers_iff.mp (Q.algebraMap_mem_integers a))).trans_lt hx
  | add x y hx hy =>
    simp only [map_add, add_sub_add_comm]
    exact (Q.valuation.map_add _ _).trans_lt (max_lt hx hy)

end IsConstantPlace

variable [IsFractionRing (k ⊗[K] E) L]

private theorem constantIntegerMap_injective (q : TauCeti.Place K E) :
    Function.Injective (constantIntegerMap k L q) := by
  refine (IsFractionRing.injective (k ⊗[K] E) L).comp ?_
  exact TensorProduct.map_injective_of_flat_flat (AlgHom.id K k).toLinearMap
    (IsScalarTower.toAlgHom K q.integers E).toLinearMap Function.injective_id Subtype.val_injective

/-- A rational place prolongs to the extension of constants. Apply Stichtenoth's Theorem 1.1.19
to the tensor product of the original local ring with the extended constants and the kernel
of its scalar-extended residue map. -/
theorem exists_isConstantPlace (hL : TauCeti.IsFunctionField k L) (q : TauCeti.Place K E)
    (hq : q.degree = 1) : ∃ Q : TauCeti.Place k L, IsConstantPlace q Q := by
  let f := (constantIntegerMap k L q).toRingHom
  let e : (k ⊗[K] q.integers) ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ constantIntegerMap_injective q (congrArg Subtype.val h),
      f.rangeRestrict_surjective⟩
  let φ := (constantEval k q hq).toRingHom.comp e.symm.toRingHom
  let I := RingHom.ker φ
  have hmem {z : k ⊗[K] q.integers} (hz : constantEval k q hq z = 0) : e z ∈ I := by
    change constantEval k q hq (e.symm (e z)) = 0
    simpa only [e.symm_apply_apply] using hz
  have hf (a : k) : algebraMap k L a ∈ f.range :=
    ⟨algebraMap k (k ⊗[K] q.integers) a, (constantIntegerMap k L q).commutes a⟩
  have he (x : q.integers) : ((e ((1 : k) ⊗ₜ[K] x) : f.range) : L) =
      inc (K := K) k L (x : E) := by
    change constantIntegerMap k L q ((1 : k) ⊗ₜ[K] x) = _
    rw [constantIntegerMap_tmul, map_one, one_mul]
  have hres {x : q.integers} (hx : q.valuation (x : E) < 1) :
      constantEval k q hq ((1 : k) ⊗ₜ[K] x) = 0 := by
    have hz := q.residue_eq_zero_iff_valuation_lt_one.mpr hx
    simp [constantResidue, IsLocalRing.ResidueField.algebraMap_eq, hz]
  have hn : I ≠ ⊥ := by
    obtain ⟨t, ht0, ht⟩ := q.exists_ne_zero_ord_eq 1
    have htv := (q.valuation_lt_one_iff_ord_pos ht0).mpr (show 0 < q.ord t by rw [ht]; decide)
    let t' : q.integers := ⟨t, q.mem_integers_iff.mpr htv.le⟩
    intro hbot
    have htI := hmem (hres (x := t') htv)
    rw [hbot, Ideal.mem_bot] at htI
    exact (map_ne_zero (inc (K := K) k L)).mpr ht0
      ((he t').symm.trans (congrArg Subtype.val htI))
  obtain ⟨Q, hQmem, hQlt⟩ := TauCeti.Place.exists_forall_mem_integers_and_valuation_lt_one
    hL hf (RingHom.ker_ne_top φ) hn
  refine ⟨Q, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · by_contra hqmem
    have hlt : q.valuation x⁻¹ < 1 := by
      rw [q.mem_integers_iff, not_le] at hqmem
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hqmem
    let x' : q.integers := ⟨x⁻¹, q.mem_integers_iff.mpr hlt.le⟩
    have H := hQlt _ (hmem (hres (x := x') hlt))
    rw [he, show (x' : E) = x⁻¹ from rfl, map_inv₀, map_inv₀] at H
    have hx0 : x ≠ 0 := fun h ↦ hqmem (h ▸ q.integers.zero_mem)
    exact (not_lt_of_ge (Q.mem_integers_iff.mp hx))
      ((inv_lt_one₀ ((Valuation.pos_iff _).mpr ((map_ne_zero _).mpr hx0))).mp H)
  · simpa only [he] using hQmem (e ((1 : k) ⊗ₜ[K] (⟨x, hx⟩ : q.integers)))

end

end SectionConjecture.ConstantExtension
