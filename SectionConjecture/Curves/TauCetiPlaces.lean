import SectionConjecture.Curves.Places
import TauCeti.FieldTheory.FunctionField.Place.Basic

/-!
# Comparing places across an isomorphism of function fields

The divisor comparison for the last sentence of Draft Corollary 9.4 (`cor:full`) identifies
the given function field with the function field of a smooth proper model. Under this
identification, `Place.tauCetiEquiv` translates our additive orders into TauCeti's normalized
valuations and preserves orders and residue degrees.
-/

noncomputable section

namespace SectionConjecture.Place

open scoped WithZero

variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]

open scoped Classical in
private def toValuation (P : Place K F) : Valuation F ℤᵐ⁰ where
  toFun f := if f = 0 then 0 else WithZero.exp (-P.ord f)
  map_zero' := by simp
  map_one' := by
    have h : P.ord 1 = 0 := by simpa using P.ord_algebraMap 1
    simp [h]
  map_mul' f g := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    rw [ite_eq_right (mul_ne_zero hf hg), ite_eq_right hf, ite_eq_right hg, P.ord_mul hf hg,
      neg_add, WithZero.exp_add]
  map_add_le_max' f g := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    rcases eq_or_ne (f + g) 0 with h | h
    · simp [h]
    rw [ite_eq_right h, ite_eq_right hf, ite_eq_right hg, le_max_iff, WithZero.exp_le_exp,
      WithZero.exp_le_exp, neg_le_neg_iff, neg_le_neg_iff]
    exact min_le_iff.mp (P.min_ord_le h)

private theorem toValuation_apply (P : Place K F) {f : F} (hf : f ≠ 0) :
    P.toValuation f = WithZero.exp (-P.ord f) := by
  classical
  exact ite_eq_right hf

private def toTauCeti (t : F ≃ₐ[K] L) (P : Place K F) : TauCeti.Place K L where
  valuation := P.toValuation.comap (t.symm : L →+* F)
  valuation_surjective := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, map_zero _⟩
    obtain ⟨π, hπ⟩ := P.exists_ord_one
    have hπ0 : π ≠ 0 := by
      rintro rfl
      exact zero_ne_one (P.ord_zero.symm.trans hπ)
    refine ⟨t (π ^ (-WithZero.log y)), ?_⟩
    rw [Valuation.comap_apply, RingHom.coe_coe, t.symm_apply_apply, map_zpow₀,
      P.toValuation_apply hπ0, hπ, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      neg_neg, WithZero.exp_log hy]
  isTrivialOn := ⟨fun a ha => by
    rw [Valuation.comap_apply, RingHom.coe_coe, t.symm.commutes,
      P.toValuation_apply ((map_ne_zero _).mpr ha), P.ord_algebraMap, neg_zero,
      WithZero.exp_zero]⟩

private theorem ord_toTauCeti (t : F ≃ₐ[K] L) (P : Place K F) (f : F) :
    (toTauCeti t P).ord (t f) = P.ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero, TauCeti.Place.ord_zero, P.ord_zero]
  rw [(toTauCeti t P).ord_eq_iff_valuation_eq_exp_neg ((map_ne_zero t).mpr hf)]
  change P.toValuation (t.symm (t f)) = _
  rw [t.symm_apply_apply, P.toValuation_apply hf]

private def ofTauCeti (t : F ≃ₐ[K] L) (Q : TauCeti.Place K L) : Place K F where
  ord f := Q.ord (t f)
  ord_zero := by rw [map_zero, Q.ord_zero]
  ord_mul hx hy := by
    rw [map_mul, Q.ord_mul ((map_ne_zero t).mpr hx) ((map_ne_zero t).mpr hy)]
  min_ord_le h := by
    rw [map_add]
    exact Q.min_ord_le_ord_add (by rwa [← map_add, map_ne_zero])
  ord_algebraMap a := by rw [t.commutes, Q.ord_algebraMap]
  exists_ord_one := (Q.ord_surjective.comp t.surjective) 1

/-- Transport places along a `K`-algebra isomorphism, using TauCeti's multiplicative
valuation on the target and our additive order on the source. -/
def tauCetiEquiv (t : F ≃ₐ[K] L) : Place K F ≃ TauCeti.Place K L where
  toFun := toTauCeti t
  invFun := ofTauCeti t
  left_inv P := Place.ext (funext (ord_toTauCeti t P))
  right_inv Q := by
    refine TauCeti.Place.eq_of_integers_le fun z => ?_
    obtain ⟨f, rfl⟩ := t.surjective z
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg, Q.mem_integers_iff_ord_nonneg,
      ord_toTauCeti]
    exact id

/-- Transport preserves the order of every function, including the value at zero. -/
@[simp]
theorem ord_tauCetiEquiv (t : F ≃ₐ[K] L) (P : Place K F) (f : F) :
    (tauCetiEquiv t P).ord (t f) = P.ord f :=
  ord_toTauCeti t P f

/-- Transport preserves the residue degree over the constant field. -/
@[simp]
theorem degree_tauCetiEquiv (t : F ≃ₐ[K] L) (P : Place K F) :
    (tauCetiEquiv t P).degree = P.degree := by
  let Q := tauCetiEquiv t P
  have hord (f : F) : Q.ord (t f) = P.ord f := ord_tauCetiEquiv t P f
  have hint (f : F) : t f ∈ Q.integers ↔ f ∈ P.intSubmodule := by
    rw [Q.mem_integers_iff_ord_nonneg, hord]
    change 0 ≤ P.ord f ↔ f = 0 ∨ 0 ≤ P.ord f
    exact ⟨Or.inr, fun h => h.elim (fun hf => by rw [hf, P.ord_zero]) id⟩
  let i : P.intSubmodule →ₗ[K] Q.integers :=
    { toFun := fun x => ⟨t x, (hint x).mpr x.2⟩
      map_add' := fun x y => Subtype.ext (map_add t x.val y.val)
      map_smul' := fun a x => by
        rw [RingHom.id_apply, Algebra.smul_def]
        apply Subtype.ext
        change t (a • x.val) = algebraMap K L a * t x.val
        rw [map_smul, Algebra.smul_def] }
  let r := (IsScalarTower.toAlgHom K Q.integers Q.ResidueField).toLinearMap.comp i
  have hsurj : Function.Surjective r := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨f, hf⟩ := t.surjective (z : L)
    refine ⟨⟨f, (hint f).mp (hf.symm ▸ z.2)⟩, ?_⟩
    exact congrArg (IsLocalRing.residue Q.integers) (Subtype.ext hf)
  have hker : LinearMap.ker r = P.maxSubmodule.comap P.intSubmodule.subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    change IsLocalRing.residue Q.integers (i x) = 0 ↔ x.val = 0 ∨ 0 < P.ord x.val
    rcases eq_or_ne x.val 0 with hx | hx
    · have h : x = 0 := Subtype.ext hx
      simp [h]
    · rw [Q.residue_eq_zero_iff_ord_pos (f := i x) ((map_ne_zero t).mpr hx),
        or_iff_right hx, ← hord]
      rfl
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (r.quotKerEquivOfSurjective hsurj)
  exact e.finrank_eq.symm

end SectionConjecture.Place
