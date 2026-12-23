import Belyi.CurveField.RiemannRochSpace
import SectionConjecture.PartI.PointSectionSurj

/-!
# Places of `F/K` as places of a `belyi` curve field

Let `K` be a number field and `F/K` a curve function field. Then `F` is a *curve field* in
the sense of the `belyi` library (`Belyi.CurveField.IsCurveField`): a finite extension of
`ℚ(t)` for some `t` transcendental over `ℚ`. `belyi` develops places, divisors and
Riemann–Roch spaces of curve fields over `ℚ`. This file compares them with the places,
divisors and Riemann–Roch spaces of `F/K` in `SectionConjecture.Curves.Places`, so that
`belyi`'s results can be used here.

* `isCurveField`: `F` is a curve field.
* `Place.belyiEquiv`: the places of `F/K` are the places of the curve field `F`. A place
  containing `ℚ` contains the integral element of `K`, and two normalized discrete
  valuations with the same valuation ring agree (`Place.ord_toBelyi`).
* `Place.deg_toBelyi`: degrees over `ℚ` are `[K : ℚ]` times degrees over `K`.
* `Divisor.toBelyi`, `Divisor.L_toBelyi`, `Divisor.ell_toBelyi`: the comparison of divisors,
  degrees and Riemann–Roch spaces.
* Consequences in our conventions: Riemann–Roch spaces are finite-dimensional
  (`Divisor.finiteDimensional_space`), the dimension estimate `Divisor.ell_le_of_le`
  (Stichtenoth, Lemma 1.4.8), principal divisors `Divisor.principal` have degree zero
  (`Divisor.deg_principal`), and `ℓ` is invariant under linear equivalence
  (`Divisor.ell_add_principal`).
-/

noncomputable section

namespace SectionConjecture

open IsLocalRing
open scoped IntermediateField

section Valuations

variable {F : Type*} [Field F]

/-- A function `F → ℤ` that is additive on products of non-zero elements maps integer powers
to multiples. -/
private theorem map_zpow_of_map_mul {f : F → ℤ}
    (hf : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y) {x : F} (hx : x ≠ 0) (n : ℤ) :
    f (x ^ n) = n * f x := by
  have h1 : f 1 = 0 := by
    have := hf (one_ne_zero (α := F)) one_ne_zero
    rw [mul_one] at this
    omega
  have hpow : ∀ m : ℕ, f (x ^ m) = m * f x := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hf (pow_ne_zero m hx) hx, ih]
      push_cast
      ring
  cases n with
  | ofNat m => simpa using hpow m
  | negSucc m =>
    have hinv := hf (inv_ne_zero (pow_ne_zero (m + 1) hx)) (pow_ne_zero (m + 1) hx)
    rw [inv_mul_cancel₀ (pow_ne_zero (m + 1) hx), h1, hpow] at hinv
    rw [zpow_negSucc, Int.negSucc_eq]
    push_cast at hinv ⊢
    linarith

/-- Two normalized discrete valuations `F → ℤ` with the same valuation ring agree. -/
private theorem eq_of_nonneg_iff {o b : F → ℤ}
    (ho : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → o (x * y) = o x + o y)
    (hb : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → b (x * y) = b x + b y)
    (hob : ∀ x : F, x ≠ 0 → (0 ≤ o x ↔ 0 ≤ b x)) {π : F} (hπ0 : π ≠ 0) (hπ : o π = 1)
    {w : F} (hw0 : w ≠ 0) (hw : b w = 1) {x : F} (hx : x ≠ 0) : o x = b x := by
  -- `b y = o y * b π` for every `y ≠ 0`.
  have key : ∀ y : F, y ≠ 0 → b y = o y * b π := by
    intro y hy
    have hπn : π ^ (-o y) ≠ 0 := zpow_ne_zero _ hπ0
    have hz : o (y * π ^ (-o y)) = 0 := by
      rw [ho hy hπn, map_zpow_of_map_mul ho hπ0, hπ]
      ring
    have hz0 : y * π ^ (-o y) ≠ 0 := mul_ne_zero hy hπn
    have hzi : o (y * π ^ (-o y))⁻¹ = 0 := by
      have := map_zpow_of_map_mul ho hz0 (-1)
      rw [zpow_neg_one] at this
      rw [this, hz, mul_zero]
    have h1 := (hob _ hz0).1 hz.ge
    have h2 := (hob _ (inv_ne_zero hz0)).1 hzi.ge
    have h3 := map_zpow_of_map_mul hb hz0 (-1)
    rw [zpow_neg_one] at h3
    rw [h3] at h2
    have h4 : b (y * π ^ (-o y)) = 0 := by omega
    rw [hb hy hπn, map_zpow_of_map_mul hb hπ0] at h4
    linarith
  have hbπ : b π = 1 := by
    have h1 := key w hw0
    rw [hw] at h1
    have h2 : 0 ≤ b π := (hob π hπ0).1 (by rw [hπ]; exact zero_le_one)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1.symm with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  rw [key x hx, hbπ, mul_one]

end Valuations

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **A curve function field over a number field is a `belyi` curve field.** Pick `t`
transcendental over `K`. It is a transcendence basis of `F/ℚ`, since `trdeg_ℚ F =
trdeg_ℚ K + trdeg_K F = 1`, so `F/ℚ(t)` is algebraic. It is also finitely generated:
`F` is generated over `ℚ` by generators of `F/K` and a basis of `K/ℚ`. -/
theorem isCurveField [NumberField K] [CharZero F] (hF : IsCurveFunctionField K F) :
    Belyi.CurveField.IsCurveField F := by
  -- `trdeg_ℚ F = 1`.
  have htrQ : Algebra.trdeg ℚ F = 1 := by
    have h := trdeg_add_eq ℚ K (A := F)
    rw [trdeg_eq_zero, hF.trdeg_eq_one, zero_add] at h
    exact h.symm
  -- An element transcendental over `ℚ`.
  obtain ⟨t, ht⟩ : ∃ t : F, Transcendental ℚ t := by
    by_contra h
    push Not at h
    have : Algebra.IsAlgebraic ℚ F := ⟨fun x => not_not.mp (h x)⟩
    rw [trdeg_eq_zero] at htrQ
    exact zero_ne_one htrQ
  have htb : IsTranscendenceBasis ℚ (fun _ : Unit ↦ t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by rw [htrQ]; simp)
  have halg : Algebra.IsAlgebraic ℚ⟮t⟯ F := by
    have := htb.isAlgebraic_field
    rwa [Set.range_const] at this
  -- `F` is finitely generated over `ℚ`.
  obtain ⟨S, hS⟩ := hF.fg
  let B := Module.finBasis ℚ K
  classical
  let T : Finset F := S ∪ Finset.univ.image fun i => algebraMap K F (B i)
  have hT : IntermediateField.adjoin ℚ (T : Set F) = ⊤ := by
    rw [eq_top_iff]
    have hK : Set.range (algebraMap K F) ⊆ IntermediateField.adjoin ℚ (T : Set F) := by
      rintro _ ⟨a, rfl⟩
      rw [← B.sum_repr a, map_sum]
      refine Subfield.sum_mem _ fun i _ => ?_
      rw [map_rat_smul, Rat.smul_def]
      refine mul_mem (SubfieldClass.ratCast_mem _ _) ?_
      exact IntermediateField.subset_adjoin _ _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have h2 : (⊤ : IntermediateField K F).toSubfield ≤
        (IntermediateField.adjoin ℚ (T : Set F)).toSubfield := by
      rw [← hS, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      refine Set.union_subset hK fun x hx => ?_
      exact IntermediateField.subset_adjoin _ _ (Finset.mem_union_left _ hx)
    exact fun x _ => h2 (by trivial)
  -- Hence `F` is finite over `ℚ(t)`.
  refine ⟨t, ht, ?_⟩
  have htop : IntermediateField.adjoin ℚ⟮t⟯ (T : Set F) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := ℚ), eq_top_iff, ← hT,
      IntermediateField.adjoin_le_iff]
    exact IntermediateField.subset_adjoin _ _
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ⟮t⟯) (S := (T : Set F))
    (fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

namespace Place

section CharZero

/-- A place of `F/K` as a place of the curve field `F` (`belyi`): its valuation ring, which
contains `ℚ ⊆ K`. -/
def toBelyi [CharZero K] (P : Place K F) : Belyi.CurveField.Place F :=
  ⟨P.valuationSubring, fun h => by
      obtain ⟨z, hz⟩ := P.exists_ord_one
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [P.ord_zero] at hz
        exact zero_ne_one hz
      have hmem : z⁻¹ ∈ P.valuationSubring := by
        rw [h]
        exact ValuationSubring.mem_top _
      rcases hmem with h0 | h0
      · exact inv_ne_zero hz0 h0
      · rw [P.ord_inv hz0, hz] at h0
        omega,
    fun q => .inr (by rw [← map_ratCast (algebraMap K F) q, P.ord_algebraMap])⟩

theorem toBelyi_val [CharZero K] (P : Place K F) : P.toBelyi.1 = P.valuationSubring := rfl

theorem mem_toBelyi_iff [CharZero K] (P : Place K F) {x : F} : x ∈ P.toBelyi.1 ↔ x = 0 ∨ 0 ≤ P.ord x :=
  Iff.rfl

variable [CharZero K] [CharZero F] [Belyi.CurveField.IsCurveField F]

/-- The valuation of a place of `F/K` is the normalized valuation of the corresponding place of
the curve field `F`. -/
theorem ord_toBelyi (P : Place K F) (x : F) : P.toBelyi.ord x = P.ord x := by
  by_cases hx : x = 0
  · rw [hx, Belyi.CurveField.Place.ord_zero, P.ord_zero]
  obtain ⟨π, hπ⟩ := P.exists_ord_one
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [P.ord_zero] at hπ
    exact zero_ne_one hπ
  obtain ⟨w, hw⟩ := P.toBelyi.exists_ord_eq_one
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Belyi.CurveField.Place.ord_zero] at hw
    exact zero_ne_one hw
  refine (eq_of_nonneg_iff (o := P.ord) (b := P.toBelyi.ord) P.ord_mul
    (fun hx hy => P.toBelyi.ord_mul hx hy) (fun y hy => ?_) hπ0 hπ hw0 hw hx).symm
  have h1 := P.toBelyi.mem_iff_ord_nonneg (f := y)
  rw [P.mem_toBelyi_iff] at h1
  simp only [hy, false_or] at h1
  exact h1

end CharZero

variable [NumberField K] [CharZero F] [Belyi.CurveField.IsCurveField F]

/-- A place of the curve field `F` (`belyi`) as a place of `F/K`: its valuation is trivial on
`K`, which is algebraic over `ℚ`. -/
def ofBelyi (B : Belyi.CurveField.Place F) : Place K F where
  ord := B.ord
  ord_zero := B.ord_zero
  ord_mul hx hy := B.ord_mul hx hy
  min_ord_le h := B.min_le_ord_add h
  ord_algebraMap a := B.ord_algebraMap a
  exists_ord_one := B.exists_ord_eq_one

@[simp]
theorem ord_ofBelyi (B : Belyi.CurveField.Place F) (x : F) :
    (ofBelyi (K := K) B).ord x = B.ord x := rfl

@[simp]
theorem ofBelyi_toBelyi (P : Place K F) : ofBelyi P.toBelyi = P :=
  Place.ext (funext fun x => P.ord_toBelyi x)

@[simp]
theorem toBelyi_ofBelyi (B : Belyi.CurveField.Place F) : (ofBelyi (K := K) B).toBelyi = B :=
  Subtype.ext (ValuationSubring.ext _ _ fun _ => B.mem_iff_ord_nonneg.symm)

variable (K F) in
/-- **The places of `F/K` are the places of the curve field `F`.** -/
def belyiEquiv : Place K F ≃ Belyi.CurveField.Place F where
  toFun := toBelyi
  invFun := ofBelyi
  left_inv := ofBelyi_toBelyi
  right_inv := toBelyi_ofBelyi

theorem toBelyi_injective : Function.Injective (toBelyi (K := K) (F := F)) :=
  (belyiEquiv K F).injective

/-- The residue map `O_P → κ(P)`, as a `K`-linear map out of `O_P` seen as a `K`-subspace. -/
private def residueLinearMap (P : Place K F) :
    letI : Algebra K P.toBelyi.ResidueField :=
      (P.toBelyi.residue.comp ((algebraMap K F).codRestrict P.toBelyi.1.toSubring
        fun a => .inr (P.ord_algebraMap a).ge)).toAlgebra
    P.intSubmodule →ₗ[K] P.toBelyi.ResidueField :=
  letI : Algebra K P.toBelyi.ResidueField :=
    (P.toBelyi.residue.comp ((algebraMap K F).codRestrict P.toBelyi.1.toSubring
      fun a => .inr (P.ord_algebraMap a).ge)).toAlgebra
  { toFun := fun x => P.toBelyi.residue ⟨x.1, x.2⟩
    map_add' := fun x y => by
      rw [← map_add]
      rfl
    map_smul' := fun a x => by
      rw [RingHom.id_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        ← map_mul]
      congr 1
      exact Subtype.ext (Algebra.smul_def a x.1) }

/-- **Degrees over `ℚ` and over `K`.** The residue field of the curve field `F` at `P` has
`ℚ`-dimension `[K : ℚ] · deg P`. -/
theorem deg_toBelyi (P : Place K F) : P.toBelyi.deg = Module.finrank ℚ K * P.degree := by
  let _ : Algebra K P.toBelyi.ResidueField :=
    (P.toBelyi.residue.comp ((algebraMap K F).codRestrict P.toBelyi.1.toSubring
      fun a => .inr (P.ord_algebraMap a).ge)).toAlgebra
  have : IsScalarTower ℚ K P.toBelyi.ResidueField :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let f := P.residueLinearMap
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨a, rfl⟩ := P.toBelyi.residue_surjective y
    exact ⟨⟨a.1, a.2⟩, rfl⟩
  have hker : LinearMap.ker f = P.maxSubmodule.comap P.intSubmodule.subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    change P.toBelyi.residue ⟨x.1, x.2⟩ = 0 ↔ (x.1 = 0 ∨ 0 < P.ord x.1)
    rw [Belyi.CurveField.Place.residue_eq_zero_iff]
    by_cases hx : x.1 = 0
    · simp only [hx, true_or, iff_true]
      exact zero_mem _
    · rw [← P.toBelyi.ord_pos_iff_mem_maximalIdeal (a := ⟨x.1, x.2⟩) hx, P.ord_toBelyi]
      simp [hx]
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)
  rw [Belyi.CurveField.Place.deg, degree, e.finrank_eq, Module.finrank_mul_finrank]

end Place

namespace Divisor

variable [NumberField K] [CharZero F] [Belyi.CurveField.IsCurveField F]

/-- A divisor of `F/K` as a divisor of the curve field `F`. -/
def toBelyi (D : Divisor K F) : Belyi.CurveField.Divisor F :=
  Finsupp.mapDomain Place.toBelyi D

theorem toBelyi_apply (D : Divisor K F) (B : Belyi.CurveField.Place F) :
    D.toBelyi B = D (Place.ofBelyi B) := by
  conv_lhs => rw [← Place.toBelyi_ofBelyi (K := K) B]
  exact Finsupp.mapDomain_apply_of_injective Place.toBelyi_injective D _

@[simp]
theorem toBelyi_apply_toBelyi (D : Divisor K F) (P : Place K F) :
    D.toBelyi P.toBelyi = D P := by
  rw [toBelyi_apply, Place.ofBelyi_toBelyi]

omit [CharZero F] [Belyi.CurveField.IsCurveField F] in
theorem toBelyi_add (D E : Divisor K F) : (D + E).toBelyi = D.toBelyi + E.toBelyi :=
  Finsupp.mapDomain_add

theorem toBelyi_le_toBelyi {D E : Divisor K F} (h : D ≤ E) : D.toBelyi ≤ E.toBelyi :=
  fun B => by rw [toBelyi_apply, toBelyi_apply]; exact h _

/-- Degrees over `ℚ` are `[K : ℚ]` times degrees over `K`. -/
theorem deg_toBelyi (D : Divisor K F) : D.toBelyi.deg = Module.finrank ℚ K * D.deg := by
  rw [toBelyi, Belyi.CurveField.Divisor.deg, deg,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.mul_sum]
  refine Finsupp.sum_congr fun P _ => ?_
  rw [Place.deg_toBelyi]
  push_cast
  ring

/-- The Riemann–Roch spaces agree. -/
theorem L_toBelyi (D : Divisor K F) :
    Belyi.CurveField.Divisor.L D.toBelyi = D.space.restrictScalars ℚ := by
  ext x
  rw [Belyi.CurveField.Divisor.mem_L, Submodule.restrictScalars_mem]
  change _ ↔ x = 0 ∨ ∀ P, -D P ≤ P.ord x
  refine or_congr Iff.rfl ⟨fun h P => ?_, fun h B => ?_⟩
  · have := h P.toBelyi
    rwa [toBelyi_apply_toBelyi, Place.ord_toBelyi] at this
  · rw [toBelyi_apply]
    have := h (Place.ofBelyi B)
    rwa [Place.ord_ofBelyi] at this

instance finiteDimensional_space (D : Divisor K F) : FiniteDimensional K D.space := by
  have : FiniteDimensional ℚ (D.space.restrictScalars ℚ) := by
    rw [← L_toBelyi]
    infer_instance
  have : Module.Finite ℚ D.space := this
  exact Module.Finite.of_restrictScalars_finite ℚ K D.space

/-- `ℓ` over `ℚ` is `[K : ℚ]` times `ℓ` over `K`. -/
theorem ell_toBelyi (D : Divisor K F) :
    Belyi.CurveField.Divisor.ell D.toBelyi = Module.finrank ℚ K * D.ell := by
  rw [Belyi.CurveField.Divisor.ell, L_toBelyi, ell, Module.finrank_mul_finrank]
  rfl

theorem finrank_rat_pos : 0 < Module.finrank ℚ K := Module.finrank_pos

/-- **Dimension estimate** (Stichtenoth, Lemma 1.4.8): for `D ≤ E`,
`ℓ(E) ≤ ℓ(D) + (deg E - deg D)`. -/
theorem ell_le_of_le {D E : Divisor K F} (h : D ≤ E) :
    (E.ell : ℤ) ≤ D.ell + (E.deg - D.deg) := by
  have h1 := Belyi.CurveField.Divisor.ell_le_of_le (toBelyi_le_toBelyi h)
  rw [ell_toBelyi, ell_toBelyi, deg_toBelyi, deg_toBelyi] at h1
  have hd : (0 : ℤ) < Module.finrank ℚ K := by exact_mod_cast finrank_rat_pos (K := K)
  push_cast at h1
  refine le_of_mul_le_mul_left ?_ hd
  linarith

/-- The set of places where `ord_P x ≠ 0` is finite. -/
theorem finite_setOf_ord_ne_zero (x : F) : {P : Place K F | P.ord x ≠ 0}.Finite := by
  have h := Belyi.CurveField.Place.finite_setOf_ord_ne_zero (K := F) x
  refine (h.preimage (Place.toBelyi_injective (K := K)).injOn).subset fun P hP => ?_
  change P.toBelyi.ord x ≠ 0
  rwa [Place.ord_toBelyi]

/-- The principal divisor `div x = ∑_P ord_P(x) P`. -/
def principal (x : F) : Divisor K F :=
  Finsupp.ofSupportFinite (fun P => P.ord x) (finite_setOf_ord_ne_zero x)

@[simp]
theorem principal_apply (x : F) (P : Place K F) : principal x P = P.ord x := rfl

theorem principal_toBelyi (x : F) :
    (principal (K := K) x).toBelyi = Belyi.CurveField.Divisor.div x := by
  ext B
  rw [toBelyi_apply, principal_apply, Place.ord_ofBelyi, Belyi.CurveField.Divisor.div_apply]

/-- **Principal divisors have degree zero.** -/
theorem deg_principal (x : F) : (principal (K := K) x).deg = 0 := by
  have h := Belyi.CurveField.Divisor.deg_div x
  rw [← principal_toBelyi (K := K), deg_toBelyi] at h
  have hd : (Module.finrank ℚ K : ℤ) ≠ 0 := by exact_mod_cast (finrank_rat_pos (K := K)).ne'
  exact (mul_eq_zero.mp h).resolve_left hd

/-- `ℓ(D + div z) = ℓ(D)` for `z ≠ 0`. -/
theorem ell_add_principal (D : Divisor K F) {z : F} (hz : z ≠ 0) :
    (D + principal z).ell = D.ell := by
  have h := Belyi.CurveField.Divisor.ell_add_div D.toBelyi hz
  rw [← principal_toBelyi (K := K), ← toBelyi_add, ell_toBelyi, ell_toBelyi] at h
  exact Nat.eq_of_mul_eq_mul_left (finrank_rat_pos (K := K)) h

end Divisor

end SectionConjecture
