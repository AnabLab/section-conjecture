import SectionConjecture.Curves.Places
import SectionConjecture.PartI.Separate
import SectionConjecture.Ported.WeilCurves.Hurwitz.Tame

/-!
# Riemann–Hurwitz for curve function fields

The Riemann–Hurwitz formula of `WeilCurves` (ported in `SectionConjecture/Ported/WeilCurves/`,
`WeilCurves.FunctionField.riemannHurwitz`), transported to the language of
`SectionConjecture/Curves/Places.lean`: places as normalized valuations `Place K F`, their
degrees `Place.degree`, and the genus `genus K F` defined by Riemann's formula.

Let `F'/F` be a finite extension of function fields of curves over a field `K` of
characteristic zero, both with full constant field `K` (`IsCurveFunctionField`). Then
`2 g(F') - 2 = [F' : F] (2 g(F) - 2) + R` with `R ≥ 0` the degree of the ramification divisor
(`exists_two_mul_genus_sub_two_eq`). Consequences:

* `genus_le_genus`: `g(F) ≤ g(F')`. In particular a finite cover of a curve of genus at least
  two again has genus at least two (`two_le_genus_of_finite`), as used in draft Cor 9.4
  (`cor:full`): "The genus is at least two by Hurwitz."
* `finrank_eq_one_of_genus_le`: if `2 ≤ g(F')` and `g(F') ≤ g(F)`, then `F' = F`, the
  Riemann–Hurwitz step of draft Lemma 7.1 (`lem:separate`).

## The dictionary

* `isFunctionField`: a curve function field is a function field in the sense of `WeilCurves`.
* `Place.toWC`, `Place.ofWC`, `Place.equivWC`: places of `F/K` correspond to the valuation
  subrings of `WeilCurves`, compatibly with the valuations (`Place.ord_toWC`) and the degrees
  (`Place.degree_eq_deg_toWC`). The key point is that a normalized discrete valuation is determined by its
  valuation ring (`ord_eq_of_nonneg_iff`).
* `genus_eq`: the two genera agree.
-/

noncomputable section

open Module
open scoped IntermediateField

namespace SectionConjecture

/-! ### Normalized valuations are determined by their valuation rings -/

section OrdUnique

variable {F : Type*} [Field F]

/-- A map `F → ℤ` that is additive on nonzero elements, as a homomorphism on units. -/
private def unitsHom (f : F → ℤ) (hf : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y) :
    Fˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (f u)
  map_one' := by
    have h := hf (one_ne_zero (α := F)) one_ne_zero
    rw [mul_one] at h
    simp only [Units.val_one, ofAdd_eq_one]
    omega
  map_mul' u v := by
    simp only [Units.val_mul, hf u.ne_zero v.ne_zero, ofAdd_add]

/-- Two normalized valuations (maps `F → ℤ`, additive on nonzero elements and taking the
value `1`) with the same nonnegativity set agree on nonzero elements. -/
theorem ord_eq_of_nonneg_iff {f g : F → ℤ}
    (hf : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y)
    (hg : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → g (x * y) = g x + g y)
    {a b : F} (ha : a ≠ 0) (hfa : f a = 1) (hb : b ≠ 0) (hgb : g b = 1)
    (h : ∀ x : F, x ≠ 0 → (0 ≤ f x ↔ 0 ≤ g x)) {x : F} (hx : x ≠ 0) : f x = g x := by
  set φ := unitsHom f hf
  set ψ := unitsHom g hg
  have hφ (u : Fˣ) : Multiplicative.toAdd (φ u) = f u := rfl
  have hψ (u : Fˣ) : Multiplicative.toAdd (ψ u) = g u := rfl
  have h' (u : Fˣ) : 0 ≤ Multiplicative.toAdd (φ u) ↔ 0 ≤ Multiplicative.toAdd (ψ u) :=
    h u u.ne_zero
  -- `φ u = 0 ↔ ψ u = 0`
  have hzero (u : Fˣ) : Multiplicative.toAdd (φ u) = 0 → Multiplicative.toAdd (ψ u) = 0 := by
    intro hu
    have h1 := (h' u).mp hu.ge
    have h2 := (h' u⁻¹).mp (by rw [map_inv, toAdd_inv, hu, neg_zero])
    rw [map_inv, toAdd_inv] at h2
    omega
  have hzero' (u : Fˣ) : Multiplicative.toAdd (ψ u) = 0 → Multiplicative.toAdd (φ u) = 0 := by
    intro hu
    have h1 := (h' u).mpr hu.ge
    have h2 := (h' u⁻¹).mpr (by rw [map_inv, toAdd_inv, hu, neg_zero])
    rw [map_inv, toAdd_inv] at h2
    omega
  -- `ψ = (ψ α) • φ` and `φ = (φ β) • ψ`
  set α := Units.mk0 a ha
  set β := Units.mk0 b hb
  have hα : Multiplicative.toAdd (φ α) = 1 := hfa
  have hβ : Multiplicative.toAdd (ψ β) = 1 := hgb
  have key1 (u : Fˣ) :
      Multiplicative.toAdd (ψ u) = Multiplicative.toAdd (φ u) * Multiplicative.toAdd (ψ α) := by
    have := hzero (u * α ^ (-Multiplicative.toAdd (φ u)))
      (by rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul, hα]; ring)
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul] at this
    linarith
  have key2 (u : Fˣ) :
      Multiplicative.toAdd (φ u) = Multiplicative.toAdd (ψ u) * Multiplicative.toAdd (φ β) := by
    have := hzero' (u * β ^ (-Multiplicative.toAdd (ψ u)))
      (by rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul, hβ]; ring)
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul] at this
    linarith
  have hc : Multiplicative.toAdd (ψ α) = 1 := by
    have h1 := key2 α
    rw [key1 α, hα] at h1
    have hnn : 0 ≤ Multiplicative.toAdd (ψ α) := (h' α).mp (by rw [hα]; norm_num)
    have : Multiplicative.toAdd (ψ α) * Multiplicative.toAdd (φ β) = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h <;> omega
  have := key1 (Units.mk0 x hx)
  rw [hc, mul_one] at this
  exact this.symm

end OrdUnique

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- A curve function field is a function field in the sense of `WeilCurves`: it is finite over
`K(t)` for some transcendental `t`. -/
theorem IsCurveFunctionField.isFunctionField (hF : IsCurveFunctionField K F) :
    WeilCurves.FunctionField.IsFunctionField K F := by
  have hna : ¬ Algebra.IsAlgebraic K F := fun h ↦ by
    have := (trdeg_eq_zero_iff (R := K) (A := F)).mpr h
    rw [hF.trdeg_eq_one] at this
    exact one_ne_zero this
  obtain ⟨t, ht⟩ : ∃ t : F, Transcendental K t := by
    by_contra h
    push Not at h
    exact hna ⟨fun x ↦ not_not.mp (h x)⟩
  have hb : IsTranscendenceBasis K (fun _ : Unit ↦ t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by rw [hF.trdeg_eq_one]; simp)
  have halg : Algebra.IsAlgebraic K⟮t⟯ F := by
    have := hb.isAlgebraic_field
    rwa [Set.range_const] at this
  refine ⟨⟨t, ht, ?_⟩⟩
  obtain ⟨S, hS⟩ := hF.fg
  have hle : IntermediateField.adjoin K (S : Set F) ≤
      (IntermediateField.adjoin K⟮t⟯ (S : Set F)).restrictScalars K :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ _)
  have htop : IntermediateField.adjoin K⟮t⟯ (S : Set F) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ hle (hS ▸ trivial : x ∈ IntermediateField.adjoin K (S : Set F))
  have : FiniteDimensional K⟮t⟯ (IntermediateField.adjoin K⟮t⟯ (S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ (halg.isAlgebraic x).isIntegral
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

namespace Place

/-! ### Basic properties of `ord` -/

variable (P : Place K F)

theorem ord_one : P.ord 1 = 0 := by
  have h := P.ord_mul (one_ne_zero (α := F)) one_ne_zero
  rw [mul_one] at h
  omega

theorem ord_inv {x : F} (hx : x ≠ 0) : P.ord x⁻¹ = -P.ord x := by
  have h := P.ord_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ord_one] at h
  omega

theorem ord_neg (x : F) : P.ord (-x) = P.ord x := by
  have h1 : P.ord (-1) = 0 := by
    have h := P.ord_mul (neg_ne_zero.mpr (one_ne_zero (α := F)))
      (neg_ne_zero.mpr (one_ne_zero (α := F)))
    rw [neg_mul_neg, mul_one, ord_one] at h
    omega
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  rw [neg_eq_neg_one_mul, P.ord_mul (neg_ne_zero.mpr one_ne_zero) hx, h1, zero_add]

theorem exists_ord_one_ne_zero : ∃ z : F, z ≠ 0 ∧ P.ord z = 1 := by
  obtain ⟨z, hz⟩ := P.exists_ord_one
  refine ⟨z, ?_, hz⟩
  rintro rfl
  rw [P.ord_zero] at hz
  exact zero_ne_one hz

/-! ### Places as valuation subrings -/

/-- The valuation subring `O_P = {x | x = 0 ∨ ord_P x ≥ 0}` of a place. -/
def valuationSubring : ValuationSubring F where
  carrier := {x | x = 0 ∨ 0 ≤ P.ord x}
  zero_mem' := .inl rfl
  one_mem' := .inr (by rw [ord_one])
  add_mem' := by
    intro x y hx hy
    by_cases h : x + y = 0
    · exact .inl h
    refine .inr ?_
    rcases hx with rfl | hx
    · simpa using hy.resolve_left (by simpa using h)
    rcases hy with rfl | hy
    · simpa using hx
    exact (le_min hx hy).trans (P.min_ord_le h)
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | hx
    · exact .inl (zero_mul _)
    rcases hy with rfl | hy
    · exact .inl (mul_zero _)
    by_cases hx0 : x = 0
    · exact .inl (by rw [hx0, zero_mul])
    by_cases hy0 : y = 0
    · exact .inl (by rw [hy0, mul_zero])
    exact .inr (by rw [P.ord_mul hx0 hy0]; omega)
  neg_mem' := by
    intro x hx
    rcases hx with rfl | hx
    · exact .inl neg_zero
    exact .inr (by rw [ord_neg]; exact hx)
  mem_or_inv_mem' := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact .inl (.inl rfl)
    rcases le_total 0 (P.ord x) with h | h
    · exact .inl (.inr h)
    · exact .inr (.inr (by rw [P.ord_inv hx]; omega))

theorem mem_valuationSubring {x : F} : x ∈ P.valuationSubring ↔ x = 0 ∨ 0 ≤ P.ord x :=
  Iff.rfl

/-- The place of `WeilCurves` attached to a place. -/
def toWC : WeilCurves.FunctionField.Place K F :=
  ⟨P.valuationSubring, by
    obtain ⟨z, hz0, hz⟩ := P.exists_ord_one_ne_zero
    intro htop
    have : z⁻¹ ∈ P.valuationSubring := htop ▸ trivial
    rcases this with h | h
    · exact inv_ne_zero hz0 h
    · rw [P.ord_inv hz0, hz] at h
      omega,
    fun c ↦ .inr (by rw [P.ord_algebraMap])⟩

theorem toWC_val : (P.toWC).1 = P.valuationSubring := rfl

variable [PerfectField K] [WeilCurves.FunctionField.IsFunctionField K F]

/-- The valuation of `WeilCurves` at `P.toWC` is `P.ord`. -/
@[simp]
theorem ord_toWC (x : F) : (P.toWC).ord x = P.ord x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [WeilCurves.FunctionField.Place.ord_zero, P.ord_zero]
  obtain ⟨a, ha⟩ := (P.toWC).exists_ord_eq_one
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [WeilCurves.FunctionField.Place.ord_zero] at ha
    exact zero_ne_one ha
  obtain ⟨b, hb0, hb⟩ := P.exists_ord_one_ne_zero
  refine ord_eq_of_nonneg_iff (fun hx hy ↦ (P.toWC).ord_mul hx hy) P.ord_mul ha0 ha hb0 hb
    (fun y hy ↦ ?_) hx
  have h1 := (P.toWC).mem_iff_ord_nonneg (f := y)
  have h2 : y ∈ (P.toWC).1 ↔ y = 0 ∨ 0 ≤ P.ord y := Iff.rfl
  rw [h2, or_iff_right hy, or_iff_right hy] at h1
  exact h1.symm

/-- The place attached to a place of `WeilCurves`: its normalized valuation. -/
def ofWC (Q : WeilCurves.FunctionField.Place K F) : Place K F where
  ord := Q.ord
  ord_zero := Q.ord_zero
  ord_mul hx hy := Q.ord_mul hx hy
  min_ord_le h := Q.min_le_ord_add h
  ord_algebraMap a := Q.ord_algebraMap_base a
  exists_ord_one := Q.exists_ord_eq_one

@[simp]
theorem ord_ofWC (Q : WeilCurves.FunctionField.Place K F) (x : F) : (ofWC Q).ord x = Q.ord x :=
  rfl

theorem toWC_ofWC (Q : WeilCurves.FunctionField.Place K F) : (ofWC Q).toWC = Q := by
  apply WeilCurves.FunctionField.Place.ext
  ext x
  exact Q.mem_iff_ord_nonneg.symm

theorem ofWC_toWC : ofWC P.toWC = P := by
  ext x
  exact P.ord_toWC x

variable (K F) in
/-- Places of `F/K` are the places of `WeilCurves`. -/
def equivWC : Place K F ≃ WeilCurves.FunctionField.Place K F where
  toFun := toWC
  invFun := ofWC
  left_inv P := ofWC_toWC P
  right_inv := toWC_ofWC

@[simp]
theorem equivWC_apply : equivWC K F P = P.toWC := rfl

/-- The residue map `O_P → κ(P)`, as a `K`-linear map on `P.intSubmodule`. -/
private def residueLinearMap : P.intSubmodule →ₗ[K] (P.toWC).ResidueField where
  toFun x := (P.toWC).residue ⟨x.1, x.2⟩
  map_add' x y := map_add (P.toWC).residue ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def,
      WeilCurves.FunctionField.Place.algebraMap_residueField, ← map_mul]
    congr 1
    ext
    simp [Algebra.smul_def]

/-- The degree of a place is the degree of the corresponding place of `WeilCurves`. -/
theorem degree_eq_deg_toWC : P.degree = (P.toWC).deg := by
  have hsurj : Function.Surjective (residueLinearMap P) := by
    intro r
    obtain ⟨a, rfl⟩ := (P.toWC).residue_surjective r
    exact ⟨⟨a.1, a.2⟩, rfl⟩
  have hker : LinearMap.ker (residueLinearMap P) =
      P.maxSubmodule.comap P.intSubmodule.subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    change (P.toWC).residue ⟨x.1, x.2⟩ = 0 ↔ x.1 = 0 ∨ 0 < P.ord x.1
    rw [WeilCurves.FunctionField.Place.residue_eq_zero_iff]
    rcases eq_or_ne x.1 0 with h | h
    · simp only [h, true_or, iff_true]
      convert (IsLocalRing.maximalIdeal (P.toWC).1).zero_mem
    · rw [← (P.toWC).ord_pos_iff_mem_maximalIdeal (a := ⟨x.1, x.2⟩) h, ord_toWC,
        or_iff_right h]
  unfold degree
  rw [← hker]
  exact ((residueLinearMap P).quotKerEquivOfSurjective hsurj).finrank_eq

end Place

/-! ### Divisors and the genus -/

namespace Divisor

variable [PerfectField K] [WeilCurves.FunctionField.IsFunctionField K F]

/-- A divisor of `F/K` as a divisor of `WeilCurves`. -/
def toWC (D : Divisor K F) : WeilCurves.FunctionField.Divisor K F :=
  Finsupp.equivMapDomain (Place.equivWC K F) D

theorem toWC_apply (D : Divisor K F) (P : Place K F) : D.toWC P.toWC = D P := by
  rw [toWC, Finsupp.equivMapDomain_apply]
  exact congrArg D (Place.ofWC_toWC P)

theorem toWC_surjective : Function.Surjective (toWC (K := K) (F := F)) := fun A ↦
  ⟨Finsupp.equivMapDomain (Place.equivWC K F).symm A, by
    ext Q
    rw [toWC, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_symm_apply,
      Equiv.apply_symm_apply]⟩

theorem deg_toWC (D : Divisor K F) : (D.toWC).deg = D.deg := by
  rw [toWC, Finsupp.equivMapDomain_eq_mapDomain, WeilCurves.FunctionField.Divisor.deg,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), deg]
  refine Finsupp.sum_congr fun P _ ↦ ?_
  rw [Place.equivWC_apply, ← Place.degree_eq_deg_toWC]

theorem L_toWC (D : Divisor K F) : WeilCurves.FunctionField.Divisor.L D.toWC = D.space := by
  ext x
  rw [WeilCurves.FunctionField.Divisor.mem_L]
  change _ ↔ x = 0 ∨ ∀ P : Place K F, -D P ≤ P.ord x
  refine or_congr Iff.rfl ⟨fun h P ↦ ?_, fun h Q ↦ ?_⟩
  · simpa [toWC_apply] using h P.toWC
  · obtain ⟨P, rfl⟩ := (Place.equivWC K F).surjective Q
    simpa [toWC_apply] using h P

theorem ell_toWC (D : Divisor K F) : WeilCurves.FunctionField.Divisor.ell D.toWC = D.ell := by
  rw [WeilCurves.FunctionField.Divisor.ell, L_toWC, ell]

end Divisor

variable [PerfectField K]

/-- The genus of a curve function field is the genus of `WeilCurves`. -/
theorem genus_eq (hF : IsCurveFunctionField K F) :
    haveI := hF.isFunctionField
    (genus K F : ℤ) = WeilCurves.FunctionField.genus K F := by
  have := hF.isFunctionField
  set c := WeilCurves.FunctionField.Divisor.riemannConst K F
  -- `ℓ(0) = 1`, since `K` is algebraically closed in `F`
  have hell0 : WeilCurves.FunctionField.Divisor.ell (0 : WeilCurves.FunctionField.Divisor K F) =
      1 := by
    rw [WeilCurves.FunctionField.Divisor.ell_zero]
    have : integralClosure K F = ⊥ := by
      refine eq_bot_iff.mpr fun x hx ↦ ?_
      obtain ⟨a, rfl⟩ := hF.algClosed x (IsIntegral.isAlgebraic hx)
      exact Subalgebra.algebraMap_mem _ a
    rw [this, Subalgebra.finrank_bot]
  have hc : 0 ≤ c + 1 := by
    have := WeilCurves.FunctionField.Divisor.deg_sub_ell_le_riemannConst
      (0 : WeilCurves.FunctionField.Divisor K F)
    rw [hell0, WeilCurves.FunctionField.Divisor.deg_zero] at this
    omega
  have hle (D : Divisor K F) : D.deg + 1 - D.ell ≤ c + 1 := by
    have := WeilCurves.FunctionField.Divisor.deg_sub_ell_le_riemannConst D.toWC
    rw [Divisor.deg_toWC, Divisor.ell_toWC] at this
    omega
  obtain ⟨A, hA⟩ := WeilCurves.FunctionField.Divisor.exists_deg_sub_ell_eq_riemannConst (k := K)
    (K := F)
  obtain ⟨D, rfl⟩ := Divisor.toWC_surjective A
  rw [Divisor.deg_toWC, Divisor.ell_toWC] at hA
  have hg : genus K F = (c + 1).toNat := by
    refine le_antisymm (ciSup_le fun D ↦ Int.toNat_le_toNat (hle D)) ?_
    have hbdd : BddAbove (Set.range fun D : Divisor K F ↦ (D.deg + 1 - (D.ell : ℤ)).toNat) :=
      ⟨(c + 1).toNat, by rintro _ ⟨D, rfl⟩; exact Int.toNat_le_toNat (hle D)⟩
    refine le_trans (le_of_eq ?_) (le_ciSup hbdd D)
    congr 1
    omega
  rw [hg, Int.toNat_of_nonneg hc]
  rfl

/-! ### Riemann–Hurwitz -/

variable {F' : Type} [Field F'] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F']

/-- **Riemann–Hurwitz.** Let `F'/F` be a finite extension of curve function fields over a field
`K` of characteristic zero. Then `2 g(F') - 2 = [F' : F] (2 g(F) - 2) + R` for some `R ≥ 0`.
Here `R` is the degree of the ramification divisor `∑_Q (e_Q - 1) Q`
(`WeilCurves.FunctionField.riemannHurwitz`, `WeilCurves.FunctionField.riemannHurwitz_charZero`;
Stichtenoth, *Algebraic Function Fields and Codes*, Thm. 3.4.13). -/
theorem exists_two_mul_genus_sub_two_eq [CharZero K] (hF : IsCurveFunctionField K F)
    (hF' : IsCurveFunctionField K F') :
    ∃ R : ℤ, 0 ≤ R ∧
      2 * (genus K F' : ℤ) - 2 = finrank F F' * (2 * (genus K F : ℤ) - 2) + R := by
  have := hF.isFunctionField
  have := hF'.isFunctionField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  refine ⟨_, WeilCurves.FunctionField.Divisor.deg_nonneg
    (WeilCurves.FunctionField.different_nonneg (k := K) (K := F) (L := F')), ?_⟩
  rw [genus_eq hF, genus_eq hF']
  exact WeilCurves.FunctionField.riemannHurwitz

/-- The genus does not decrease in finite extensions of curve function fields. -/
theorem genus_le_genus [CharZero K] (hF : IsCurveFunctionField K F)
    (hF' : IsCurveFunctionField K F') : genus K F ≤ genus K F' := by
  obtain ⟨R, hR, h⟩ := exists_two_mul_genus_sub_two_eq hF hF'
  rcases Nat.eq_zero_or_pos (genus K F) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  have hn : (1 : ℤ) ≤ finrank F F' := by exact_mod_cast Module.finrank_pos
  have hg : (1 : ℤ) ≤ genus K F := by exact_mod_cast hpos
  have : (genus K F : ℤ) ≤ genus K F' := by nlinarith
  exact_mod_cast this

/-- A finite extension of a curve function field of genus at least two has genus at least two.
This is the step "The genus is at least two by Hurwitz" in the proof of draft Cor 9.4
(`cor:full`). -/
theorem two_le_genus_of_finite [CharZero K] (hF : IsCurveFunctionField K F)
    (hF' : IsCurveFunctionField K F') (hg : 2 ≤ genus K F) : 2 ≤ genus K F' :=
  hg.trans (genus_le_genus hF hF')

/-- **The Riemann–Hurwitz step of draft Lemma 7.1** (`lem:separate`). If `F'/F` is a finite
extension of curve function fields with `2 ≤ g(F')` and `g(F') ≤ g(F)`, then `F' = F`. -/
theorem finrank_eq_one_of_genus_le [CharZero K] (hF : IsCurveFunctionField K F)
    (hF' : IsCurveFunctionField K F') (hg : 2 ≤ genus K F') (hle : genus K F' ≤ genus K F) :
    finrank F F' = 1 := by
  obtain ⟨R, hR, h⟩ := exists_two_mul_genus_sub_two_eq hF hF'
  exact PartI.eq_one_of_hurwitz h hR Module.finrank_pos hg hle

end SectionConjecture
