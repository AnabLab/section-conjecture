import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90

/-!
# Kummer theory on the subgroups of a Galois group fixing an intermediate field

Let `Ω/k` be a Galois extension with `Ω` algebraically closed, `L` an intermediate field and
`m ≠ 0` such that `L` contains the `m`-th roots of unity of `Ω`. For `a ∈ Lˣ` and any `α ∈ Ω` with
`α ^ m = a`, the map `σ ↦ σ α / α` on the subgroup of `Gal(Ω/k)` fixing `L` is a homomorphism to
the `m`-th roots of unity which does not depend on `α` (`kummerChar`, `coe_kummerChar_apply`).

* `kummerHom`: `a ↦ kummerChar a` is a homomorphism `Lˣ →* (L.fixingSubgroup →* Ωˣ)`;
* `kummerChar_eq_one_iff`: its kernel is `(Lˣ)^m`;
* `isOpen_ker_kummerChar`: each `kummerChar a` has open kernel;
* `exists_kummerChar_eq`: every homomorphism `L.fixingSubgroup →* Ωˣ` with open kernel and values
  in the `m`-th roots of unity is some `kummerChar a`. This is Hilbert 90 at a finite layer
  (`TauCeti.isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints`);
* `coe_kummerChar_conj`: compatibility with conjugation by an element of `Gal(Ω/k)` that maps `L`
  into itself.

The characters live on the subgroup `L.fixingSubgroup` of `Gal(Ω/k)`, rather than on `Gal(Ω/L)`,
so that this applies directly to subgroups of `Gal(Ω F/F)` cut out by intermediate fields, such as
`Standard.GeometricTower.geomPreimage` and its fixed fields.
-/

noncomputable section

namespace SectionConjecture.Standard.KummerFixing

open IntermediateField

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {L : IntermediateField k Ω} {m : ℕ}

section Ratio

/-- `σ α / α` is an `m`-th root of unity when `σ` fixes `L` and `α ^ m ∈ L`. -/
theorem div_pow_eq_one {σ : Ω ≃ₐ[k] Ω} (hσ : σ ∈ L.fixingSubgroup) {α : Ω} (hα0 : α ≠ 0)
    (hαL : α ^ m ∈ L) : (σ α / α) ^ m = 1 := by
  rw [div_pow, ← map_pow, (mem_fixingSubgroup_iff _ _).mp hσ _ hαL, div_self (pow_ne_zero _ hα0)]

/-- Conjugation by `γ ∈ Gal(Ω/k)` mapping `L` into itself preserves the subgroup fixing `L`. -/
theorem conj_mem_fixingSubgroup {γ : Ω ≃ₐ[k] Ω} (hγ : ∀ x ∈ L, γ x ∈ L) {σ : Ω ≃ₐ[k] Ω}
    (hσ : σ ∈ L.fixingSubgroup) : γ⁻¹ * σ * γ ∈ L.fixingSubgroup :=
  (mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_fixingSubgroup_iff _ _).mp hσ _ (hγ x hx),
      AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

variable (hμ : ∀ ζ : Ω, ζ ^ m = 1 → ζ ∈ L)
include hμ

/-- `σ ↦ σ α / α` is multiplicative on the subgroup fixing `L`, when `α ^ m ∈ L` and `L` contains
the `m`-th roots of unity. -/
theorem mul_apply_div {σ τ : Ω ≃ₐ[k] Ω} (hσ : σ ∈ L.fixingSubgroup) (hτ : τ ∈ L.fixingSubgroup)
    {α : Ω} (hα0 : α ≠ 0) (hαL : α ^ m ∈ L) :
    (σ * τ) α / α = σ α / α * (τ α / α) := by
  have hζ : τ α / α ∈ L := hμ _ (div_pow_eq_one hτ hα0 hαL)
  have h1 : τ α = τ α / α * α := (div_mul_cancel₀ _ hα0).symm
  rw [AlgEquiv.mul_apply, h1, map_mul, (mem_fixingSubgroup_iff _ _).mp hσ _ hζ, ← h1]
  field_simp

/-- `σ α / α` depends only on `α ^ m`, when `L` contains the `m`-th roots of unity. -/
theorem apply_div_eq_of_pow_eq (hm : m ≠ 0) {σ : Ω ≃ₐ[k] Ω} (hσ : σ ∈ L.fixingSubgroup)
    {α β : Ω} (hα0 : α ≠ 0) (hβ : β ^ m = α ^ m) : σ β / β = σ α / α := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hβ
    exact pow_ne_zero m hα0 hβ.symm
  have hζ : β / α ∈ L := hμ _ (by rw [div_pow, hβ, div_self (pow_ne_zero _ hα0)])
  have h1 : β = β / α * α := (div_mul_cancel₀ _ hα0).symm
  rw [h1, map_mul, (mem_fixingSubgroup_iff _ _).mp hσ _ hζ]
  field_simp

end Ratio

variable [IsAlgClosed Ω]

/-- A chosen `m`-th root of `x` in the algebraically closed field `Ω`. -/
def root (hm : m ≠ 0) (x : Ω) : Ω :=
  (IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero hm)).choose

/-- `root hm x` is an `m`-th root of `x`. -/
theorem root_pow (hm : m ≠ 0) (x : Ω) : root hm x ^ m = x :=
  (IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero hm)).choose_spec

/-- The chosen `m`-th root of a nonzero element is nonzero. -/
theorem root_ne_zero (hm : m ≠ 0) {x : Ω} (hx : x ≠ 0) : root hm x ≠ 0 := by
  intro h
  apply hx
  rw [← root_pow hm x, h, zero_pow hm]

variable (L) (hm : m ≠ 0) (hμ : ∀ ζ : Ω, ζ ^ m = 1 → ζ ∈ L)

/-- **The Kummer character** of `a ∈ Lˣ`: `σ ↦ σ α / α` on the subgroup of `Gal(Ω/k)` fixing `L`,
for the chosen `m`-th root `α = root hm a`. Every other `m`-th root of `a` gives the same character
(`coe_kummerChar_apply`). -/
def kummerChar (a : Lˣ) : L.fixingSubgroup →* Ωˣ where
  toFun σ := Units.mk0 ((σ : Ω ≃ₐ[k] Ω) (root hm ((a : L) : Ω)) / root hm ((a : L) : Ω))
    (div_ne_zero ((map_ne_zero _).mpr (root_ne_zero hm (by simp)))
      (root_ne_zero hm (by simp)))
  map_one' := Units.ext (by
    simp [div_self (root_ne_zero hm (x := ((a : L) : Ω)) (by simp))])
  map_mul' σ τ := Units.ext (by
    simp only [Subgroup.coe_mul, Units.val_mk0, Units.val_mul]
    refine mul_apply_div hμ σ.2 τ.2 (root_ne_zero hm (by simp)) ?_
    rw [root_pow]
    exact (a : L).2)

variable {L hm hμ}

/-- The Kummer character is `σ ↦ σ α / α` for **every** `m`-th root `α` of `a`. -/
theorem coe_kummerChar_apply (a : Lˣ) (σ : L.fixingSubgroup) {α : Ω}
    (hα : α ^ m = ((a : L) : Ω)) :
    (kummerChar L hm hμ a σ : Ω) = (σ : Ω ≃ₐ[k] Ω) α / α :=
  (apply_div_eq_of_pow_eq hμ hm σ.2 (root_ne_zero hm (by simp))
    (by rw [hα, root_pow])).symm

/-- The values of a Kummer character are `m`-th roots of unity. -/
theorem kummerChar_pow_eq_one (a : Lˣ) (σ : L.fixingSubgroup) : kummerChar L hm hμ a σ ^ m = 1 :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val, coe_kummerChar_apply a σ (root_pow hm _), Units.val_one]
    refine div_pow_eq_one σ.2 (root_ne_zero hm (by simp)) ?_
    rw [root_pow]
    exact (a : L).2)

variable (L hm hμ)

/-- **The Kummer homomorphism** `a ↦ kummerChar a`, from `Lˣ` to the characters of the subgroup of
`Gal(Ω/k)` fixing `L`. -/
def kummerHom : Lˣ →* (L.fixingSubgroup →* Ωˣ) where
  toFun := kummerChar L hm hμ
  map_one' := MonoidHom.ext fun σ ↦ Units.ext (by
    rw [coe_kummerChar_apply 1 σ (α := 1) (by simp)]
    simp)
  map_mul' a b := MonoidHom.ext fun σ ↦ Units.ext (by
    have ha := root_pow hm ((a : L) : Ω)
    have hb := root_pow hm ((b : L) : Ω)
    rw [MonoidHom.mul_apply, Units.val_mul,
      coe_kummerChar_apply (a * b) σ (α := root hm ((a : L) : Ω) * root hm ((b : L) : Ω))
        (by rw [mul_pow, ha, hb]; simp),
      coe_kummerChar_apply a σ ha, coe_kummerChar_apply b σ hb, map_mul]
    have := root_ne_zero hm (x := ((a : L) : Ω)) (by simp)
    have := root_ne_zero hm (x := ((b : L) : Ω)) (by simp)
    field_simp)

/-- `kummerHom` sends `a` to its Kummer character. -/
@[simp]
theorem kummerHom_apply (a : Lˣ) : kummerHom L hm hμ a = kummerChar L hm hμ a :=
  rfl

variable {L hm hμ}

/-- **The kernel of the Kummer homomorphism is `(Lˣ)^m`.** -/
theorem kummerChar_eq_one_iff [IsGalois k Ω] (a : Lˣ) :
    kummerChar L hm hμ a = 1 ↔ ∃ b : Lˣ, b ^ m = a := by
  constructor
  · intro h
    set α := root hm ((a : L) : Ω)
    have hα0 : α ≠ 0 := root_ne_zero hm (by simp)
    have hαL : α ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L]
      intro σ
      have hσ := congrArg (fun u : Ωˣ ↦ (u : Ω)) (DFunLike.congr_fun h σ)
      simp only [MonoidHom.one_apply, Units.val_one] at hσ
      rw [coe_kummerChar_apply a σ (root_pow hm _)] at hσ
      exact (div_eq_one_iff_eq hα0).mp hσ
    refine ⟨Units.mk0 ⟨α, hαL⟩ fun h0 ↦ hα0 (congrArg Subtype.val h0), Units.ext ?_⟩
    exact Subtype.ext (by simpa using root_pow hm ((a : L) : Ω))
  · rintro ⟨b, rfl⟩
    refine MonoidHom.ext fun σ ↦ Units.ext ?_
    rw [coe_kummerChar_apply (b ^ m) σ (α := ((b : L) : Ω)) (by simp),
      (mem_fixingSubgroup_iff _ _).mp σ.2 _ (b : L).2, MonoidHom.one_apply, Units.val_one,
      div_self (by simp)]

/-- **A Kummer character has open kernel** for the Krull topology: it kills the elements fixing
`L(α)`, and `L(α)/L` is finite. -/
theorem isOpen_ker_kummerChar [Algebra.IsIntegral k Ω] (a : Lˣ) :
    IsOpen ((kummerChar L hm hμ a).ker : Set L.fixingSubgroup) := by
  set α := root hm ((a : L) : Ω)
  have : FiniteDimensional k k⟮α⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  refine Subgroup.isOpen_mono (H₁ := k⟮α⟯.fixingSubgroup.comap L.fixingSubgroup.subtype)
    (fun σ hσ ↦ ?_) ((fixingSubgroup_isOpen k⟮α⟯).preimage continuous_subtype_val)
  have hfix : (σ : Ω ≃ₐ[k] Ω) α = α :=
    (mem_fixingSubgroup_iff _ _).mp hσ α (mem_adjoin_simple_self k α)
  refine (MonoidHom.mem_ker).mpr (Units.ext ?_)
  rw [coe_kummerChar_apply a σ (root_pow hm _), hfix, Units.val_one,
    div_self (root_ne_zero hm (by simp))]

/-- **Every character with open kernel and values in the `m`-th roots of unity is a Kummer
character.** Transported to `Gal(Ω/L)`, such a character `χ` factors through a finite quotient
and is a `1`-cocycle with values in the units of the corresponding finite layer, since its values
lie in `L`. By Hilbert 90 (`TauCeti.isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints`) it is
`σ ↦ σ β / β` for some `β ∈ Ωˣ`, and then `a = β ^ m` lies in `L`. -/
theorem exists_kummerChar_eq [IsGalois k Ω] (χ : L.fixingSubgroup →* Ωˣ)
    (hχ : IsOpen (χ.ker : Set L.fixingSubgroup)) (hχm : ∀ σ, χ σ ^ m = 1) :
    ∃ a : Lˣ, kummerChar L hm hμ a = χ := by
  classical
  let e := fixingSubgroupEquiv L
  let χ' : Gal(Ω/L) →* Ωˣ := χ.comp e.symm.toMonoidHom
  -- `χ'` has open kernel for the Krull topology of `Gal(Ω/L)`: the kernel of `χ` contains the
  -- elements fixing `L` and a finite extension `k(t)` of `k`, and these are the elements of
  -- `Gal(Ω/L)` fixing the finite extension `L(t)` of `L`.
  have hopen : IsOpen (χ'.ker : Set Gal(Ω/L)) := by
    obtain ⟨O, hO, hOχ⟩ := isOpen_induced_iff.mp hχ
    have h1 : O ∈ nhds (1 : Gal(Ω/k)) := by
      refine hO.mem_nhds ?_
      have h := (one_mem χ.ker : (1 : L.fixingSubgroup) ∈ χ.ker)
      rw [← SetLike.mem_coe, ← hOχ] at h
      exact h
    obtain ⟨E, hE, hEO⟩ := (krullTopology_mem_nhds_one_iff k Ω O).mp h1
    have hfg : Algebra.EssFiniteType k E := inferInstance
    rw [essFiniteType_iff, fg_def] at hfg
    obtain ⟨t, ht, rfl⟩ := hfg
    have := ht.to_subtype
    have hM : FiniteDimensional L (adjoin L t) :=
      finiteDimensional_adjoin fun y _ ↦ (Algebra.IsIntegral.isIntegral (R := k) y).tower_top
    refine Subgroup.isOpen_mono (H₁ := (adjoin L t).fixingSubgroup) (fun τ hτ ↦ ?_)
      (fixingSubgroup_isOpen (adjoin L t))
    have hfix : ∀ y ∈ t, ((e.symm τ : L.fixingSubgroup) : Ω ≃ₐ[k] Ω) y = y := fun y hy ↦
      (mem_fixingSubgroup_iff _ _).mp hτ y (subset_adjoin L t hy)
    have hmem : ((e.symm τ : L.fixingSubgroup) : Ω ≃ₐ[k] Ω) ∈ O := by
      refine hEO ((le_iff_le (K := adjoin k t)
        (H := _root_.fixingSubgroup Gal(Ω/k) t)).mp ?_ fun y ↦ hfix y y.2)
      exact adjoin_le_iff.mpr fun y hy ↦ (mem_fixedField_iff _ y).mpr fun f hf ↦ hf ⟨y, hy⟩
    have h2 : e.symm τ ∈ χ.ker := by
      rw [← SetLike.mem_coe, ← hOχ]
      exact hmem
    exact h2
  let U : OpenNormalSubgroup Gal(Ω/L) := { χ'.ker with isOpen' := hopen }
  -- The values of `χ'` lie in `L`, so `Gal(Ω/L)` fixes them.
  have hinv : ∀ (g g' : Gal(Ω/L)), g' • Additive.ofMul (χ' g) = Additive.ofMul (χ' g) := by
    intro g g'
    have hL : ((χ' g : Ωˣ) : Ω) ∈ L :=
      hμ _ (by rw [← Units.val_pow_eq_pow_val]; exact congrArg Units.val (hχm (e.symm g)))
    refine Additive.toMul.injective (Units.ext ?_)
    exact g'.commutes ⟨_, hL⟩
  let χq : Gal(Ω/L) ⧸ U.toSubgroup →* Ωˣ := QuotientGroup.lift U.toSubgroup χ' le_rfl
  have hfixq : ∀ (q : Gal(Ω/L) ⧸ U.toSubgroup) (g' : Gal(Ω/L)),
      g' • Additive.ofMul (χq q) = Additive.ofMul (χq q) := by
    intro q g'
    induction q using QuotientGroup.induction_on with
    | H g => exact hinv g g'
  let f : Gal(Ω/L) ⧸ U.toSubgroup → FixedPoints.addSubgroup U.toSubgroup (Additive Ωˣ) :=
    fun q ↦ ⟨Additive.ofMul (χq q), fun u ↦ hfixq q u⟩
  have hf : groupCohomology.IsCocycle₁ f := by
    intro q₁ q₂
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      refine Subtype.ext ?_
      change Additive.ofMul (χq (_ * q₂)) = g₁ • Additive.ofMul (χq q₂) + Additive.ofMul (χq _)
      rw [hfixq, map_mul, ofMul_mul, add_comm]
  obtain ⟨x, hx⟩ := TauCeti.isCoboundary₁_of_isCocycle₁_of_quotient_to_fixedPoints U hf
  set β : Ωˣ := (x : Additive Ωˣ).toMul
  -- `σ β / β = χ σ` for every `σ` fixing `L`.
  have hβ : ∀ σ : L.fixingSubgroup, (σ : Ω ≃ₐ[k] Ω) (β : Ω) / β = χ σ := by
    intro σ
    have h := congrArg (fun y : FixedPoints.addSubgroup U.toSubgroup (Additive Ωˣ) ↦
      (((y : Additive Ωˣ).toMul : Ωˣ) : Ω)) (hx (QuotientGroup.mk (e σ)))
    change (((e σ • (x : Additive Ωˣ) - (x : Additive Ωˣ)).toMul : Ωˣ) : Ω) =
      ((χq (QuotientGroup.mk (e σ)) : Ωˣ) : Ω) at h
    rw [toMul_sub, Units.val_div_eq_div_val] at h
    change ((e σ • β : Ωˣ) : Ω) / β = χ (e.symm (e σ)) at h
    rw [MulEquiv.symm_apply_apply] at h
    exact h
  have hβL : (β : Ω) ^ m ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    intro σ
    have h := hβ σ
    rw [div_eq_iff β.ne_zero] at h
    change (σ : Ω ≃ₐ[k] Ω) ((β : Ω) ^ m) = (β : Ω) ^ m
    rw [map_pow, h, mul_pow, ← Units.val_pow_eq_pow_val, hχm, Units.val_one, one_mul]
  refine ⟨Units.mk0 ⟨(β : Ω) ^ m, hβL⟩ fun h0 ↦ pow_ne_zero m β.ne_zero
    (congrArg Subtype.val h0), MonoidHom.ext fun σ ↦ Units.ext ?_⟩
  rw [coe_kummerChar_apply _ σ (α := (β : Ω)) rfl, hβ]

/-- **Kummer characters under conjugation.** For `γ ∈ Gal(Ω/k)` mapping `L` into itself and
`b = γ a`, the Kummer character of `b` at `σ` is `γ` applied to the Kummer character of `a` at
`γ⁻¹ σ γ`. -/
theorem coe_kummerChar_conj (γ : Ω ≃ₐ[k] Ω) (hγ : ∀ x ∈ L, γ x ∈ L) (a b : Lˣ)
    (hab : ((b : L) : Ω) = γ ((a : L) : Ω)) (σ : L.fixingSubgroup) :
    (kummerChar L hm hμ b σ : Ω) =
      γ (kummerChar L hm hμ a ⟨γ⁻¹ * σ * γ, conj_mem_fixingSubgroup hγ σ.2⟩ : Ω) := by
  rw [coe_kummerChar_apply b σ (α := γ (root hm ((a : L) : Ω)))
      (by rw [← map_pow, root_pow, hab]),
    coe_kummerChar_apply a _ (root_pow hm _), map_div₀]
  simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

/-- **Kummer characters under restriction** to the subgroup fixing a larger intermediate field
`L'`: the Kummer character of `a ∈ Lˣ`, read in `L'`, is the restriction of that over `L`. -/
theorem coe_kummerChar_of_le {L' : IntermediateField k Ω} (hLL' : L ≤ L')
    (hμ' : ∀ ζ : Ω, ζ ^ m = 1 → ζ ∈ L') (a : Lˣ) (a' : L'ˣ)
    (haa' : ((a' : L') : Ω) = ((a : L) : Ω)) (σ : L'.fixingSubgroup) :
    (kummerChar L' hm hμ' a' σ : Ω) =
      kummerChar L hm hμ a ⟨σ, fixingSubgroup_antitone hLL' σ.2⟩ := by
  rw [coe_kummerChar_apply a' σ (α := root hm ((a : L) : Ω)) (by rw [root_pow, haa']),
    coe_kummerChar_apply a _ (root_pow hm _)]

end SectionConjecture.Standard.KummerFixing
