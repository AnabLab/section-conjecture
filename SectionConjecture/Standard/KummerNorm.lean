import SectionConjecture.Standard.KummerFixing
import TauCeti.GroupTheory.Transfer

/-!
# Kummer characters of norms

Let `Ω` be an algebraically closed field over `k`, `L ≤ E` intermediate
fields of `Ω/k` with `μ_m ⊆ L`, and `a ∈ Eˣ`. For a transversal `f` of `Gal(Ω/E)` in `Gal(Ω/L)`,
the element `b = ∏ᵢ fᵢ(a)` (the norm `N_{E/L}(a)` when `E/L` is finite) has as Kummer character on
`Gal(Ω/L)` the transfer of the Kummer character of `a` on `Gal(Ω/E)`:
`κ_b = κ_a ∘ Ver`. This is the Kummer-theoretic form of "corestriction is the norm"
(J.-P. Serre, *Local fields*, GTM 67, Springer, 1979, Chapter XIV, §1; J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, Proposition 1.5.9).

TauCeti has the cohomological form, `TauCeti.kummerCor_kummerMap`, for the absolute Galois group
of the base field; here the groups are the fixing subgroups of `Gal(Ω/k)` and the statement is
about the group-theoretic transfer `MonoidHom.transfer`, computed by
`MonoidHom.transfer_eq_prod_of_bijective`.

## Main results

* `KummerFixing.kummerChar_eq_transfer`: `κ_b(σ) = Ver(κ_a)(σ)` for `b = ∏ᵢ fᵢ(a)`.
* `KummerFixing.coe_norm_eq_prod`: `N_{E/L}(x) = ∏ᵢ fᵢ(x)` for a transversal `f`.
* `KummerFixing.kummerChar_norm_eq_transfer`: `κ_{N_{E/L}(a)} = Ver(κ_a)`.
-/

noncomputable section

namespace SectionConjecture.Standard.KummerFixing

open scoped Pointwise

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {m : ℕ} (hm : m ≠ 0)
  {L E : IntermediateField k Ω} (hLE : L ≤ E) (hμ : ∀ ζ : Ω, ζ ^ m = 1 → ζ ∈ L)

variable (L E) in
/-- `Gal(Ω/E)` as a subgroup of `Gal(Ω/L)`. -/
abbrev fixingSubgroupOf : Subgroup L.fixingSubgroup :=
  E.fixingSubgroup.subgroupOf L.fixingSubgroup

/-- The Kummer character of `a ∈ Eˣ`, on `Gal(Ω/E)` as a subgroup of `Gal(Ω/L)`. -/
def kummerCharOf (a : Eˣ) : fixingSubgroupOf L E →* Ωˣ :=
  (kummerChar E hm (fun ζ hζ ↦ hLE (hμ ζ hζ)) a).comp
    (Subgroup.subgroupOfEquivOfLe (IntermediateField.fixingSubgroup_le hLE)).toMonoidHom

omit [IsAlgClosed Ω] in
include hμ in
/-- An element of `Gal(Ω/L)` fixes the roots of unity of order `m`. -/
theorem apply_eq_of_pow_eq_one (σ : L.fixingSubgroup) {ζ : Ω} (hζ : ζ ^ m = 1) :
    (σ : Ω ≃ₐ[k] Ω) ζ = ζ :=
  σ.2 ⟨ζ, hμ ζ hζ⟩

/-- **The Kummer character of a norm is the transfer** (Serre, *Local fields*, XIV §1): if
`i ↦ fᵢ Gal(Ω/E)` is a bijection onto `Gal(Ω/L) ⧸ Gal(Ω/E)` and `b = ∏ᵢ fᵢ(a)`, then
`κ_b(σ) = Ver(κ_a)(σ)` for every `σ ∈ Gal(Ω/L)`. With `α^m = a`, `β = ∏ᵢ fᵢ(α)` is an `m`-th root
of `b`, and `σ fᵢ = f_{π i} hᵢ` with `hᵢ ∈ Gal(Ω/E)` gives `σ β = ∏ᵢ κ_a(hᵢ) · β`. -/
theorem kummerChar_eq_transfer [(fixingSubgroupOf L E).FiniteIndex] {ι : Type*} [Fintype ι]
    (f : ι → L.fixingSubgroup)
    (hf : Function.Bijective fun i ↦ (f i : L.fixingSubgroup ⧸ fixingSubgroupOf L E))
    (a : Eˣ) (b : Lˣ) (hb : ((b : L) : Ω) = ∏ i, (f i : Ω ≃ₐ[k] Ω) ((a : E) : Ω))
    (σ : L.fixingSubgroup) :
    kummerChar L hm hμ b σ = (kummerCharOf hm hLE hμ a).transfer σ := by
  classical
  -- The permutation `π` of the cosets induced by `σ`.
  let e := Equiv.ofBijective _ hf
  let π : ι → ι := fun i ↦ e.symm ((σ * f i : L.fixingSubgroup) : L.fixingSubgroup ⧸ fixingSubgroupOf L E)
  have hπ (i : ι) : ((f (π i) : L.fixingSubgroup) : L.fixingSubgroup ⧸ fixingSubgroupOf L E) = ((σ * f i : L.fixingSubgroup) : L.fixingSubgroup ⧸ fixingSubgroupOf L E) :=
    Equiv.ofBijective_apply_symm_apply _ hf _
  have hπinj : Function.Injective π := by
    intro i j hij
    apply hf.1
    have h := (hπ i).symm.trans ((congrArg (fun t ↦ ((f t : L.fixingSubgroup) : L.fixingSubgroup ⧸ fixingSubgroupOf L E)) hij).trans (hπ j))
    have h' := congrArg (fun q : L.fixingSubgroup ⧸ fixingSubgroupOf L E ↦ σ⁻¹ • q) h
    simpa [MulAction.Quotient.smul_mk, ← mul_assoc] using h'
  have hπbij : Function.Bijective π := (Finite.injective_iff_bijective).mp hπinj
  rw [MonoidHom.transfer_eq_prod_of_bijective _ f hf σ π hπ]
  -- An `m`-th root of `b`.
  set α := root hm ((a : E) : Ω)
  have hα : α ^ m = ((a : E) : Ω) := root_pow hm _
  set β := ∏ i, (f i : Ω ≃ₐ[k] Ω) α
  have hβ : β ^ m = ((b : L) : Ω) := by
    rw [hb, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← map_pow, hα]
  have hb0 : ((b : L) : Ω) ≠ 0 := by
    intro h
    exact (Units.ne_zero b) (Subtype.val_injective (h.trans (ZeroMemClass.coe_zero L).symm))
  have hβ0 : β ≠ 0 := fun h ↦ hb0 (by rw [← hβ, h, zero_pow hm])
  -- The factors `hᵢ = f_{π i}⁻¹ σ fᵢ ∈ Gal(Ω/E)`.
  have hmem (i : ι) : (f (π i))⁻¹ * (σ * f i) ∈ fixingSubgroupOf L E := QuotientGroup.eq.mp (hπ i)
  have hfac (i : ι) : (σ : Ω ≃ₐ[k] Ω) ((f i : Ω ≃ₐ[k] Ω) α) =
      ((kummerCharOf hm hLE hμ a ⟨_, hmem i⟩ : Ωˣ) : Ω) * (f (π i) : Ω ≃ₐ[k] Ω) α := by
    set h : Ω ≃ₐ[k] Ω := (((f (π i))⁻¹ * (σ * f i) : L.fixingSubgroup) : Ω ≃ₐ[k] Ω)
    have hh : (f (π i) : Ω ≃ₐ[k] Ω) * h = (σ : Ω ≃ₐ[k] Ω) * (f i : Ω ≃ₐ[k] Ω) := by
      simp [h, ← mul_assoc]
    have hhE : h ∈ E.fixingSubgroup := hmem i
    have hκ : ((kummerCharOf hm hLE hμ a ⟨_, hmem i⟩ : Ωˣ) : Ω) = h α / α :=
      coe_kummerChar_apply (hμ := fun ζ hζ ↦ hLE (hμ ζ hζ)) a ⟨h, hhE⟩ hα
    have hα0 : α ≠ 0 := root_ne_zero hm (fun h0 ↦ (Units.ne_zero a)
      (Subtype.val_injective (h0.trans (ZeroMemClass.coe_zero E).symm)))
    have hκμ : ((kummerCharOf hm hLE hμ a ⟨_, hmem i⟩ : Ωˣ) : Ω) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val]
      exact congrArg Units.val (kummerChar_pow_eq_one (hμ := fun ζ hζ ↦ hLE (hμ ζ hζ)) _ _)
    calc (σ : Ω ≃ₐ[k] Ω) ((f i : Ω ≃ₐ[k] Ω) α)
        = (f (π i) : Ω ≃ₐ[k] Ω) (h α) := by
          rw [← AlgEquiv.mul_apply, ← hh, AlgEquiv.mul_apply]
      _ = (f (π i) : Ω ≃ₐ[k] Ω) (((kummerCharOf hm hLE hμ a ⟨_, hmem i⟩ : Ωˣ) : Ω) * α) := by
          rw [hκ, div_mul_cancel₀ _ hα0]
      _ = _ := by rw [map_mul, apply_eq_of_pow_eq_one hμ (f (π i)) hκμ]
  have hσβ : (σ : Ω ≃ₐ[k] Ω) β =
      ((∏ i, kummerCharOf hm hLE hμ a ⟨_, hmem i⟩ : Ωˣ) : Ω) * β := by
    rw [map_prod, Units.coe_prod]
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_bijective π hπbij _ _ fun _ ↦ rfl
  apply Units.ext
  rw [coe_kummerChar_apply b σ hβ, hσβ, mul_div_cancel_right₀ _ hβ0]

section Norm

omit [IsAlgClosed Ω] in
/-- Two elements of `Gal(Ω/L)` in the same coset of `Gal(Ω/E)` agree on `E`. -/
theorem apply_eq_of_mk_eq {g h : L.fixingSubgroup}
    (hgh : (g : L.fixingSubgroup ⧸ fixingSubgroupOf L E) = h) (x : E) :
    (g : Ω ≃ₐ[k] Ω) x = (h : Ω ≃ₐ[k] Ω) x := by
  have hmem : (g⁻¹ * h : L.fixingSubgroup) ∈ fixingSubgroupOf L E := QuotientGroup.eq.mp hgh
  have hx : ((g⁻¹ * h : L.fixingSubgroup) : Ω ≃ₐ[k] Ω) x = x := hmem x
  calc (g : Ω ≃ₐ[k] Ω) x
      = (g : Ω ≃ₐ[k] Ω) (((g⁻¹ * h : L.fixingSubgroup) : Ω ≃ₐ[k] Ω) x) := by rw [hx]
    _ = (h : Ω ≃ₐ[k] Ω) x := by simp [← AlgEquiv.mul_apply, ← mul_assoc]

/-- **The norm is the product of the conjugates over a transversal**: if `i ↦ fᵢ Gal(Ω/E)` is a
bijection onto `Gal(Ω/L) ⧸ Gal(Ω/E)`, then `N_{E/L}(x) = ∏ᵢ fᵢ(x)` in `Ω` for `x ∈ E`, finite and
separable over `L` (`Algebra.norm_eq_prod_embeddings`, since `g ↦ g|_E` identifies the cosets
with the `L`-embeddings of `E` into `Ω` by `AlgHom.liftNormal`). -/
theorem coe_norm_eq_prod [Normal k Ω]
    [FiniteDimensional L (IntermediateField.extendScalars hLE)] [Algebra.IsSeparable L (IntermediateField.extendScalars hLE)]
    {ι : Type*} [Fintype ι] (f : ι → L.fixingSubgroup)
    (hf : Function.Bijective fun i ↦ (f i : L.fixingSubgroup ⧸ fixingSubgroupOf L E))
    (x : IntermediateField.extendScalars hLE) :
    ((Algebra.norm L x : L) : Ω) = ∏ i, (f i : Ω ≃ₐ[k] Ω) (x : Ω) := by
  classical
  have hE' (y : IntermediateField.extendScalars hLE) : (y : Ω) ∈ E := y.2
  -- `fᵢ` restricted to `E`, as an `L`-embedding.
  let g : ι → (IntermediateField.extendScalars hLE →ₐ[L] Ω) := fun i ↦
    ((IntermediateField.fixingSubgroupEquiv L (f i) : Ω ≃ₐ[L] Ω) : Ω →ₐ[L] Ω).comp (IntermediateField.extendScalars hLE).val
  have hg (i : ι) (y : IntermediateField.extendScalars hLE) : g i y = (f i : Ω ≃ₐ[k] Ω) (y : Ω) := rfl
  have hgbij : Function.Bijective g := by
    refine ⟨fun i j hij ↦ hf.1 ?_, fun φ ↦ ?_⟩
    · -- `fᵢ` and `fⱼ` agree on `E`, so they lie in the same coset.
      refine QuotientGroup.eq.mpr fun y ↦ ?_
      have h1 := congrArg (fun ψ : IntermediateField.extendScalars hLE →ₐ[L] Ω ↦ ψ ⟨(y : Ω), (y : E).2⟩) hij
      simp only [hg] at h1
      change ((f i)⁻¹ * f j : L.fixingSubgroup).1 y = y
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply]
      rw [← h1]
      exact (f i : Ω ≃ₐ[k] Ω).symm_apply_apply _
    · -- Extend `φ` to an automorphism of `Ω` over `L`.
      let ψ : Ω →ₐ[L] Ω := φ.liftNormal Ω
      let τ : Ω ≃ₐ[L] Ω := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
      let t : L.fixingSubgroup := (IntermediateField.fixingSubgroupEquiv L).symm τ
      obtain ⟨i, hi⟩ := hf.2 (t : L.fixingSubgroup ⧸ fixingSubgroupOf L E)
      refine ⟨i, AlgHom.ext fun y ↦ ?_⟩
      rw [hg, apply_eq_of_mk_eq hi ⟨(y : Ω), hE' y⟩]
      exact φ.liftNormal_commutes Ω y
  rw [← IntermediateField.algebraMap_apply, Algebra.norm_eq_prod_embeddings L Ω x]
  exact (Fintype.prod_bijective g hgbij _ _ fun i ↦ (hg i x).symm).symm

/-- **The Kummer character of a norm is the transfer** (J.-P. Serre, *Local fields*, XIV §1): for
`a ∈ Eˣ` with `E/L` finite and separable, `κ_{N_{E/L}(a)} = Ver(κ_a)` on `Gal(Ω/L)`. -/
theorem kummerChar_norm_eq_transfer [Normal k Ω]
    [FiniteDimensional L (IntermediateField.extendScalars hLE)]
    [Algebra.IsSeparable L (IntermediateField.extendScalars hLE)]
    [(fixingSubgroupOf L E).FiniteIndex] (a : Eˣ) (b : Lˣ)
    (hb : (b : L) = Algebra.norm L
      (⟨((a : E) : Ω), (a : E).2⟩ : IntermediateField.extendScalars hLE))
    (σ : L.fixingSubgroup) :
    kummerChar L hm hμ b σ = (kummerCharOf hm hLE hμ a).transfer σ := by
  classical
  let _ := (fixingSubgroupOf L E).fintypeQuotientOfFiniteIndex
  let f : L.fixingSubgroup ⧸ fixingSubgroupOf L E → L.fixingSubgroup := Quotient.out
  have hf : Function.Bijective fun q ↦ (f q : L.fixingSubgroup ⧸ fixingSubgroupOf L E) := by
    have h (q : L.fixingSubgroup ⧸ fixingSubgroupOf L E) :
        (f q : L.fixingSubgroup ⧸ fixingSubgroupOf L E) = q := QuotientGroup.out_eq' q
    simp only [h]
    exact Function.bijective_id
  refine kummerChar_eq_transfer hm hLE hμ f hf a b ?_ σ
  rw [hb]
  exact coe_norm_eq_prod hLE f hf _

end Norm

end SectionConjecture.Standard.KummerFixing
