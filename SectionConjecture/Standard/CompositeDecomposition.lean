import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Valuation.RamificationGroup
import OAI.RingTheory.LogValuation.Extension
import SectionConjecture.Standard.HenselianStabilizer
import SectionConjecture.Standard.InertiaFieldRing
import SectionConjecture.Standard.StableExtension
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Composite valuations and decomposition groups over a p-adic function field

Let `M` be a function field of one variable over a finite extension `k` of `ℚ_p`, `L` an algebraic
extension of `M`, and `W₀` a valuation ring of `L` with `k ⊆ W₀ ≠ L`, that is, a prolongation to
`L` of a closed point of the curve of `M`. The composite of `W₀` with a valuation ring `V` of the
residue field `κ₀` of `W₀` is the valuation ring `W = {x ∈ W₀ | x̄ ∈ V}` of `L`
(`CompositeDecomposition.composite`).

The residue field `κ₀` is algebraic over `ℚ_p`: the residue field of `W₀ ∩ M` is finite over `k`
(H. Stichtenoth, *Algebraic Function Fields and Codes*, Proposition 1.1.15), and `κ₀` is algebraic
over it. Take for `V` an extension to `κ₀` of the valuation ring `ℤ_p` of `ℚ_p`. Then `W` lies over
the `p`-adic valuation of `k`, and `W` and `W₀` have the same decomposition group over `M`
(`exists_le_decompositionSubgroup_eq`):

* an automorphism that preserves `W` preserves its coarsening `W₀`
  (`IndependentValuations.stab_of_le`);
* an automorphism `σ` that preserves `W₀` induces an endomorphism `σ'` of `κ₀` that fixes `ℚ_p`
  (`CompositeDecomposition.exists_residueField_map`), and `σ⁻¹ W` is the composite of `W₀` with
  `σ'⁻¹ V`, which lies over `ℤ_p` too. As `ℤ_p` is henselian, `V` is its only extension to the
  algebraic extension `κ₀` (`eq_of_comap_eq_of_henselian`), so `σ'⁻¹ V = V` and `σ` preserves `W`.

This is the step "the composite of `a` and `v` lies over `v` and has the decomposition group of
`a`" of the proof of `exists_matrix_algEquiv_of_forall_decompositionField`.
-/

noncomputable section

open IsLocalRing
open scoped Pointwise

namespace SectionConjecture.Standard

namespace CompositeDecomposition

variable {L : Type*} [Field L] (W₀ : ValuationSubring L)

/-- Membership in the image in `L` of the preimage of `V` under the residue map of `W₀`. -/
theorem mem_map_comap_residue_iff (V : ValuationSubring (ResidueField W₀)) {x : L} :
    x ∈ (V.toSubring.comap (residue W₀)).map W₀.subtype ↔
      ∃ h : x ∈ W₀, residue W₀ ⟨x, h⟩ ∈ V := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

/-- The composite of a valuation subring `W₀` of `L` with a valuation subring `V` of its residue
field: the elements of `W₀` whose residue lies in `V`. -/
def composite (V : ValuationSubring (ResidueField W₀)) : ValuationSubring L where
  toSubring := (V.toSubring.comap (residue W₀)).map W₀.subtype
  mem_or_inv_mem' x := by
    change x ∈ (V.toSubring.comap (residue W₀)).map W₀.subtype ∨
      x⁻¹ ∈ (V.toSubring.comap (residue W₀)).map W₀.subtype
    rw [mem_map_comap_residue_iff, mem_map_comap_residue_iff]
    by_cases hx : x ∈ W₀
    · by_cases hr : residue W₀ ⟨x, hx⟩ ∈ V
      · exact Or.inl ⟨hx, hr⟩
      · have hr0 : residue W₀ ⟨x, hx⟩ ≠ 0 := fun h ↦ hr (h ▸ V.zero_mem)
        have hv : W₀.valuation x = 1 :=
          (W₀.valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp hr0)
        have hinv : x⁻¹ ∈ W₀ := W₀.mem_of_valuation_le_one _ (by rw [map_inv₀, hv, inv_one])
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at hv
        have hmul : residue W₀ ⟨x, hx⟩ * residue W₀ ⟨x⁻¹, hinv⟩ = 1 := by
          rw [← map_mul, ← map_one (residue W₀)]
          exact congrArg _ (Subtype.ext (mul_inv_cancel₀ hx0))
        refine Or.inr ⟨hinv, ?_⟩
        rw [eq_inv_of_mul_eq_one_right hmul]
        exact (V.mem_or_inv_mem _).resolve_left hr
    · have hinv : x⁻¹ ∈ W₀ := (W₀.mem_or_inv_mem x).resolve_left hx
      refine Or.inr ⟨hinv, ?_⟩
      have h0 : residue W₀ ⟨x⁻¹, hinv⟩ = 0 := by
        rw [residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
        exact W₀.inv_mem_nonunits_iff.mpr (Or.inr hx)
      rw [h0]
      exact V.zero_mem

variable {W₀}

/-- `x` lies in the composite of `W₀` and `V` when `x ∈ W₀` and its residue lies in `V`. -/
theorem mem_composite {V : ValuationSubring (ResidueField W₀)} {x : L} :
    x ∈ composite W₀ V ↔ ∃ h : x ∈ W₀, residue W₀ ⟨x, h⟩ ∈ V :=
  mem_map_comap_residue_iff W₀ V

/-- The composite of `W₀` and `V` is contained in `W₀`. -/
theorem composite_le (V : ValuationSubring (ResidueField W₀)) : composite W₀ V ≤ W₀ :=
  fun _ hx ↦ (mem_composite.mp hx).1

/-- An automorphism `τ` of `L` that preserves `W₀` induces an endomorphism `τ'` of the residue
field of `W₀`, which maps the residue of `x` to the residue of `τ x`. -/
theorem exists_residueField_map {K : Type*} [Field K] [Algebra K L] (τ : L ≃ₐ[K] L)
    (hτ : ∀ x, τ x ∈ W₀ ↔ x ∈ W₀) :
    ∃ τ' : ResidueField W₀ →+* ResidueField W₀, ∀ (x : L) (hx : x ∈ W₀) (hτx : τ x ∈ W₀),
      τ' (residue W₀ ⟨x, hx⟩) = residue W₀ ⟨τ x, hτx⟩ := by
  let f : W₀ →+* W₀ := (τ : L →+* L).restrict W₀ W₀ fun x hx ↦ (hτ x).2 hx
  have : IsLocalHom f := ⟨fun a ha ↦ by
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have hb' : τ a * b = 1 := congrArg Subtype.val hb
    have hmem : τ.symm b ∈ W₀ := (hτ _).1 (by rw [τ.apply_symm_apply]; exact b.2)
    refine IsUnit.of_mul_eq_one ⟨τ.symm b, hmem⟩ (Subtype.ext ?_)
    apply τ.injective
    simp [hb']⟩
  exact ⟨ResidueField.map f, fun x hx hτx ↦ ResidueField.map_residue f ⟨x, hx⟩⟩

/-- An automorphism lies in the decomposition group of `W` exactly when it preserves `W`. -/
theorem mem_decompositionSubgroup_iff_stab {K : Type*} [Field K] [Algebra K L]
    {W : ValuationSubring L} {σ : L ≃ₐ[K] L} :
    σ ∈ ValuationSubring.decompositionSubgroup K W ↔ IndependentValuations.Stab W σ := by
  constructor
  · intro h x
    have h' : σ • W = W := h
    conv_lhs => rw [← h']
    exact ValuationSubring.smul_mem_pointwise_smul_iff
  · intro h
    change σ • W = W
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h]
    change σ (σ⁻¹ x) ∈ W ↔ _
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

/-- A valuation subring `W ≠ L` of an algebraic extension `L / M` meets `M` in a valuation subring
`≠ M`: a valuation subring containing `M` contains all elements integral over `M`. -/
theorem comap_ne_top {M : Type*} [Field M] [Algebra M L] [Algebra.IsAlgebraic M L]
    {W : ValuationSubring L} (hW : W ≠ ⊤) : W.comap (algebraMap M L) ≠ ⊤ := by
  intro h
  have hM : ∀ m : M, algebraMap M L m ∈ W := fun m ↦ by
    have : m ∈ W.comap (algebraMap M L) := by
      rw [h]
      exact ValuationSubring.mem_top m
    exact this
  let : Algebra M W := ((algebraMap M L).codRestrict W hM).toAlgebra
  have : IsScalarTower M W L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine hW (eq_top_iff.mpr fun x _ ↦ ?_)
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((Algebra.IsAlgebraic.isAlgebraic (R := M) x).isIntegral.tower_top (A := W))
  exact y.2

/-- **The residue field of a place is finite over the constants** (H. Stichtenoth, *Algebraic
Function Fields and Codes*, Proposition 1.1.15): the residue field of a valuation subring
`O ≠ M` of a function field `M / k` with `k ⊆ O` is finite over `k`. -/
theorem finiteDimensional_residueField {k M : Type*} [Field k] [Field M] [Algebra k M]
    (hM : TauCeti.IsFunctionField k M) {O : ValuationSubring M}
    (hk : ∀ c : k, algebraMap k M c ∈ O) (hO : O ≠ ⊤) :
    letI : Algebra k O := ((algebraMap k M).codRestrict O hk).toAlgebra
    FiniteDimensional k (ResidueField O) := by
  obtain ⟨P, hP, -⟩ := TauCeti.Place.existsUnique_integers_eq hM hk hO
  subst hP
  exact P.finiteDimensional_residueField hM

end CompositeDecomposition

open CompositeDecomposition IndependentValuations ValuativeRel in
/-- **Composite valuations.** Let `M` be a function field of one variable over a finite extension
`k` of `ℚ_p`, `L` an algebraic extension of `M`, and `W₀ ≠ L` a valuation subring of `L` that
contains `k`, so that `W₀` prolongs a closed point of the curve of `M`. Then some valuation subring
`W ⊆ W₀` of `L` lies over the `p`-adic valuation of `k` (it contains `ℤ_p` but not `1/p`) and has
the decomposition group of `W₀` over `M`: `W` is the composite of `W₀` with the valuation ring of
the residue field of `W₀` over `ℤ_p`, which is unique as `ℤ_p` is henselian. -/
theorem exists_le_decompositionSubgroup_eq (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (M : Type) [Field M] [Algebra k M]
    (hM : TauCeti.IsFunctionField k M) (L : Type) [Field L] [Algebra M L]
    [Algebra.IsAlgebraic M L] (W₀ : ValuationSubring L)
    (hk : ∀ a : k, algebraMap M L (algebraMap k M a) ∈ W₀) (hW₀ : W₀ ≠ ⊤) :
    ∃ W : ValuationSubring L, W ≤ W₀ ∧
      (∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap M L (algebraMap k M (algebraMap ℚ_[p] k a)) ∈ W) ∧
      (p : L)⁻¹ ∉ W ∧
      ValuationSubring.decompositionSubgroup M W = ValuationSubring.decompositionSubgroup M W₀ := by
  -- The residue field of `W₀ ∩ M` is finite over `k`, so that of `W₀` is algebraic over `ℚ_p`.
  set O := W₀.comap (algebraMap M L)
  have hkO : ∀ c : k, algebraMap k M c ∈ O := hk
  let : Algebra k O := ((algebraMap k M).codRestrict O hkO).toAlgebra
  have : FiniteDimensional k (ResidueField O) :=
    finiteDimensional_residueField hM hkO (comap_ne_top hW₀)
  have := Inertia.isLocalHom_restrict_comap W₀ (algebraMap M L)
  let : Algebra (ResidueField O) (ResidueField W₀) :=
    (ResidueField.map ((algebraMap M L).restrict O W₀ fun _ ↦ id)).toAlgebra
  have : Algebra.IsAlgebraic (ResidueField O) (ResidueField W₀) :=
    isAlgebraic_residueField_comap W₀
  let : Algebra k (ResidueField W₀) :=
    ((algebraMap (ResidueField O) (ResidueField W₀)).comp
      (algebraMap k (ResidueField O))).toAlgebra
  have : IsScalarTower k (ResidueField O) (ResidueField W₀) := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic k (ResidueField W₀) := .trans k (ResidueField O) _
  let : Algebra ℚ_[p] (ResidueField W₀) :=
    ((algebraMap k (ResidueField W₀)).comp (algebraMap ℚ_[p] k)).toAlgebra
  have : IsScalarTower ℚ_[p] k (ResidueField W₀) := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic ℚ_[p] (ResidueField W₀) := .trans ℚ_[p] k _
  have hι : ∀ a : ℚ_[p], algebraMap ℚ_[p] (ResidueField W₀) a =
      residue W₀ ⟨_, hk (algebraMap ℚ_[p] k a)⟩ := fun _ ↦ rfl
  -- `ℤ_p` is henselian; let `V` be an extension of it to the residue field of `W₀`.
  set Zp : ValuationSubring ℚ_[p] := (ValuativeRel.valuation ℚ_[p]).valuationSubring
  have : HenselianLocalRing Zp := inferInstanceAs (HenselianLocalRing 𝒪[ℚ_[p]])
  have hZp : ∀ a : ℚ_[p], a ∈ Zp ↔ ‖a‖ ≤ 1 := fun a ↦ by
    rw [Valuation.mem_valuationSubring_iff, ← Valuation.mem_integer_iff,
      Padic.integerRing_eq_subring, PadicInt.mem_subring_iff]
  obtain ⟨V, hV⟩ := OAI.RingTheory.LogValuation.exists_subring_extension Zp
    (algebraMap ℚ_[p] (ResidueField W₀))
  have hmem : ∀ a : ℚ_[p], algebraMap M L (algebraMap k M (algebraMap ℚ_[p] k a)) ∈
      composite W₀ V ↔ ‖a‖ ≤ 1 := fun a ↦ by
    rw [mem_composite, ← hZp, ← hV, ValuationSubring.mem_comap, hι]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨_, h⟩⟩
  refine ⟨composite W₀ V, composite_le V, fun a ha ↦ (hmem a).2 ha, fun hp ↦ ?_, ?_⟩
  · -- `1/p` is not in `W`, as `‖1/p‖ = p > 1`.
    have hp' : algebraMap M L (algebraMap k M (algebraMap ℚ_[p] k (p : ℚ_[p])⁻¹)) ∈
        composite W₀ V := by
      simpa using hp
    have h := (hmem _).1 hp'
    rw [norm_inv, Padic.norm_p, inv_inv] at h
    exact absurd h (not_le.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  · ext σ
    rw [mem_decompositionSubgroup_iff_stab, mem_decompositionSubgroup_iff_stab]
    refine ⟨stab_of_le (composite_le V), fun hσ x ↦ ?_⟩
    -- `σ` induces `σ'` on the residue field, which fixes `ℚ_p`, so `σ'⁻¹ V = V`.
    obtain ⟨σ', hσ'⟩ := exists_residueField_map σ hσ
    have hfix : σ'.comp (algebraMap ℚ_[p] (ResidueField W₀)) =
        algebraMap ℚ_[p] (ResidueField W₀) := by
      ext a
      rw [RingHom.comp_apply, hι, hσ' _ _ ((hσ _).2 (hk _))]
      exact congrArg _ (Subtype.ext (σ.commutes _))
    have hVσ : V.comap σ' = V := eq_of_comap_eq_of_henselian (V := Zp)
      (by rw [ValuationSubring.comap_comap, hfix, hV]) hV
    rw [mem_composite, mem_composite]
    constructor
    · rintro ⟨h, hr⟩
      have hx : x ∈ W₀ := (hσ x).1 h
      refine ⟨hx, ?_⟩
      rw [← hVσ, ValuationSubring.mem_comap, hσ' x hx h]
      exact hr
    · rintro ⟨hx, hr⟩
      have h : σ x ∈ W₀ := (hσ x).2 hx
      refine ⟨h, ?_⟩
      rw [← hσ' x hx h, ← ValuationSubring.mem_comap, hVσ]
      exact hr

end SectionConjecture.Standard
