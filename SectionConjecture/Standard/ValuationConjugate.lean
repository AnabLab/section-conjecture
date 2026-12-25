import SectionConjecture.PartI.PointSectionSurj

/-!
# Conjugation of the extensions of a valuation ring in a Galois extension

For `exists_valuationSubring_comap_eq_of_algHom` (`PartI/LocalPointPlace.lean`): in a Galois
extension `L/K`, finite or not, two valuation subrings of `L` over the same valuation subring of
`K` are conjugate under `Gal(L/K)` (`Standard.exists_smul_eq_of_comap_eq`).

The proof is the one of `exists_smul_eq_of_liesOver_of_charZero` (`PartI/Main.lean`), written
there for the places of `Ω` over a place of a function field. Let `O` be the valuation subring of
`K` and `B ⊆ L` the ring of elements lying in every valuation subring of `L` that contains `O`.
Mathlib's profinite transitivity theorem
(`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`) conjugates the centres of the two
valuation subrings in `B`, and a valuation subring over `O` is the localization of `B` at its
centre (`ValuationConjugate.exists_denominator`, by Gauss's lemma `isGaussNorm_C_mul_prod`).
-/

noncomputable section

namespace SectionConjecture.Standard

open ValuationSubring Polynomial
open scoped Pointwise

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace ValuationConjugate

/-- The valuation subrings of `L` containing the image of the valuation subring `O` of `K`. -/
def Below (O : ValuationSubring K) (V : ValuationSubring L) : Prop :=
  ∀ a ∈ O, algebraMap K L a ∈ V

variable (L) in
/-- The elements of `L` lying in every valuation subring of `L` that contains `O`. (This is the
integral closure of `O` in `L`, but we do not need this.) -/
def integers (O : ValuationSubring K) : Subring L where
  carrier := {b | ∀ V : ValuationSubring L, Below O V → b ∈ V}
  mul_mem' ha hb V hV := mul_mem (ha V hV) (hb V hV)
  one_mem' V _ := V.one_mem
  add_mem' ha hb V hV := add_mem (ha V hV) (hb V hV)
  zero_mem' V _ := V.zero_mem
  neg_mem' ha V hV := neg_mem (ha V hV)

/-- A valuation subring of `L` over `O` contains `O`. -/
theorem below_of_comap_eq {O : ValuationSubring K} {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = O) : Below O W :=
  fun a ha => by rw [← hW] at ha; exact ha

/-- For `W` over `O` and `x ∈ W` there is `s` with `v_W(s) = 1` such that `s` and `s x` lie in
every valuation subring of `L` containing `O`: `W` is the localization of `integers L O` at its
centre. The proof uses Gauss's lemma for the normalized minimal polynomial of `x`, which splits
in `L`: `s` is its leading coefficient times the product of the roots `r` with `v_W(r) > 1`. -/
theorem exists_denominator [Normal K L] {O : ValuationSubring K} {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = O) {x : L} (hx : x ∈ W) :
    ∃ s : L, W.valuation s = 1 ∧ ∀ V : ValuationSubring L, Below O V → s ∈ V ∧ s * x ∈ V := by
  classical
  set v := W.valuation
  have hxv : v x ≤ 1 := (W.valuation_le_one_iff x).mpr hx
  have hO : ∀ a : K, v (algebraMap K L a) ≤ 1 ↔ a ∈ O := fun a => by
    rw [W.valuation_le_one_iff, ← hW, mem_comap]
  set p := minpoly K x
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  obtain ⟨j, hj, hjmax⟩ := p.support.exists_max_image
    (fun i => v (algebraMap K L (p.coeff i))) (nonempty_support_iff.mpr hp0)
  have haj : p.coeff j ≠ 0 := mem_support_iff.mp hj
  have hb : ∀ i, p.coeff i / p.coeff j ∈ O := by
    intro i
    rw [← hO, map_div₀, map_div₀]
    by_cases hi : i ∈ p.support
    · exact div_le_one_of_le₀ (hjmax i hi) zero_le
    · rw [notMem_support_iff.mp hi]
      simp
  set g : L[X] := (C (p.coeff j)⁻¹ * p).map (algebraMap K L)
  have hgcoeff : ∀ i, g.coeff i = algebraMap K L (p.coeff i / p.coeff j) := fun i => by
    simp [g, coeff_map, coeff_C_mul, div_eq_inv_mul]
  have hg0 : g ≠ 0 := fun h => by
    have := hgcoeff j
    rw [h, coeff_zero, div_self haj, map_one] at this
    exact zero_ne_one this
  have hroot : x ∈ g.roots := by
    rw [mem_roots hg0, IsRoot, eval_map_algebraMap]
    simp [p]
  set M := g.roots
  set a := g.leadingCoeff
  have hsplit : g = C a * (M.map fun r => X - C r).prod := by
    have hs : (C (algebraMap K L (p.coeff j)⁻¹) * p.map (algebraMap K L)).Splits :=
      (Normal.splits inferInstance x).C_mul _
    rw [← map_C, ← Polynomial.map_mul] at hs
    exact hs.eq_prod_roots
  have hgauss : ∀ V : ValuationSubring L, Below O V →
      V.valuation a * (M.map fun r => max 1 (V.valuation r)).prod = 1 := by
    intro V hV
    have h1 : IsGaussNorm V.valuation g 1 :=
      ⟨fun i => by rw [hgcoeff, V.valuation_le_one_iff]; exact hV _ (hb i),
        j, by rw [hgcoeff, div_self haj, map_one, map_one]⟩
    have h2 := isGaussNorm_C_mul_prod V.valuation a M
    rw [← hsplit] at h2
    exact h2.unique h1
  have hbound : ∀ V : ValuationSubring L, Below O V → ∀ N R : Multiset L, N + R = M →
      V.valuation a * (N.map V.valuation).prod ≤ 1 := by
    intro V hV N R hNR
    rw [← hgauss V hV, ← hNR, Multiset.map_add, Multiset.prod_add, ← mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_right' (Multiset.one_le_prod_of_one_le ?_))
    · exact mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun r _ => le_max_right _ _)
    · intro y hy
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
      exact le_max_left _ _
  set T := M.filter fun r => 1 < v r
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem (s := M.filter fun r => ¬ 1 < v r)
    (Multiset.mem_filter.mpr ⟨hroot, not_lt.mpr hxv⟩)
  refine ⟨a * T.prod, ?_, fun V hV => ⟨?_, ?_⟩⟩
  · have h := hgauss W (below_of_comap_eq hW)
    rw [← Multiset.filter_add_not (fun r => 1 < v r) M, Multiset.map_add,
      Multiset.prod_add] at h
    have hT : (T.map fun r => max 1 (v r)) = T.map v :=
      Multiset.map_congr rfl fun r hr => max_eq_right (Multiset.mem_filter.mp hr).2.le
    have hT' : ((M.filter fun r => ¬ 1 < v r).map fun r => max 1 (v r)).prod = 1 :=
      Multiset.prod_eq_one fun y hy => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
        exact max_eq_left (not_lt.mp (Multiset.mem_filter.mp hr).2)
    rw [hT, hT', mul_one] at h
    rw [map_mul, map_multiset_prod]
    exact h
  · rw [← V.valuation_le_one_iff, map_mul, map_multiset_prod]
    exact hbound V hV T _ (Multiset.filter_add_not _ M)
  · rw [← V.valuation_le_one_iff, map_mul, map_mul, map_multiset_prod, mul_assoc,
      mul_comm _ (V.valuation x), ← Multiset.prod_cons, ← Multiset.map_cons]
    refine hbound V hV (x ::ₘ T) R ?_
    rw [Multiset.cons_add, ← Multiset.add_cons, ← hR, Multiset.filter_add_not]

/-- `Gal(L/K)` preserves `integers L O`. -/
theorem smul_mem_integers {O : ValuationSubring K} (σ : L ≃ₐ[K] L) {b : L}
    (hb : b ∈ integers L O) : σ b ∈ integers L O := by
  intro V hV
  have hV' : Below O (σ⁻¹ • V) := fun a ha => by
    rw [mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def, AlgEquiv.commutes]
    exact hV a ha
  have := hb _ hV'
  rwa [mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def] at this

/-- `Gal(L/K)` acts on `integers L O`. -/
instance (O : ValuationSubring K) : MulSemiringAction (L ≃ₐ[K] L) (integers L O) where
  smul σ b := ⟨σ b, smul_mem_integers σ b.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ _ _ := Subtype.ext (map_add σ _ _)
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ _ _ := Subtype.ext (map_mul σ _ _)

/-- `integers L O` is an `O`-algebra. -/
instance (O : ValuationSubring K) : Algebra O (integers L O) :=
  RingHom.toAlgebra <| ((algebraMap K L).comp O.subtype).codRestrict (integers L O)
    fun a _ hV => hV a a.2

/-- The Galois action is `O`-linear. -/
instance (O : ValuationSubring K) : SMulCommClass (L ≃ₐ[K] L) O (integers L O) where
  smul_comm σ a b := Subtype.ext <| by
    change σ (algebraMap K L a * b) = algebraMap K L a * σ b
    rw [map_mul, AlgEquiv.commutes]

/-- For `x ∈ L`, the map `σ ↦ σ x` on `Gal(L/K)` is locally constant. -/
theorem isLocallyConstant_apply [Algebra.IsIntegral K L] (x : L) :
    IsLocallyConstant fun σ : L ≃ₐ[K] L => σ x := by
  refine IsLocallyConstant.iff_isOpen_fiber.mpr fun y => isOpen_iff_forall_mem_open.mpr ?_
  intro σ hσ
  refine ⟨(σ⁻¹ * ·) ⁻¹' MulAction.stabilizer (L ≃ₐ[K] L) x, ?_,
    (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const.mul continuous_id), ?_⟩
  · intro τ hτ
    have hτ' : (σ⁻¹ * τ) x = x := hτ
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hσ ⊢
    calc τ x = σ ((σ⁻¹ * τ) x) := by
          rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
      _ = y := by rw [hτ', hσ]
  · change σ⁻¹ * σ ∈ MulAction.stabilizer _ x
    rw [inv_mul_cancel]
    exact one_mem _

end ValuationConjugate

/-- **Standard result.** Let `L/K` be a Galois extension, finite or not, and `W₁`, `W₂`
valuation subrings of `L` with `W₁ ∩ K = W₂ ∩ K`. Then `σ W₁ = W₂` for some `σ ∈ Gal(L/K)`
(A. J. Engler and A. Prestel, *Valued fields*, Springer, 2005, Theorem 3.2.15, there for normal
extensions and `Aut(L/K)`).

Searched for a Lean proof in Mathlib (which has the transitivity on the primes above a prime,
`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`, and for Dedekind domains in finite
Galois extensions, `Ideal.exists_smul_eq_of_isGaloisGroup`), TauCeti (only for places of function
fields in finite Galois extensions, `TauCeti.Place.exists_smul_eq_of_restrict_eq`), openai/math
(`.lake/packages/OAI/lean/OAI`) and ClassFieldTheory (for Dedekind domains, and for real absolute
values, `AlgebraicNumberTheory.Valuations.absoluteValueConjugacy`); none has it for valuation
subrings of infinite extensions. This project has it for the places of `Ω` over a place of `F/K`
(`exists_smul_eq_of_liesOver_of_charZero`, `PartI/Main.lean`).

Proof: from `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`, applied to the centres in
`ValuationConjugate.integers`, and `ValuationConjugate.exists_denominator`. -/
theorem exists_smul_eq_of_comap_eq [IsGalois K L] {W₁ W₂ : ValuationSubring L}
    (h : W₁.comap (algebraMap K L) = W₂.comap (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, σ • W₁ = W₂ := by
  classical
  set O := W₁.comap (algebraMap K L)
  have hW₁ : W₁.comap (algebraMap K L) = O := rfl
  have hW₂ : W₂.comap (algebraMap K L) = O := h.symm
  set B := ValuationConjugate.integers L O
  have hbelow : ∀ {V : ValuationSubring L}, V.comap (algebraMap K L) = O →
      ValuationConjugate.Below O V := ValuationConjugate.below_of_comap_eq
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (L ≃ₐ[K] L) B := ⟨continuous_prod_of_discrete_right.mpr fun b =>
    (IsLocallyConstant.desc (fun σ : L ≃ₐ[K] L => σ • b) Subtype.val
      (ValuationConjugate.isLocallyConstant_apply (b : L)) Subtype.val_injective).continuous⟩
  have : Algebra.IsInvariant O B (L ≃ₐ[K] L) := ⟨fun b hb => by
    have hfix : (b : L) ∈ (⊥ : IntermediateField K L) :=
      (InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ => congrArg Subtype.val (hb σ)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hfix
    have hyO : y ∈ O := by
      rw [← hW₁, mem_comap, hy]
      exact b.2 W₁ (hbelow hW₁)
    exact ⟨⟨y, hyO⟩, Subtype.ext hy⟩⟩
  -- a valuation subring over `O` is determined by its centre in `B`
  have key : ∀ {V₁ V₂ : ValuationSubring L}, V₁.comap (algebraMap K L) = O →
      V₂.comap (algebraMap K L) = O → ∀ ρ : L ≃ₐ[K] L,
        (∀ b : B, V₂.valuation (ρ b) < 1 → V₁.valuation (b : L) < 1) → ∀ y ∈ V₁, ρ y ∈ V₂ := by
    intro V₁ V₂ h₁ h₂ ρ hρ y hy
    obtain ⟨s, hs1, hs⟩ := ValuationConjugate.exists_denominator h₁ hy
    have hsB : s ∈ B := fun V hV => (hs V hV).1
    have hsyB : s * y ∈ B := fun V hV => (hs V hV).2
    have hρs : V₂.valuation (ρ s) = 1 := by
      refine le_antisymm ((V₂.valuation_le_one_iff _).mpr
        (ValuationConjugate.smul_mem_integers ρ hsB V₂ (hbelow h₂))) (not_lt.mp fun hlt => ?_)
      exact (ne_of_lt (hρ ⟨s, hsB⟩ hlt)) hs1
    have h2 : V₂.valuation (ρ (s * y)) ≤ 1 := (V₂.valuation_le_one_iff _).mpr
      (ValuationConjugate.smul_mem_integers ρ hsyB V₂ (hbelow h₂))
    rw [map_mul, map_mul, hρs, one_mul] at h2
    exact (V₂.valuation_le_one_iff _).mp h2
  have hBW₁ : B ≤ W₁.toSubring := fun b hb => hb W₁ (hbelow hW₁)
  have hBW₂ : B ≤ W₂.toSubring := fun b hb => hb W₂ (hbelow hW₂)
  let Q₁ : Ideal B := (IsLocalRing.maximalIdeal W₁).comap (Subring.inclusion hBW₁)
  let Q₂ : Ideal B := (IsLocalRing.maximalIdeal W₂).comap (Subring.inclusion hBW₂)
  have hQ₁ : ∀ b : B, b ∈ Q₁ ↔ W₁.valuation (b : L) < 1 := fun b =>
    W₁.valuation_lt_one_iff (Subring.inclusion hBW₁ b)
  have hQ₂ : ∀ b : B, b ∈ Q₂ ↔ W₂.valuation (b : L) < 1 := fun b =>
    W₂.valuation_lt_one_iff (Subring.inclusion hBW₂ b)
  have hlt : ∀ V : ValuationSubring L, V.comap (algebraMap K L) = O → ∀ a : K,
      V.valuation (algebraMap K L a) < 1 ↔ a = 0 ∨ a⁻¹ ∉ O := by
    intro V hV a
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← hV,
      mem_comap, map_inv₀, map_eq_zero]
  have hunder : Q₁.under O = Q₂.under O := by
    ext a
    change algebraMap O B a ∈ Q₁ ↔ algebraMap O B a ∈ Q₂
    rw [hQ₁, hQ₂]
    exact (hlt W₁ hW₁ a).trans (hlt W₂ hW₂ a).symm
  obtain ⟨ρ, hρ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := L ≃ₐ[K] L) Q₁ Q₂ hunder
  have h1 : ∀ y ∈ W₁, ρ y ∈ W₂ := key hW₁ hW₂ ρ fun b hb => by
    have hmem : ρ • b ∈ Q₂ := (hQ₂ _).mpr hb
    rw [hρ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul] at hmem
    exact (hQ₁ b).mp hmem
  have h2 : ∀ y ∈ W₂, ρ⁻¹ y ∈ W₁ := key hW₂ hW₁ ρ⁻¹ fun b hb => by
    have hmem : ρ⁻¹ • b ∈ Q₁ := (hQ₁ _).mpr hb
    rw [← inv_inv ρ, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, ← hρ] at hmem
    exact (hQ₂ b).mp hmem
  refine ⟨ρ, ?_⟩
  ext y
  rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
  constructor
  · intro hy
    have := h1 _ hy
    rwa [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
  · exact h2 y

end SectionConjecture.Standard
