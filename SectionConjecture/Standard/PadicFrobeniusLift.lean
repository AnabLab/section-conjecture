import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Frobenius lifts in `Aut(ℂ_p)`

For a finite extension `K₀` of `ℚ_p` inside `ℂ_p` with residue field `𝔽_q`, there is an
automorphism of `ℂ_p` over `K₀` preserving the norm that acts on the residue field `𝔽̄_p` of
`O_{ℂ_p}` as `x ↦ x^q` (`exists_padicComplex_frobeniusLift`). It is used for Lemma 4.2
(`lem:splitcount`, draft §4, `splitlocal.tex` l.294–300): the Frobenius of the residual abelian
variety acts on `U = T_p 𝒜₀(𝔽̄_p)` through such an automorphism.

* `exists_padicAlgCl_frobeniusLift` (standard result): the same over `ℚ̄_p = PadicAlgCl p`;
* `exists_padicComplex_algEquiv_extend`: an automorphism of `ℚ̄_p` over `ℚ_p` is an isometry, so
  it extends by continuity to an automorphism of the completion `ℂ_p`;
* `exists_padicComplex_frobeniusLift`: every element of `O_{ℂ_p}` is congruent to an element of
  `ℚ̄_p` modulo the maximal ideal, so the extension of a Frobenius lift over `ℚ̄_p` is one over
  `ℂ_p`.
-/

namespace SectionConjecture.Standard

variable (p : ℕ) [Fact p.Prime]

/-- **Standard result.** Let `K₁ ⊆ ℚ̄_p` be a finite extension of `ℚ_p`. There are an automorphism
`σ` of `ℚ̄_p` over `K₁` and an integer `q ≥ 2` (the cardinality of the residue field of `K₁`)
such that `σ y ≡ y^q` modulo the maximal ideal of the valuation ring of `ℚ̄_p`, for all `y` with
`‖y‖ ≤ 1`.

Take an element of `Gal(ℚ̄_p/K₁)` restricting to the arithmetic Frobenius of the maximal
unramified extension of `K₁` (J.-P. Serre, *Local Fields*, Springer 1979, Ch. III, §5; J.
Neukirch, *Algebraic Number Theory*, Springer 1999, Ch. II, §9). The action of `Gal(ℚ̄_p/K₁)` on
the residue field `𝔽̄_p` of `ℚ̄_p` factors through `Gal(K₁^{ur}/K₁) ≅ Gal(𝔽̄_p/𝔽_q)` (Serre,
Ch. I, §7, Proposition 20), so `σ` acts there as `x ↦ x^q`.

Searched Mathlib, TauCeti, openai/math and this project. TauCeti has arithmetic Frobenius lifts
(`TauCeti.exists_isArithFrobeniusLift`) for the algebraic closure of a nonarchimedean local field
in its `ValuativeRel` framework, characterised by their action on the roots of unity of order
prime to `p` (`TauCeti.isArithFrobeniusLift_iff`). Missing are the comparison of that framework,
for a finite extension of `ℚ_p` in `PadicAlgCl p`, with the spectral norm of `PadicAlgCl p`, and
the congruence of every element of norm at most `1` to such a root of unity. -/
theorem exists_padicAlgCl_frobeniusLift (K₁ : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K₁] :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ x ∈ K₁, σ x = x) ∧
      ∃ q : ℕ, 2 ≤ q ∧ ∀ y : PadicAlgCl p, ‖y‖ ≤ 1 → ‖σ y - y ^ q‖ < 1 := by
  sorry

variable {p}

/-- An automorphism of `ℚ̄_p` over `ℚ_p` preserves the norm: the spectral norm is invariant
under automorphisms (`spectralNorm_eq_of_equiv`). -/
theorem norm_padicAlgCl_algEquiv (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p) :
    ‖σ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq, ← spectralNorm_eq_of_equiv]

/-- **Automorphisms of `ℚ̄_p` extend to `ℂ_p`.** An automorphism `σ` of `ℚ̄_p` over `ℚ_p` is an
isometry (`norm_padicAlgCl_algEquiv`), so it extends by continuity to an automorphism `τ` of the
completion `ℂ_p`, and `τ` preserves the norm. -/
theorem exists_padicComplex_algEquiv_extend (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ τ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p], (∀ x : PadicAlgCl p, τ x = σ x) ∧ ∀ x, ‖τ x‖ = ‖x‖ := by
  have hcont (e : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : Continuous e :=
    (AddMonoidHomClass.isometry_of_norm e (norm_padicAlgCl_algEquiv e)).continuous
  let τ₀ : ℂ_[p] ≃+* ℂ_[p] :=
    UniformSpace.Completion.mapRingEquiv σ.toRingEquiv (hcont σ) (hcont σ.symm)
  have hτ₀ (x : PadicAlgCl p) : τ₀ x = σ x :=
    UniformSpace.Completion.mapRingHom_coe (f := σ.toRingEquiv.toRingHom) (hcont σ) x
  refine ⟨AlgEquiv.ofRingEquiv (f := τ₀) fun r => ?_, hτ₀, fun x => ?_⟩
  · rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], ← PadicComplex.coe_eq, hτ₀,
      AlgEquiv.commutes]
  · change ‖τ₀ x‖ = ‖x‖
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_map)
        continuous_norm
    | ih a => rw [hτ₀, PadicComplex.norm_extends, PadicComplex.norm_extends,
        norm_padicAlgCl_algEquiv]

/-- In `ℂ_p`, `‖x^q − y^q‖ ≤ ‖x − y‖` for `‖x‖, ‖y‖ ≤ 1`. -/
theorem norm_pow_sub_pow_le {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (q : ℕ) :
    ‖x ^ q - y ^ q‖ ≤ ‖x - y‖ := by
  rw [← (Commute.all x y).geom_sum₂_mul q, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)
  rw [norm_mul, norm_pow, norm_pow, ← mul_one (1 : ℝ)]
  exact mul_le_mul (pow_le_one₀ (norm_nonneg _) hx) (pow_le_one₀ (norm_nonneg _) hy)
    (pow_nonneg (norm_nonneg _) _) zero_le_one

variable (p) in
/-- **Frobenius lifts in `Aut(ℂ_p)`.** Let `K₀ ⊆ ℂ_p` be a finite extension of `ℚ_p`. There are
an automorphism `σ` of `ℂ_p` over `K₀`, isometric for the norm of `ℂ_p`, and an integer `q ≥ 2`
(the cardinality of the residue field of `K₀`) such that `σ x ≡ x^q` modulo the maximal ideal of
`O_{ℂ_p}` for all `x ∈ O_{ℂ_p}`.

`K₀` consists of algebraic elements, so it lies in `ℚ̄_p`. Extend a Frobenius lift over `ℚ̄_p`
(`exists_padicAlgCl_frobeniusLift`) to `ℂ_p` (`exists_padicComplex_algEquiv_extend`). An element
of `O_{ℂ_p}` is congruent to an element of `ℚ̄_p` modulo the maximal ideal, since `ℚ̄_p` is
dense. -/
theorem exists_padicComplex_frobeniusLift (K₀ : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] K₀] :
    ∃ σ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p], (∀ x ∈ K₀, σ x = x) ∧ (∀ x, ‖σ x‖ = ‖x‖) ∧
      ∃ q : ℕ, 2 ≤ q ∧ ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖σ x - x ^ q‖ < 1 := by
  let ι : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
  let K₁ : IntermediateField ℚ_[p] (PadicAlgCl p) := K₀.comap ι
  -- `K₀` lies in `ℚ̄_p`
  have hK₀ (x : ℂ_[p]) (hx : x ∈ K₀) : ∃ y : PadicAlgCl p, (y : ℂ_[p]) = x := by
    have hint : IsIntegral ℚ_[p] x := (IsIntegral.of_finite ℚ_[p] (⟨x, hx⟩ : K₀)).map K₀.val
    have hh : x ∈ algebraicClosure (PadicAlgCl p) ℂ_[p] :=
      mem_algebraicClosure_iff.mpr (hint.isAlgebraic.tower_top (PadicAlgCl p))
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (algebraicClosure (PadicAlgCl p) ℂ_[p]), IntermediateField.mem_bot] at hh
    exact hh
  have : FiniteDimensional ℚ_[p] K₁ := by
    let f : K₁ →ₗ[ℚ_[p]] K₀ :=
      { toFun := fun y => ⟨ι (y : PadicAlgCl p), y.2⟩
        map_add' := fun a b => Subtype.ext (map_add ι (a : PadicAlgCl p) b)
        map_smul' := fun c a => Subtype.ext (ι.toLinearMap.map_smul c (a : PadicAlgCl p)) }
    refine FiniteDimensional.of_injective f fun a b h => Subtype.ext (ι.injective ?_)
    exact congrArg Subtype.val h
  obtain ⟨σ, hσK, q, hq2, hq⟩ := exists_padicAlgCl_frobeniusLift p K₁
  obtain ⟨τ, hτσ, hτn⟩ := exists_padicComplex_algEquiv_extend σ
  refine ⟨τ, fun x hx => ?_, hτn, q, hq2, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := hK₀ x hx
    rw [hτσ, hσK y hx]
  -- approximate `x` by `y ∈ ℚ̄_p`
  obtain ⟨y, hy⟩ : ∃ y : PadicAlgCl p, ‖x - y‖ < 1 := by
    obtain ⟨y, hy⟩ :=
      Metric.denseRange_iff.mp UniformSpace.Completion.denseRange_coe x 1 one_pos
    exact ⟨y, by rwa [dist_eq_norm] at hy⟩
  have hy1 : ‖(y : ℂ_[p])‖ ≤ 1 := by
    calc ‖(y : ℂ_[p])‖ = ‖x + -(x - y)‖ := by rw [neg_sub, add_sub_cancel]
      _ ≤ max ‖x‖ ‖-(x - y)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le hx (by rw [norm_neg]; exact hy.le)
  have h1 : ‖τ (x - y)‖ < 1 := by rwa [hτn]
  have h2 : ‖τ y - (y : ℂ_[p]) ^ q‖ < 1 := by
    rw [hτσ, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow, ← map_sub,
      ← PadicComplex.coe_eq, PadicComplex.norm_extends]
    exact hq y (by rwa [← PadicComplex.norm_extends])
  have h3 : ‖(y : ℂ_[p]) ^ q - x ^ q‖ < 1 := by
    rw [norm_sub_rev]
    exact (norm_pow_sub_pow_le hx hy1 q).trans_lt hy
  have hsplit : τ x - x ^ q = τ (x - y) + (τ y - (y : ℂ_[p]) ^ q) + ((y : ℂ_[p]) ^ q - x ^ q) := by
    rw [map_sub]
    abel
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h3)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

end SectionConjecture.Standard
