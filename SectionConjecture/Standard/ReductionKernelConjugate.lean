import SectionConjecture.AbelianVarieties.ReductionMod
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Foundations.CpExtensions

/-!
# Points reducing to zero are stable under continuous automorphisms of `ℂ_p`

Draft §4, `splitlocal.tex` l.344–345 ("by Galois invariance") and l.352–356 ("by functoriality
and uniqueness there"): for `B/k` with a good model `𝒜` over `O_E`, `E/k` finite, the points of
`B(ℂ_p)` reducing to zero modulo `p^n` on `𝒜` form a subgroup stable under `Aut_cont(ℂ_p/k)`.
-/

noncomputable section

namespace SectionConjecture

open CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- **Standard result.** (uniqueness of good models). Let `k/ℚ_p` be finite, `k ⊆ ℂ_p`, `B/k` an
abelian variety, `E/k` finite inside `ℂ_p` and `𝒜` an abelian scheme over `O_E` with generic
fibre `B_E`. If `y ∈ B(ℂ_p)` reduces to zero modulo `p^n` on `𝒜` and `σ` is an isometric
(equivalently continuous) automorphism of `ℂ_p/k`, then `σ(y)` reduces to zero modulo `p^n` on
`𝒜`.

Proof: `σ` preserves `O_{ℂ_p}` and `p^n O_{ℂ_p}`, and carries `𝒜` to the abelian scheme
`σ𝒜 = 𝒜 ⊗_{O_E, σ} O_{σE}` with generic fibre `B_{σE}`; transport of structure shows that `σ(y)`
reduces to zero modulo `p^n` on `σ𝒜`. Over the ring of integers `O_L` of the compositum
`L = E · σE`, both `𝒜_{O_L}` and `(σ𝒜)_{O_L}` are abelian schemes with generic fibre `B_L`, hence
Néron models of `B_L`, and the identity of `B_L` extends to an isomorphism between them
(S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, §1.2, Proposition 8 and the
uniqueness in §1.2, Definition 1; G. Faltings and C.-L. Chai, *Degeneration of Abelian
Varieties*, Ch. I, Proposition 2.7). Reduction of `ℂ_p`-points modulo `p^n` through `O_E → O_L`
or `O_{σE} → O_L` is reduction on these base changes, so the two kernels agree.

Searched Mathlib, TauCeti and openai/math: openai/math has
`AbelianScheme.HomExtension.neron_extension_of_abelian_hom` (homomorphisms of generic fibres of
abelian schemes extend). This project has base change of good models of curves
(`SmoothProjCurve.GoodModel.baseChange`) but not of abelian varieties, which the argument
needs. -/
theorem Standard.reductionMod_map_eq_zero [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [IsScalarTower ℚ_[p] k ℂ_[p]] (B : SAV.AbVar k) (E : IntermediateField k ℂ_[p])
    (hE : FiniteDimensional k E) (𝒜 : (B.baseChange E).GoodModel (intSubring p E)) (n : ℕ)
    (σ : ℂ_[p] ≃ₐ[k] ℂ_[p]) (hσ : ∀ z, ‖σ z‖ = ‖z‖) {y : (B.baseChange E).Point ℂ_[p]}
    (hy : 𝒜.reductionMod (W := PadicComplexInt p) rfl
      (Ideal.span {(p : PadicComplexInt p) ^ n}) y = 0) :
    𝒜.reductionMod (W := PadicComplexInt p) rfl (Ideal.span {(p : PadicComplexInt p) ^ n})
      ((AV.baseChangePointEquiv B ℂ_[p]).symm
        (B.map (σ : ℂ_[p] →ₐ[k] ℂ_[p]) (AV.baseChangePointEquiv B ℂ_[p] y))) = 0 := by
  sorry

end SectionConjecture
