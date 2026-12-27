import SectionConjecture.Curves.Pi1

/-!
# Resolution of nonsingularities

The theorem of Mochizuki and Tsujimura on the components of the special fibres of étale
covers of a `p`-adic hyperbolic curve, for proper curves and in the language of valuations of
function fields. It is an input of *The p-adic section conjecture* (6 October 2026), §4,
`lem:etale-collars`.

A component of the special fibre of a normal model is given by its generic point: a valuation
of the function field of the curve that extends the one of the constants and whose residue
field, the function field of the component, is transcendental over that of the constants. Over
an algebraic closure the normalized component is a smooth proper curve, and its genus is
`residueGenus`.
-/

noncomputable section

namespace SectionConjecture

/-- The genus of the residue field of the valuation ring `O` of `L` over the residue field of
its restriction to `C`, for a field homomorphism `f : C → L`. For the generic point of a
component of the special fibre of a curve with function field `L` over the algebraically
closed valued field `C`, this is the genus of the normalization of the component. -/
def residueGenus {C L : Type} [Field C] [Field L] (f : C →+* L) (O : ValuationSubring L) : ℕ :=
  let φ : O.comap f →+* O := (f.comp (O.comap f).subtype).codRestrict O fun c ↦ c.2
  have : IsLocalHom φ := ⟨fun c hc ↦ by
    obtain ⟨d, hd⟩ := hc.exists_right_inv
    have hd' : f c * (d : L) = 1 := congrArg Subtype.val hd
    have hc0 : (c : C) ≠ 0 := by
      intro h
      rw [h, map_zero, zero_mul] at hd'
      exact zero_ne_one hd'
    have hi : (c : C)⁻¹ ∈ O.comap f := by
      change f (c : C)⁻¹ ∈ O
      rw [map_inv₀, inv_eq_of_mul_eq_one_right hd']
      exact d.2
    exact IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ hc0))⟩
  let := (IsLocalRing.ResidueField.map φ).toAlgebra
  genus (IsLocalRing.ResidueField (O.comap f)) (IsLocalRing.ResidueField O)

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The inclusion of the constants `k̄` in an extension of the geometric function field. -/
def constantsHom (Y : IntermediateField (IntermediateField.adjoin F (Kbar k F : Set (Ω F))) (Ω F)) :
    Kbar k F →+* Y :=
  (algebraMap (Kbar k F) (Ω F)).codRestrict Y fun c ↦
    Y.algebraMap_mem ⟨c, IntermediateField.subset_adjoin F _ c.2⟩

namespace Standard

/-- **Standard result.** **Resolution of nonsingularities** for proper curves over `p`-adic
local fields: S. Mochizuki, S. Tsujimura, *Resolution of Nonsingularities, Point-theoreticity,
and Metric-admissibility for `p`-adic Hyperbolic Curves*, RIMS Preprint 1974 (June 2023),
Theorem A (= Theorem 2.17) for the set `Σ` of all primes, in the form of Definition 2.2 (vii)
and Remark 2.2.2. Let `X` be a proper curve of genus at least two over a
finite extension `k` of `ℚ_p`, with function field `F`, and let `V` be a rank-one valuation
over `ℤ_p` of an algebraic closure of `F`, whose residue field is transcendental over that of
the constants: `z` is integral, and its residue differs from that of every constant. Then `X_k̄`
has a finite étale cover, with function field `Y`, such that `V` restricts on `Y` to the
generic point of a component of genus at least two of the special fibre of the stable model.

The reference concerns the curve over a finite extension `k'` of `k` in `k̄`, and a discrete
residue-transcendental valuation of its function field. The restriction of `V` to `F k'` is
one: its residue field is transcendental over that of `k'`, as the residue field of `V` is
algebraic over it; and for `f` in `F k'` with transcendental residue it restricts to the
Gauss valuation of `k'(f)`, which is discrete, while `F k'` is finite over `k'(f)`. The cover
of the reference is Galois, so its group permutes the prolongations of this valuation
transitively, and it acts on the stable model. Hence the restriction of the given `V` is
also the generic point of a component, of the same genus. The genus at least two is Remark
2.2.2 (pass to an admissible cover of the stable model), which applies as `Σ` contains a
prime other than `p`. The residue field of the restriction of `V` to the function field over
`k̄` is the function field of a component of the geometric special fibre.

We searched for a Lean proof in this project, Mathlib, openai/math, TauCeti, Stacks and
`tempered-fundamental-groups` ("nonsingularities", "stable model", "stable reduction",
"semistable") and found none. This needs further decomposition. -/
theorem exists_etale_two_le_residueGenus (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (V : ValuationSubring (Ω F))
    (hV : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ V)
    (hp : (p : Ω F)⁻¹ ∉ V) (hr : IsCoatom V)
    (z : Ω F) (hz : z ∈ V) (hzc : ∀ c : Kbar k F, z - c ∉ V.nonunits) :
    ∃ Y : IntermediateField (IntermediateField.adjoin F (Kbar k F : Set (Ω F))) (Ω F),
      FiniteDimensional (IntermediateField.adjoin F (Kbar k F : Set (Ω F))) Y ∧
      (∀ (P : Place k F) (U : ValuationSubring (Ω F)), LiesOver k F U P →
        ∀ y ∈ Y, ∃ a : IntermediateField.adjoin F (Kbar k F : Set (Ω F)),
          U.valuation y = U.valuation (a : Ω F)) ∧
      2 ≤ residueGenus (constantsHom Y) (V.comap (algebraMap Y (Ω F))) := by
  sorry

end Standard

end SectionConjecture
