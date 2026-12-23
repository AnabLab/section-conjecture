import SectionConjecture.AbelianVarieties.NeronTate

/-!
# The square identity of a symmetric projective embedding

Proposition 11.1 (`prop:kummer2`), `eq:qform6`. Let the sections `s` of a symmetric line
bundle `L` embed an abelian variety `A` in projective space. The theorem of the cube gives
`m^*L ⊗ d^*L ≅ p₁^*L² ⊗ p₂^*L²` on `A × A`, where `m` is the sum and `d` the difference.
On each standard patch this compares the values of `s` at `x + y` and `x - y` with the
squares of the values at `x` and `y`, up to one scalar `ζ`.

* `AV.valueSpan`: the span of the values of a family of sections at a point.
* `AV.exists_square_identity`: the identity on each standard patch.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {A : AbVar k} {K : Type} [Field K] [Algebra k K]

/-- The `k`-linear span of the values of a family of sections at a `K`-point. -/
def valueSpan {σ : Type} (s : σ → A.sch.left.Raw) (x : A.Point K) : Submodule k K :=
  Submodule.span k (Set.range fun m => (schemePt x).eval (s m))

/-- **Open.** Proposition 11.1 (`prop:kummer2`), `eq:qform6`, square identity on a standard
patch. Let the sections `s` of `L` embed `A`, with `[-1]^*L ≅ L`. The theorem of the cube
(`Parallelogram.pullback_add_sub`) gives `m^*L ⊗ d^*L ≅ p₁^*L² ⊗ p₂^*L ⊗ (p₂⁻¹)^*L` on
`A × A`, for the sum `m` and the difference `d`, and `(p₂⁻¹)^*L ≅ p₂^*L` as `L` is symmetric.
On the product of the unit loci of `s j` and `s l`, the products `m^*s_a · d^*s_b`, carried
over by this isomorphism and divided by `p₁^*s_j² · p₂^*s_l²`, generate the unit ideal.
The ratios generate the ring of this product, so evaluation at `(x, y)` maps it onto the
algebra `E` of values of the ratios. This gives the identity, with `ζ` the value at `(x, y)`
of the unit comparing the two bundles.
This step needs further decomposition. -/
theorem exists_square_identity {σ : Type} [Finite σ] {L : A.sch.left.Line}
    {s : σ → A.sch.left.Raw} (hs : L.Generates s) [IsClosedImmersion (prod.lift A.sch.hom hs.hom)]
    (hL : ((GrpObj.inv : A.sch ⟶ A.sch).left.lineMap L).Isomorphic L) (x y : A.Point K) :
    ∃ ζ : K, ζ ≠ 0 ∧ ∀ j l, (schemePt x).eval (s j) ≠ 0 → (schemePt y).eval (s l) ≠ 0 →
      let a := (schemePt x).eval (s j) * (schemePt y).eval (s l)
      let E := (Algebra.adjoin k
        ((fun t => t / a) '' ((valueSpan s x * valueSpan s y : Submodule k K) : Set K))).toSubmodule
      Submodule.span k {ζ} * (valueSpan s (x + y) * valueSpan s (x - y)) * E =
        Submodule.span k {a ^ 2} * E := by
  sorry

end

end SectionConjecture.AV
