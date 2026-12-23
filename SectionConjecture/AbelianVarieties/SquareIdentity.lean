import SectionConjecture.AbelianVarieties.NeronTate
import SectionConjecture.AbelianVarieties.Cube.Parallelogram
import SectionConjecture.AbelianVarieties.SquareChart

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

open AbVarProd
open scoped MonObj

private theorem square_line {L : A.sch.left.Line}
    (hL : ((GrpObj.inv : A.sch ⟶ A.sch).left.lineMap L).Isomorphic L) :
    ((p₁ * p₂ : (prod A).sch ⟶ A.sch).left.lineMap L *
        (p₁ * p₂⁻¹ : (prod A).sch ⟶ A.sch).left.lineMap L).Isomorphic
      (((p₁ : (prod A).sch ⟶ A.sch).left.lineMap L *
        (p₂ : (prod A).sch ⟶ A.sch).left.lineMap L) ^ 2) := by
  have he : (p₂⁻¹ : (prod A).sch ⟶ A.sch) = p₂ ≫ (GrpObj.inv : A.sch ⟶ A.sch) := by
    rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]
  refine (Parallelogram.pullback_add_sub A L).trans ?_
  rw [he, Over.comp_left, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply, mul_pow, sq, sq,
    ← mul_assoc]
  exact (LineBundle.Isomorphic.refl _).mul (hL.pull _)

private theorem eval_pull {B : AbVar k} (f : B.sch ⟶ A.sch) (z : B.Point K)
    (s : A.sch.left.Raw) :
    (schemePt z).eval (f.left.rawMap s) =
      (schemePt (Additive.ofMul (Additive.toMul z ≫ f) : A.Point K)).eval s := by
  rw [← Scheme.pt.eval_pt]
  rfl

private theorem eval_map {R : Type} [CommRing R] [Algebra k R]
    (e : R →ₐ[k] K) (z : A.Point R) (s : A.sch.left.Raw) :
    (Sp.pt e.toRingHom).eval ((Additive.toMul z).left.rawMap s) =
      (schemePt (A.map e z)).eval s := by
  rw [← Scheme.pt.eval_pt]
  rfl

private theorem raw_pull {B : AbVar k} {R : Type} [CommRing R] [Algebra k R]
    (f : B.sch ⟶ A.sch) (z : B.Point R) (s : A.sch.left.Raw) :
    (Additive.toMul z).left.rawMap (f.left.rawMap s) =
      (Additive.toMul z ≫ f).left.rawMap s := by
  rw [Over.comp_left, Scheme.Hom.comp_rawMap, RingHom.comp_apply]

/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, square identity on a standard
patch. Let the sections `s` of `L` embed `A`, with `[-1]^*L ≅ L`. The theorem of the cube
(`Parallelogram.pullback_add_sub`) gives `m^*L ⊗ d^*L ≅ p₁^*L² ⊗ p₂^*L ⊗ (p₂⁻¹)^*L` on
`A × A`, for the sum `m` and the difference `d`, and `(p₂⁻¹)^*L ≅ p₂^*L` as `L` is symmetric.
On the product of the unit loci of `s j` and `s l`, the products `m^*s_a · d^*s_b`, carried
over by this isomorphism and divided by `p₁^*s_j² · p₂^*s_l²`, generate the unit ideal.
We pull both charts back to `Spec E` using the ratios of the coordinates of `x` and `y`.
The resulting generators of the unit ideal give the identity, with `ζ` the value at
`(x, y)` of the unit comparing the two bundles. -/
theorem exists_square_identity {σ : Type} [Finite σ] {L : A.sch.left.Line}
    {s : σ → A.sch.left.Raw} (hs : L.Generates s) [IsClosedImmersion (prod.lift A.sch.hom hs.hom)]
    (hL : ((GrpObj.inv : A.sch ⟶ A.sch).left.lineMap L).Isomorphic L) (x y : A.Point K) :
    ∃ ζ : K, ζ ≠ 0 ∧ ∀ j l, (schemePt x).eval (s j) ≠ 0 → (schemePt y).eval (s l) ≠ 0 →
      let a := (schemePt x).eval (s j) * (schemePt y).eval (s l)
      let E := (Algebra.adjoin k
        ((fun t => t / a) '' ((valueSpan s x * valueSpan s y : Submodule k K) : Set K))).toSubmodule
      Submodule.span k {ζ} * (valueSpan s (x + y) * valueSpan s (x - y)) * E =
        Submodule.span k {a ^ 2} * E := by
  obtain ⟨u, hu⟩ := LineBundle.isomorphic_iff.mp (square_line hL)
  let ζ := (schemePt (AbVarProd.pt x y)).eval (u : (prod A).sch.left.Raw)
  refine ⟨ζ, (u.isUnit.map (schemePt (AbVarProd.pt x y)).eval).ne_zero, fun j l hj hl ↦ ?_⟩
  let a := (schemePt x).eval (s j) * (schemePt y).eval (s l)
  let E := Algebra.adjoin k
    ((fun t => t / a) '' ((valueSpan s x * valueSpan s y : Submodule k K) : Set K))
  -- The product ratios include the ratios from either factor.
  have hr (i m) : (schemePt x).eval (s i) * (schemePt y).eval (s m) / a ∈ E :=
    Algebra.subset_adjoin ⟨_, Submodule.mul_mem_mul (Submodule.subset_span ⟨i, rfl⟩)
      (Submodule.subset_span ⟨m, rfl⟩), rfl⟩
  obtain ⟨X, hX, h₁⟩ := SquareChart.descend hs x j hj E (fun i ↦ by
    simpa only [a, mul_div_mul_right _ _ hl] using hr i l)
  obtain ⟨Y, hY, h₂⟩ := SquareChart.descend hs y l hl E (fun i ↦ by
    simpa only [a, mul_div_mul_left _ _ hj] using hr j i)
  -- Work over Spec E, where the chosen product section is a frame.
  have ht := ((hs.pull (p₁ * p₂ : (prod A).sch ⟶ A.sch).left).mul
    (hs.pull (p₁ * p₂⁻¹ : (prod A).sch ⟶ A.sch).left)).scale u
  rw [hu] at ht
  have hd := (((hs.reg j).pull (p₁ : (prod A).sch ⟶ A.sch).left).mul
    ((hs.reg l).pull (p₂ : (prod A).sch ⟶ A.sch).left)).pow 2
  let f := (Additive.toMul (AbVarProd.pt X Y)).left
  have hunit : IsUnit (f.rawMap (((p₁ : (prod A).sch ⟶ A.sch).left.rawMap (s j) *
      (p₂ : (prod A).sch ⟶ A.sch).left.rawMap (s l)) ^ 2)) := by
    dsimp only [f]
    rw [map_pow, map_mul, raw_pull p₁ (AbVarProd.pt X Y), raw_pull p₂ (AbVarProd.pt X Y),
      toMul_pt_p₁, toMul_pt_p₂]
    exact (h₁.mul h₂).pow 2
  obtain ⟨r, hr', he⟩ := SquareChart.divide (R := ↥E) (ht.pull f) (hd.pull f) hunit
  refine SquareChart.span_eq E (fun i ↦ (schemePt (x + y)).eval (s i))
    (fun i ↦ (schemePt (x - y)).eval (s i)) ζ (a ^ 2) r hr' ?_
  -- Evaluate the quotient identity along the inclusion E → K.
  intro i m
  have h := congrArg (Sp.pt E.val.toRingHom).eval (he (i, m))
  dsimp only [f] at h
  rw [map_mul (Sp.pt E.val.toRingHom).eval, Sp.eval_raw, Sp.toRingHom_pt,
    eval_map E.val (AbVarProd.pt X Y), eval_map E.val (AbVarProd.pt X Y), map_pt, hX, hY,
    map_mul, map_mul, eval_pull (p₁ * p₂) (AbVarProd.pt x y), pt_add,
    eval_pull (p₁ * p₂⁻¹) (AbVarProd.pt x y), pt_sub, map_pow, map_mul,
    eval_pull p₁ (AbVarProd.pt x y), pt_p₁, eval_pull p₂ (AbVarProd.pt x y), pt_p₂] at h
  exact h

end

end SectionConjecture.AV
