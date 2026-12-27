import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Standard.NormalModelRealize
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Sturdy models of curves

Semistable normal models of curves over a discrete valuation ring, and the sturdy models of
Pop and Stix, *Arithmetic in the fundamental group of a p-adic curve*, arXiv:1111.1354v1, §5.2,
p. 19: every component of the special fibre has genus at least `2`, and two distinct components
meet at most once. A component is recorded by its valuation on the function field (a valuation of
type `1v` in the paper, Appendix A.2.2).

* `NormalModel.IsSemistable`: the closed points of the geometric special fibre are smooth points
  or ordinary double points.
* `NormalModel.IsCentre`: the centre of a valuation of the function field on a model.
* `SturdyModel K M O`: a sturdy model over `O` of the curve over `K` with function field `M`.
* `SturdyModel.through w`: the components through the centre of `w`.

The three statements about these models that §5.2 uses are `SturdyModel.comap_mem_comp`
(automorphisms of the function field permute the components), `SturdyModel.card_through_le_two`
and `SturdyModel.exists_invariant_valuation` (the node on two components carries a valuation
invariant under all automorphisms that preserve the pair).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace SmoothProjCurve.NormalModel

variable {K : Type} [Field K] {X : SmoothProjCurve K} {O : ValuationSubring K}
  (𝒳 : X.NormalModel O) {F : Type} [Field F] [Algebra K F]

/-- **Semistable models.** Every closed point of every geometric special fibre is a smooth point,
with completed local ring `κ⟦t⟧`, or an ordinary double point, with completed local ring
`κ⟦x, y⟧ / (x y)`. Here `κ` runs over the algebraically closed extensions of the residue field of
`O`. In particular the geometric special fibre is reduced (Stacks Project, Tags 0C46, 0C47 and
0C49; semistable curves are treated in Q. Liu, *Algebraic Geometry and Arithmetic Curves*,
Oxford, 2002, §10.3). -/
def IsSemistable : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (φ : O →+* κ), RingHom.ker φ = maximalIdeal O →
    ∀ x : (𝒳.fibre φ).X, IsClosed {x} →
      let R := (𝒳.fibre φ).X.presheaf.stalk x
      Nonempty (AdicCompletion (maximalIdeal R) R ≃+* PowerSeries κ) ∨
        Nonempty (AdicCompletion (maximalIdeal R) R ≃+*
          MvPowerSeries (Fin 2) κ ⧸
            Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)})

/-- `y` is the centre on `𝒳` of the valuation ring `w` of the function field: the generic point
`Spec F → 𝒳` extends to a morphism `Spec w → 𝒳` that maps the closed point to `y`. -/
def IsCentre (η : SAV.spec K F ⟶ X.toOver) (w : ValuationSubring F) (y : 𝒳.sch.left) : Prop :=
  ∃ φ : Spec (.of w) ⟶ 𝒳.sch.left,
    Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ φ = 𝒳.genericPoint η ∧
      φ.base (closedPoint w) = y

end SmoothProjCurve.NormalModel

/-- The valuation of a component of the special fibre restricts to the valuation of the
base. -/
theorem SmoothProjCurve.NormalModel.IsComponentValuation.comap_eq {K : Type} [Field K]
    {X : SmoothProjCurve K} {O : ValuationSubring K} {𝒳 : X.NormalModel O} {F : Type} [Field F]
    [Algebra K F] {η : SAV.spec K F ⟶ X.toOver} {v : ValuationSubring F} {ξ : 𝒳.sch.left}
    (h : 𝒳.IsComponentValuation η v ξ) : v.comap (algebraMap K F) = O := by
  obtain ⟨⟨hξ, -⟩, φ, hφ, rfl, -⟩ := h
  obtain ⟨a, ha⟩ := Spec.map_surjective (φ ≫ 𝒳.sch.hom)
  have h := 𝒳.genericPoint_comp_hom η
  rw [← hφ, Category.assoc, ← ha, ← Spec.map_comp] at h
  have hval (x : O) : ((a.hom x : v) : F) = algebraMap K F x :=
    congr(($(Spec.map_injective h)).hom x)
  have hloc : IsLocalHom a.hom := by
    refine (IsLocalRing.local_hom_TFAE a.hom).out 1 5 |>.mpr ?_
    have h1 : (φ ≫ 𝒳.sch.hom).base (closedPoint v) = closedPoint O := hξ
    rw [← ha] at h1
    exact congrArg PrimeSpectrum.asIdeal h1
  apply le_antisymm
  · intro x hx
    by_contra hxO
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hxO O.zero_mem
    have hy : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hxO
    have hu : IsUnit (a.hom ⟨x⁻¹, hy⟩) := by
      refine .of_mul_eq_one ⟨algebraMap K F x, hx⟩ (Subtype.ext ?_)
      change ((a.hom ⟨x⁻¹, hy⟩ : v) : F) * algebraMap K F x = 1
      rw [hval, ← map_mul, inv_mul_cancel₀ hx0, map_one]
    obtain ⟨z, hz⟩ := (hloc.map_nonunit _ hu).exists_right_inv
    have hz' : x⁻¹ * (z : K) = 1 := congrArg Subtype.val hz
    exact hxO ((inv_mul_eq_one₀ hx0).mp hz' ▸ z.2)
  · intro x hx
    change algebraMap K F x ∈ v
    rw [← hval ⟨x, hx⟩]
    exact (a.hom ⟨x, hx⟩).2

namespace Standard

/-- **A sturdy model** over the discrete valuation ring `O` of `K`, with perfect residue field, of
the smooth projective curve over `K` with function field `M` (Pop–Stix, arXiv:1111.1354v1, §5.2,
p. 19, conditions (i) and (ii); Remark 29 (1), after S. Mochizuki, *The profinite Grothendieck
conjecture for closed hyperbolic curves over number fields*, §2). It is a semistable model such
that

* (i) every component of the special fibre has genus at least `2`. This is the genus of the
  residue field of its valuation over the constants of that field, so of the normalization of the
  component;
* (ii) two distinct components meet in at most one point.

A model with (i) is stable. The components are recorded as the finite set `comp` of their
valuations on `M`. -/
structure SturdyModel (K M : Type) [Field K] [Field M] [Algebra K M] (O : ValuationSubring K) where
  /-- The curve. -/
  X : SmoothProjCurve K
  /-- Its generic point. -/
  η : SAV.spec K M ⟶ X.toOver
  flat : Flat η.left
  mono : Mono η.left
  dvr : IsDiscreteValuationRing O
  perfect : PerfectField (ResidueField O)
  /-- The model. -/
  model : X.NormalModel O
  semistable : model.IsSemistable
  sturdy : ∀ (v : ValuationSubring M) (hv : v.comap (algebraMap K M) = O),
    (∃ ξ, model.IsComponentValuation η v ξ) →
      letI := FundamentalInequality.residueAlgebra hv
      2 ≤ genus (algebraicClosure (ResidueField O) (ResidueField v)) (ResidueField v)
  meet : ∀ ξ ξ', model.IsComponentPoint ξ → model.IsComponentPoint ξ' → ξ ≠ ξ' →
    {y | ξ ⤳ y ∧ ξ' ⤳ y}.Subsingleton
  /-- The valuations of the components of the special fibre. -/
  comp : Finset (ValuationSubring M)
  mem_comp : ∀ v, v ∈ comp ↔ ∃ ξ, model.IsComponentValuation η v ξ

namespace SturdyModel

variable {K M : Type} [Field K] [Field M] [Algebra K M] {O : ValuationSubring K}
  (𝒳 : SturdyModel K M O)

/-- The component valuations restrict to the valuation of the base. -/
theorem comap_eq {v : ValuationSubring M} (hv : v ∈ 𝒳.comp) : v.comap (algebraMap K M) = O :=
  have ⟨_, h⟩ := (𝒳.mem_comp v).mp hv
  h.comap_eq

/-- The component with valuation `v` passes through the centre of the valuation ring `w` on the
model. -/
def PassesThrough (w v : ValuationSubring M) : Prop :=
  ∃ ξ y, 𝒳.model.IsComponentValuation 𝒳.η v ξ ∧ 𝒳.model.IsCentre 𝒳.η w y ∧ ξ ⤳ y

/-- The components (by their valuations) through the centre of the valuation ring `w` on the
model. -/
def through (w : ValuationSubring M) : Finset (ValuationSubring M) :=
  @Finset.filter _ (𝒳.PassesThrough w) (Classical.decPred _) 𝒳.comp

theorem through_subset (w : ValuationSubring M) : 𝒳.through w ⊆ 𝒳.comp :=
  @Finset.filter_subset _ _ (Classical.decPred _) _

theorem mem_through {w v : ValuationSubring M} :
    v ∈ 𝒳.through w ↔ v ∈ 𝒳.comp ∧ 𝒳.PassesThrough w v :=
  @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- **Automorphisms permute the components.** Let `σ` be an automorphism of the function field
that maps the constants to themselves by `τ` and preserves the valuation ring `O`. Then `σ` maps
the valuations of the components of the sturdy model to each other.

This is the action of §5.2 of Pop–Stix, arXiv:1111.1354v1 (Lemma 32, p. 20: "the uniqueness of the
stable model induces an action"). Twisting the structure map of the model by `τ` and its generic
point by `σ` gives another sturdy model of the same curve, whose component valuations are the
preimages under `σ`. Both are stable models, as all components have genus at least `2`, and the
stable model of a curve is unique: P. Deligne and D. Mumford, *The irreducibility of the space of
curves of given genus*, Publ. Math. IHÉS 36 (1969), Lemma 1.12; Stacks Project, Tag 0E97. An
isomorphism of models that is the identity on the
generic fibre identifies the component valuations. -/
theorem comap_mem_comp [CharZero K] (σ : M ≃+* M) (τ : K ≃+* K)
    (hτ : ∀ a, σ (algebraMap K M a) = algebraMap K M (τ a)) (hO : ∀ a, τ a ∈ O ↔ a ∈ O)
    {v : ValuationSubring M} (hv : v ∈ 𝒳.comp) : v.comap (σ : M →+* M) ∈ 𝒳.comp := by
  sorry

/-- **At most two components pass through a point of a semistable model** (Pop–Stix,
arXiv:1111.1354v1, §5.2, p. 19: a point on two components is a node; for the two branches at a
node see Stacks Project, Tag 0C4D). A valuation ring has at most one centre `y`, since the model is
separated. If `y` lies on the special fibre, choose a geometric point over it. The geometric
special fibre is flat over the special fibre, so each component through `y` lies below a component
through that point. The completed local ring there, `κ⟦t⟧` or `κ⟦x, y⟧ / (x y)`, is faithfully
flat over the local ring and has at most two minimal primes. -/
theorem card_through_le_two (w : ValuationSubring M) : (𝒳.through w).card ≤ 2 := by
  sorry

/-- **The invariant valuation at a node.** Let `v ≠ v'` be components of a sturdy model that meet
in the centre of some valuation ring `w`. There is a valuation ring `R` of the function field over
`O` that is preserved by every automorphism preserving the constants, `O` and the pair `{v, v'}`.

This is the use of Lemmas 32 and 33 in Pop–Stix, arXiv:1111.1354v1, §5.2, p. 20, in the form of
valuations. An automorphism as in the statement extends to the model (`comap_mem_comp`) and fixes
the unique common point `y` of the two components (condition (ii)). At a geometric point over `y`
the completed local ring of the model over the strict henselization of `O` is
`Ô⟦x, y⟧ / (x y - a)`, where `a` is a nonzero nonunit (Stacks Project, Tag 0CBX), and `x` and `y` are determined up to order and units. Take the
valuation with `val x = val y = val a / 2`, the minimum of the values of the terms of a reduced
series `∑ aᵢ xⁱ + ∑ bⱼ yʲ`. It does not depend on the choices, so every automorphism that fixes
`y` preserves it, even if it exchanges the two branches. On the fibre over `y` of the minimal
resolution, a chain of projective lines, it is the valuation of the middle component, or that of
the blowup of the middle node. -/
theorem exists_invariant_valuation [CharZero K] {v v' w : ValuationSubring M} (hne : v ≠ v')
    (hv : v ∈ 𝒳.through w) (hv' : v' ∈ 𝒳.through w) :
    ∃ R : ValuationSubring M, R.comap (algebraMap K M) = O ∧
      ∀ (σ : M ≃+* M) (τ : K ≃+* K), (∀ a, σ (algebraMap K M a) = algebraMap K M (τ a)) →
        (∀ a, τ a ∈ O ↔ a ∈ O) →
        (∀ u, u = v ∨ u = v' → u.comap (σ : M →+* M) = v ∨ u.comap (σ : M →+* M) = v') →
        R.comap (σ : M →+* M) = R := by
  sorry

end SturdyModel

end Standard

end SectionConjecture
