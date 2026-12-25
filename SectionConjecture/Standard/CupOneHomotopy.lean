import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.GradedComm

/-!
# Steenrod's cup-one product and graded commutativity in every bidegree

Let `P : TopPairing X Y Z` be a coefficient pairing of topological representations of a
topological group `G`. TauCeti proves graded commutativity of the cup product,
`a ⌣_P b = (-1)^{mn} (b ⌣_{P.flip} a)`, when the first degree is `0` or `1`
(`Cup/GradedComm.lean`). This file proves it whenever both degrees are positive, through
Steenrod's cup-one product of a `(p + 1)`-cochain `a` and a `(q + 1)`-cochain `b`, the
`(p + q + 1)`-cochain

```text
(a ∪₁ b) (g₀, …, g_{p+q+1}) = ∑_{i=0}^{p} ± μ (a (g₀, …, gᵢ, g_{i+q+1}, …, g_{p+q+1}))
                                               (b (gᵢ, …, g_{i+q+1})).
```

On Mathlib's curried coinduction resolution it is the recursion on the first vertex

```text
(a ∪₁ b) g = (b g) ⌣ᵒᵖ (a g) + (-1)^q ((a g) ∪₁ b),
```

whose first term is the opposite Alexander–Whitney product, and whose second term is absent when
`p = 0`; in that case `a ∪₁ b` is TauCeti's `TauCeti.TopPairing.cupOneLeft`. Its differential is
(`SectionConjecture.Standard.d_resolutionCupOne`)

```text
d (a ∪₁ b) = -(-1)^{(q+1)p} (a ⌣ b) + (-1)^{q+1} (b ⌣ᵒᵖ a)
               + (-1)^q ((d a) ∪₁ b) + a ∪₁ (d b),
```

so for cocycles `a ⌣ b - (-1)^{(p+1)(q+1)} (b ⌣ᵒᵖ a)` is a coboundary. Each value of `a ∪₁ b` is
built from the jointly continuous Alexander–Whitney pairing, so the cup-one product is a
continuous cochain, and it is equivariant, so it restricts to homogeneous cochains.

## Main definitions

* `SectionConjecture.Standard.resolutionCupOne`: the cup-one product on the coinduction
  resolution, with explicit total degree.
* `SectionConjecture.Standard.homogeneousCupOne`: the cup-one product of homogeneous cochains.

## Main results

* `SectionConjecture.Standard.d_resolutionCupOne`: the coboundary formula for the cup-one product.
* `SectionConjecture.Standard.cup_succ_succ_eq_signed_flip`: graded commutativity of the cup
  product on continuous cohomology in every bidegree `(p + 1, q + 1)`.

## References

* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. 48 (1947),
  290–320, for the `∪₁` product and its coboundary formula.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter I, §4, Proposition 1.4.4.
-/

namespace SectionConjecture.Standard

open CategoryTheory ContRepresentation TopRep ContinuousMap TauCeti _root_.ContinuousCohomology

universe u v w

variable {R : Type u} [CommRing R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{max v w} R G} (P : TopPairing X Y Z)

/-! ### The cup-one product on the resolution -/

/-- **Steenrod's cup-one product on the coinduction resolution**, with explicit total degree: an
element `a` of `TopRep.resolutionX X (p + 2)` (a `(p + 1)`-cochain) and an element `b` of
`TopRep.resolutionX Y (q + 2)` (a `(q + 1)`-cochain) give an element of
`TopRep.resolutionX Z (k + 2)` (a `(p + q + 1)`-cochain), for `k = q + p`. The recursion on the
first vertex is `(a ∪₁ b) g = (b g) ⌣ᵒᵖ (a g) + (-1)^q ((a g) ∪₁ b)`, where `⌣ᵒᵖ` is the
Alexander–Whitney pairing of `P.flip`; for `p = 0` only the first term is present. Each value is
continuous because the Alexander–Whitney pairing is jointly continuous, and the map is jointly
continuous in `(a, b)`, which the recursion needs. -/
def resolutionCupOne : (p q k : ℕ) → k = q + p →
    C((TopRep.resolutionX X (p + 2)).V × (TopRep.resolutionX Y (q + 2)).V,
      (TopRep.resolutionX Z (k + 2)).V)
  | 0, q, k, hk =>
    ⟨fun x ↦ (P.flip.resolutionCup q 0 k (by omega)).comp (x.2.prodMk x.1),
      (continuous_postcomp _).comp (ContinuousMap.continuous_prodMk.comp continuous_swap)⟩
  | p + 1, q, k + 1, hk =>
    (⟨fun x ↦ (P.flip.resolutionCup q (p + 1) (k + 1) (by omega)).comp (x.2.prodMk x.1),
        (continuous_postcomp _).comp (ContinuousMap.continuous_prodMk.comp continuous_swap)⟩ +
      (-1 : R) ^ q • ⟨fun x ↦ (resolutionCupOne p q k (by omega)).comp
          (x.1.prodMk (const G x.2)),
        (continuous_postcomp _).comp ContinuousMap.continuous_prodMk_const_right⟩ :
      C((TopRep.resolutionX X (p + 3)).V × (TopRep.resolutionX Y (q + 2)).V,
        C(G, (TopRep.resolutionX Z (k + 2)).V)))
  | _ + 1, _, 0, hk => absurd hk (by omega)

/-- The cup-one product of a one-cochain, at a first vertex `g`: the opposite Alexander–Whitney
product `(b g) ⌣ᵒᵖ (a g)`. -/
theorem resolutionCupOne_zero_apply {q k : ℕ} (hk : k = q + 0)
    (a : C(G, (TopRep.resolutionX X 1).V)) (b : C(G, (TopRep.resolutionX Y (q + 1)).V))
    (g : G) :
    (resolutionCupOne P 0 q k hk (a, b) : C(G, (TopRep.resolutionX Z (k + 1)).V)) g =
      P.flip.resolutionCup q 0 k (by omega) (b g, a g) := by
  rw [resolutionCupOne]
  rfl

/-- The recursion of the cup-one product on the first vertex:
`(a ∪₁ b) g = (b g) ⌣ᵒᵖ (a g) + (-1)^q ((a g) ∪₁ b)`. -/
theorem resolutionCupOne_succ_apply {p q k : ℕ} (hk : k + 1 = q + (p + 1))
    (a : C(G, (TopRep.resolutionX X (p + 2)).V)) (b : C(G, (TopRep.resolutionX Y (q + 1)).V))
    (g : G) :
    (resolutionCupOne P (p + 1) q (k + 1) hk (a, b) :
        C(G, (TopRep.resolutionX Z (k + 2)).V)) g =
      P.flip.resolutionCup q (p + 1) (k + 1) (by omega) (b g, a g) +
        (-1 : R) ^ q • resolutionCupOne P p q k (by omega) (a g, b) := by
  rw [resolutionCupOne]
  rfl

/-- The opposite Alexander–Whitney product of `b` with a constant zero-cochain `x` pairs `x` with
every value of `b`. -/
theorem flip_resolutionCup_d_zero : ∀ (n k : ℕ) (hk : k = 0 + n) (x : X.V)
    (b : (TopRep.resolutionX Y (n + 1)).V),
    P.flip.resolutionCup n 0 k hk (b, (TopRep.d X 0).hom x) =
      P.pointwise (n + 1) (k + 1) (by omega) (x, b)
  | 0, 0, _, x, b => ContinuousMap.ext fun g ↦ by
    rw [P.flip.resolutionCup_zero_apply, P.flip.pointwise_zero_apply, P.pointwise_succ_apply,
      P.pointwise_zero_apply, TopPairing.flip_bil]
    rfl
  | n + 1, k + 1, hk, x, b => ContinuousMap.ext fun g ↦ by
    rw [P.flip.resolutionCup_succ_apply, P.pointwise_succ_apply]
    exact flip_resolutionCup_d_zero n k (by omega) x (b g)

/-- The cup-one product on the resolution is additive in its first argument. -/
theorem resolutionCupOne_add_left : ∀ (p q k : ℕ) (hk : k = q + p)
    (a a' : (TopRep.resolutionX X (p + 2)).V) (b : (TopRep.resolutionX Y (q + 2)).V),
    resolutionCupOne P p q k hk (a + a', b) =
      resolutionCupOne P p q k hk (a, b) + resolutionCupOne P p q k hk (a', b)
  | 0, q, k, hk, a, a', b => ContinuousMap.ext fun g ↦ by
    rw [ContinuousMap.add_apply, resolutionCupOne_zero_apply, resolutionCupOne_zero_apply,
      resolutionCupOne_zero_apply, ContinuousMap.add_apply, P.flip.resolutionCup_add_right]
  | p + 1, q, k + 1, hk, a, a', b => ContinuousMap.ext fun g ↦ by
    rw [ContinuousMap.add_apply, resolutionCupOne_succ_apply, resolutionCupOne_succ_apply,
      resolutionCupOne_succ_apply, ContinuousMap.add_apply, P.flip.resolutionCup_add_right,
      resolutionCupOne_add_left p q k (by omega) (a g) (a' g) b, smul_add]
    abel

/-- The cup-one product on the resolution is `R`-linear in its first argument. -/
theorem resolutionCupOne_smul_left : ∀ (p q k : ℕ) (hk : k = q + p) (r : R)
    (a : (TopRep.resolutionX X (p + 2)).V) (b : (TopRep.resolutionX Y (q + 2)).V),
    resolutionCupOne P p q k hk (r • a, b) = r • resolutionCupOne P p q k hk (a, b)
  | 0, q, k, hk, r, a, b => ContinuousMap.ext fun g ↦ by
    rw [ContinuousMap.smul_apply, resolutionCupOne_zero_apply, resolutionCupOne_zero_apply,
      ContinuousMap.smul_apply, P.flip.resolutionCup_smul_right]
  | p + 1, q, k + 1, hk, r, a, b => ContinuousMap.ext fun g ↦ by
    rw [ContinuousMap.smul_apply, resolutionCupOne_succ_apply, resolutionCupOne_succ_apply,
      ContinuousMap.smul_apply, P.flip.resolutionCup_smul_right,
      resolutionCupOne_smul_left p q k (by omega) r (a g) b, smul_add, smul_comm r]

/-- The cup-one product on the resolution is additive in its second argument. -/
theorem resolutionCupOne_add_right : ∀ (p q k : ℕ) (hk : k = q + p)
    (a : (TopRep.resolutionX X (p + 2)).V) (b b' : (TopRep.resolutionX Y (q + 2)).V),
    resolutionCupOne P p q k hk (a, b + b') =
      resolutionCupOne P p q k hk (a, b) + resolutionCupOne P p q k hk (a, b')
  | 0, q, k, hk, a, b, b' => ContinuousMap.ext fun g ↦ by
    rw [ContinuousMap.add_apply, resolutionCupOne_zero_apply, resolutionCupOne_zero_apply,
      resolutionCupOne_zero_apply, ContinuousMap.add_apply, P.flip.resolutionCup_add_left]
  | p + 1, q, k + 1, hk, a, b, b' => ContinuousMap.ext fun g ↦ by
    rw [ContinuousMap.add_apply, resolutionCupOne_succ_apply, resolutionCupOne_succ_apply,
      resolutionCupOne_succ_apply, ContinuousMap.add_apply, P.flip.resolutionCup_add_left,
      resolutionCupOne_add_right p q k (by omega) (a g) b b', smul_add]
    abel

/-- The cup-one product on the resolution is `R`-linear in its second argument. -/
theorem resolutionCupOne_smul_right : ∀ (p q k : ℕ) (hk : k = q + p) (r : R)
    (a : (TopRep.resolutionX X (p + 2)).V) (b : (TopRep.resolutionX Y (q + 2)).V),
    resolutionCupOne P p q k hk (a, r • b) = r • resolutionCupOne P p q k hk (a, b)
  | 0, q, k, hk, r, a, b => ContinuousMap.ext fun g ↦ by
    rw [ContinuousMap.smul_apply, resolutionCupOne_zero_apply, resolutionCupOne_zero_apply,
      ContinuousMap.smul_apply, P.flip.resolutionCup_smul_left]
  | p + 1, q, k + 1, hk, r, a, b => ContinuousMap.ext fun g ↦ by
    rw [ContinuousMap.smul_apply, resolutionCupOne_succ_apply, resolutionCupOne_succ_apply,
      ContinuousMap.smul_apply, P.flip.resolutionCup_smul_left,
      resolutionCupOne_smul_right p q k (by omega) r (a g) b, smul_add, smul_comm r]

/-- The cup-one product on the resolution preserves subtraction in its first argument. -/
theorem resolutionCupOne_sub_left (p q k : ℕ) (hk : k = q + p)
    (a a' : (TopRep.resolutionX X (p + 2)).V) (b : (TopRep.resolutionX Y (q + 2)).V) :
    resolutionCupOne P p q k hk (a - a', b) =
      resolutionCupOne P p q k hk (a, b) - resolutionCupOne P p q k hk (a', b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, resolutionCupOne_add_left, ← neg_one_smul R a',
    resolutionCupOne_smul_left, neg_one_smul]

/-- The cup-one product on the resolution vanishes when its first argument is zero. -/
theorem resolutionCupOne_zero_left (p q k : ℕ) (hk : k = q + p)
    (b : (TopRep.resolutionX Y (q + 2)).V) :
    resolutionCupOne P p q k hk (0, b) = 0 := by
  rw [← zero_smul R (0 : (TopRep.resolutionX X (p + 2)).V), resolutionCupOne_smul_left,
    zero_smul]

/-- The cup-one product on the resolution vanishes when its second argument is zero. -/
theorem resolutionCupOne_zero_right (p q k : ℕ) (hk : k = q + p)
    (a : (TopRep.resolutionX X (p + 2)).V) :
    resolutionCupOne P p q k hk (a, 0) = 0 := by
  rw [← zero_smul R (0 : (TopRep.resolutionX Y (q + 2)).V), resolutionCupOne_smul_right,
    zero_smul]

/-- **The cup-one product on the resolution is equivariant.** -/
theorem resolutionCupOne_ρ : ∀ (p q k : ℕ) (hk : k = q + p) (g : G)
    (a : (TopRep.resolutionX X (p + 2)).V) (b : (TopRep.resolutionX Y (q + 2)).V),
    resolutionCupOne P p q k hk
        ((TopRep.resolutionX X (p + 2)).ρ g a, (TopRep.resolutionX Y (q + 2)).ρ g b) =
      (TopRep.resolutionX Z (k + 2)).ρ g (resolutionCupOne P p q k hk (a, b))
  | 0, q, k, hk, g, a, b => ContinuousMap.ext fun h ↦ by
    rw [resolutionCupOne_zero_apply, TopRep.resolutionX_succ_ρ_apply_apply,
      TopRep.resolutionX_succ_ρ_apply_apply, TopRep.resolutionX_succ_ρ_apply_apply,
      resolutionCupOne_zero_apply]
    exact P.flip.resolutionCup_ρ q 0 k (by omega) g (b (g⁻¹ * h)) (a (g⁻¹ * h))
  | p + 1, q, k + 1, hk, g, a, b => ContinuousMap.ext fun h ↦ by
    rw [resolutionCupOne_succ_apply, TopRep.resolutionX_succ_ρ_apply_apply,
      TopRep.resolutionX_succ_ρ_apply_apply, TopRep.resolutionX_succ_ρ_apply_apply,
      resolutionCupOne_succ_apply, resolutionCupOne_ρ p q k (by omega) g, map_add, map_smul,
      P.flip.resolutionCup_ρ]

/-! ### The coboundary formula -/

omit [TopologicalSpace R] in
/-- `(-1)^q (-1)^q = 1`. -/
private theorem neg_one_pow_mul_self (q : ℕ) : (-1 : R) ^ q * (-1 : R) ^ q = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The coboundary formula for the cup-one product of a one-cochain `a`: the case `p = 0` of
`SectionConjecture.Standard.d_resolutionCupOne`. -/
private theorem d_resolutionCupOne_zero (q k : ℕ) (hk : k = q + 0)
    (a : (TopRep.resolutionX X 2).V) (b : (TopRep.resolutionX Y (q + 2)).V) :
    (TopRep.d Z (k + 2)).hom (resolutionCupOne P 0 q k hk (a, b)) =
      -((-1 : R) ^ ((q + 1) * 0) • P.resolutionCup 1 (q + 1) (k + 2) (by omega) (a, b)) +
        (-1 : R) ^ (q + 1) • P.flip.resolutionCup (q + 1) 1 (k + 2) (by omega) (b, a) +
        (-1 : R) ^ q • resolutionCupOne P 1 q (k + 1) (by omega) ((TopRep.d X 2).hom a, b) +
        resolutionCupOne P 0 (q + 1) (k + 1) (by omega) (a, (TopRep.d Y (q + 2)).hom b) := by
  apply ContinuousMap.ext
  intro g
  have ha' : (TopRep.d X 1).hom (a g) = a - ((TopRep.d X 2).hom a) g := by
    rw [TopRep.hom_d_succ_apply_apply, sub_sub_cancel]
  have hb' : (TopRep.d Y (q + 1)).hom (b g) = b - ((TopRep.d Y (q + 2)).hom b) g := by
    rw [TopRep.hom_d_succ_apply_apply, sub_sub_cancel]
  -- the endpoint identity: `a ∪₁ b - b ⌣ᵒᵖ (a g) = -((a g) ⌣ b) + (d a) g ∪₁ b`
  have hbase : resolutionCupOne P 0 q k hk (a, b) -
      P.flip.resolutionCup (q + 1) 0 (k + 1) (by omega) (b, a g) =
      -P.resolutionCup 0 (q + 1) (k + 1) (by omega) (a g, b) +
        resolutionCupOne P 0 q k hk (((TopRep.d X 2).hom a) g, b) := by
    apply ContinuousMap.ext
    intro h
    have hda : (((TopRep.d X 2).hom a) g : C(G, C(G, X.V))) h =
        a h - a g + (TopRep.d X 0).hom (a g h) := by
      rw [TopRep.hom_d_succ_apply_apply, ContinuousMap.sub_apply,
        TopRep.hom_d_succ_apply_apply]
      abel
    rw [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.neg_apply,
      resolutionCupOne_zero_apply, resolutionCupOne_zero_apply, P.flip.resolutionCup_succ_apply,
      P.resolutionCup_zero_apply, ← P.flip.resolutionCup_sub_right, hda,
      P.flip.resolutionCup_add_right, flip_resolutionCup_d_zero]
    abel
  rw [TopRep.hom_d_succ_apply_apply, resolutionCupOne_zero_apply, P.flip.resolutionCup_leibniz,
    ha', hb', P.flip.resolutionCup_sub_left, P.flip.resolutionCup_sub_right,
    ContinuousMap.add_apply, ContinuousMap.add_apply, ContinuousMap.add_apply,
    ContinuousMap.neg_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, P.resolutionCup_succ_apply, P.flip.resolutionCup_succ_apply,
    resolutionCupOne_succ_apply, resolutionCupOne_zero_apply]
  linear_combination (norm := module) hbase -
    neg_one_pow_mul_self (R := R) q • resolutionCupOne P 0 q k hk (((TopRep.d X 2).hom a) g, b)

/-- **The coboundary formula for Steenrod's cup-one product** on the coinduction resolution: for
a `(p + 1)`-cochain `a` and a `(q + 1)`-cochain `b`,
`d (a ∪₁ b) = -(-1)^{(q+1)p} (a ⌣ b) + (-1)^{q+1} (b ⌣ᵒᵖ a) + (-1)^q ((d a) ∪₁ b) + a ∪₁ (d b)`.
For cocycles the last two terms vanish, so `a ⌣ b` and `(-1)^{(p+1)(q+1)} (b ⌣ᵒᵖ a)` differ by a
coboundary. -/
theorem d_resolutionCupOne : ∀ (p q k : ℕ) (hk : k = q + p)
    (a : (TopRep.resolutionX X (p + 2)).V) (b : (TopRep.resolutionX Y (q + 2)).V),
    (TopRep.d Z (k + 2)).hom (resolutionCupOne P p q k hk (a, b)) =
      -((-1 : R) ^ ((q + 1) * p) • P.resolutionCup (p + 1) (q + 1) (k + 2) (by omega) (a, b)) +
        (-1 : R) ^ (q + 1) • P.flip.resolutionCup (q + 1) (p + 1) (k + 2) (by omega) (b, a) +
        (-1 : R) ^ q • resolutionCupOne P (p + 1) q (k + 1) (by omega)
          ((TopRep.d X (p + 2)).hom a, b) +
        resolutionCupOne P p (q + 1) (k + 1) (by omega) (a, (TopRep.d Y (q + 2)).hom b)
  | 0, q, k, hk, a, b => d_resolutionCupOne_zero P q k hk a b
  | p + 1, q, k + 1, hk, a, b => ContinuousMap.ext fun g ↦ by
    have ha' : (TopRep.d X (p + 1 + 1)).hom (a g) = a - ((TopRep.d X (p + 1 + 2)).hom a) g := by
      rw [TopRep.hom_d_succ_apply_apply, sub_sub_cancel]
    have hb' : (TopRep.d Y (q + 1)).hom (b g) = b - ((TopRep.d Y (q + 2)).hom b) g := by
      rw [TopRep.hom_d_succ_apply_apply, sub_sub_cancel]
    rw [TopRep.hom_d_succ_apply_apply, resolutionCupOne_succ_apply, map_add, map_smul,
      P.flip.resolutionCup_leibniz, d_resolutionCupOne p q k (by omega) (a g) b, ha', hb',
      P.flip.resolutionCup_sub_left, P.flip.resolutionCup_sub_right, resolutionCupOne_sub_left,
      ContinuousMap.add_apply, ContinuousMap.add_apply, ContinuousMap.add_apply,
      ContinuousMap.neg_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
      ContinuousMap.smul_apply, P.resolutionCup_succ_apply, P.flip.resolutionCup_succ_apply,
      resolutionCupOne_succ_apply, resolutionCupOne_succ_apply]
    linear_combination (norm := module) neg_one_pow_mul_self (R := R) q •
      (P.flip.resolutionCup (q + 1) (p + 1) (k + 2) (by omega) (b, a g) -
        resolutionCupOne P (p + 1) q (k + 1) hk (a, b))

/-! ### The cup-one product of homogeneous cochains -/

/-- **Steenrod's cup-one product of homogeneous cochains**, as an `R`-bilinear map from
`(p + 1)`-cochains of `X` and `(q + 1)`-cochains of `Y` to `(p + q + 1)`-cochains of `Z`: the
cup-one product of the underlying elements of the resolution, which is invariant by
equivariance. -/
def homogeneousCupOne (p q : ℕ) :
    (TopRep.homogeneousCochains X).X (p + 1) →ₗ[R] (TopRep.homogeneousCochains Y).X (q + 1) →ₗ[R]
      (TopRep.homogeneousCochains Z).X (p + q + 1) :=
  LinearMap.mk₂ R
    (fun a b ↦ ⟨resolutionCupOne P p q (p + q) (Nat.add_comm p q) (a.1, b.1), fun g ↦ by
      rw [← resolutionCupOne_ρ, a.2 g, b.2 g]⟩)
    (fun a a' b ↦ Subtype.ext (resolutionCupOne_add_left P p q _ _ a.1 a'.1 b.1))
    (fun r a b ↦ Subtype.ext (resolutionCupOne_smul_left P p q _ _ r a.1 b.1))
    (fun a b b' ↦ Subtype.ext (resolutionCupOne_add_right P p q _ _ a.1 b.1 b'.1))
    (fun r a b ↦ Subtype.ext (resolutionCupOne_smul_right P p q _ _ r a.1 b.1))

/-- The underlying resolution element of the cup-one product of homogeneous cochains is the
cup-one product of the underlying elements. -/
theorem coe_homogeneousCupOne (p q : ℕ) (a : (TopRep.homogeneousCochains X).X (p + 1))
    (b : (TopRep.homogeneousCochains Y).X (q + 1)) :
    Subtype.val (homogeneousCupOne P p q a b) =
      resolutionCupOne P p q (p + q) (Nat.add_comm p q) (a.1, b.1) := by
  rw [homogeneousCupOne, LinearMap.mk₂_apply]

/-- **The coboundary of the cup-one product of two homogeneous cocycles**: for cocycles `a` of
degree `p + 1` and `b` of degree `q + 1`,
`d (a ∪₁ b) = -(-1)^{(q+1)p} (a ⌣ b) + (-1)^{q+1} (b ⌣ᵒᵖ a)`, with both products transported to
degree `p + q + 2`. -/
theorem d_homogeneousCupOne (p q : ℕ) {a : (TopRep.homogeneousCochains X).X (p + 1)}
    (ha : ((TopRep.homogeneousCochains X).d (p + 1) (p + 1 + 1)).hom a = 0)
    {b : (TopRep.homogeneousCochains Y).X (q + 1)}
    (hb : ((TopRep.homogeneousCochains Y).d (q + 1) (q + 1 + 1)).hom b = 0) :
    ((TopRep.homogeneousCochains Z).d (p + q + 1) (p + q + 1 + 1)).hom
        (homogeneousCupOne P p q a b) =
      -((-1 : R) ^ ((q + 1) * p) • ((TopRep.homogeneousCochains Z).XIsoOfEq
          (by omega : p + 1 + (q + 1) = p + q + 1 + 1)).hom (P.cupCochain (p + 1) (q + 1) a b)) +
        (-1 : R) ^ (q + 1) • ((TopRep.homogeneousCochains Z).XIsoOfEq
          (by omega : q + 1 + (p + 1) = p + q + 1 + 1)).hom
            (P.flip.cupCochain (q + 1) (p + 1) b a) := by
  have hda : (TopRep.d X (p + 1 + 1)).hom a.val = 0 :=
    (TopRep.homogeneousCochains.d_apply X (p + 1) a).symm.trans (congrArg Subtype.val ha)
  have hdb : (TopRep.d Y (q + 1 + 1)).hom b.val = 0 :=
    (TopRep.homogeneousCochains.d_apply Y (q + 1) b).symm.trans (congrArg Subtype.val hb)
  apply Subtype.ext
  rw [TopRep.homogeneousCochains.d_apply, coe_homogeneousCupOne, Submodule.coe_add,
    Submodule.coe_neg, Submodule.coe_smul, Submodule.coe_smul,
    TauCeti.ContinuousCohomology.coe_homogeneousCochains_XIsoOfEq_hom_apply,
    TauCeti.ContinuousCohomology.coe_homogeneousCochains_XIsoOfEq_hom_apply,
    P.coe_cupCochain, P.flip.coe_cupCochain, P.resolutionCupPairing_apply,
    P.flip.resolutionCupPairing_apply, P.resolutionCup_cast (hk' := by omega),
    P.flip.resolutionCup_cast (hk' := by omega), d_resolutionCupOne, hda, hdb,
    resolutionCupOne_zero_left, resolutionCupOne_zero_right, smul_zero, add_zero, add_zero]

/-! ### Graded commutativity on classes -/

/-- The classes of `a ⌣ b` and of `(-1)^{(p+1)(q+1)} (b ⌣ᵒᵖ a)`, both transported to degree
`p + q + 2`, agree: their difference is the coboundary of a multiple of `a ∪₁ b`. -/
theorem degreeCast_π_cupCocycles_succ_succ (p q : ℕ) (a : cocycles X (p + 1))
    (b : cocycles Y (q + 1)) :
    (TauCeti.ContinuousCohomology.degreeCast Z
        (by omega : p + 1 + (q + 1) = p + q + 1 + 1)).hom
        (π Z (p + 1 + (q + 1)) (P.cupCocycles (p + 1) (q + 1) a b)) =
      (-1 : R) ^ ((p + 1) * (q + 1)) •
        (TauCeti.ContinuousCohomology.degreeCast Z
          (by omega : q + 1 + (p + 1) = p + q + 1 + 1)).hom
          (π Z (q + 1 + (p + 1)) (P.flip.cupCocycles (q + 1) (p + 1) b a)) := by
  rw [← TauCeti.ContinuousCohomology.π_cocyclesDegreeCast,
    ← TauCeti.ContinuousCohomology.π_cocyclesDegreeCast, ← map_smul, ← sub_eq_zero, ← map_sub]
  set L := TopRep.homogeneousCochains Z
  refine (L.homologyπ_eq_zero_iff (p + q + 1 + 1) (CochainComplex.prev_nat_succ (p + q + 1))).2
    ⟨-(-1 : R) ^ ((q + 1) * p) • homogeneousCupOne P p q
      ((TopRep.homogeneousCochains X).iCycles (p + 1) a)
      ((TopRep.homogeneousCochains Y).iCycles (q + 1) b), L.iCycles_injective (p + q + 1 + 1) ?_⟩
  rw [L.iCycles_toCycles_apply, map_smul, d_homogeneousCupOne P p q
    ((TopRep.homogeneousCochains X).d_iCycles_apply (p + 1 + 1) a)
    ((TopRep.homogeneousCochains Y).d_iCycles_apply (q + 1 + 1) b), map_sub, map_smul,
    TauCeti.ContinuousCohomology.iCycles_cocyclesDegreeCast,
    TauCeti.ContinuousCohomology.iCycles_cocyclesDegreeCast, P.iCycles_cupCocycles,
    P.flip.iCycles_cupCocycles]
  linear_combination (norm := module) neg_one_pow_mul_self (R := R) ((q + 1) * p) •
    (L.XIsoOfEq (by omega : p + 1 + (q + 1) = p + q + 1 + 1)).hom
      (P.cupCochain (p + 1) (q + 1) ((TopRep.homogeneousCochains X).iCycles (p + 1) a)
        ((TopRep.homogeneousCochains Y).iCycles (q + 1) b))

/-- **Graded commutativity of the cup product in every bidegree `(p + 1, q + 1)`**:
`a ⌣_P b = (-1)^{(p+1)(q+1)} (b ⌣_{P.flip} a)`, with the right side transported from degree
`(q + 1) + (p + 1)` to degree `(p + 1) + (q + 1)`. The homotopy is Steenrod's cup-one product
`SectionConjecture.Standard.homogeneousCupOne`. -/
theorem cup_succ_succ_eq_signed_flip (p q : ℕ) (a : continuousCohomology (p + 1) X)
    (b : continuousCohomology (q + 1) Y) :
    P.cup (p + 1) (q + 1) a b =
      (TauCeti.ContinuousCohomology.degreeCast Z (Nat.add_comm (q + 1) (p + 1))).hom
        ((-1 : R) ^ ((p + 1) * (q + 1)) • P.flip.cup (q + 1) (p + 1) b a) := by
  obtain ⟨a, rfl⟩ := (TopRep.homogeneousCochains X).homologyπ_surjective (p + 1) a
  obtain ⟨b, rfl⟩ := (TopRep.homogeneousCochains Y).homologyπ_surjective (q + 1) b
  rw [P.cup_π, P.flip.cup_π, map_smul]
  show _ = _ • (TauCeti.ContinuousCohomology.degreeCast Z
    ((by omega : q + 1 + (p + 1) = p + q + 1 + 1).trans
      (by omega : p + 1 + (q + 1) = p + q + 1 + 1).symm)).hom _
  rw [← TauCeti.ContinuousCohomology.degreeCast_hom_comp_degreeCast_hom,
    ConcreteCategory.comp_apply, ← TauCeti.ContinuousCohomology.degreeCast_symm, Iso.symm_hom,
    ← map_smul, ← degreeCast_π_cupCocycles_succ_succ, Iso.hom_inv_id_apply]
  all_goals omega

end SectionConjecture.Standard
