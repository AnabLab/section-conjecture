import SectionConjecture.Foundations.RetainedIdempotent

/-!
# `R_ℋ` on the retained characters

The group-ring core of K1 (#711), draft §5, splitglobal.tex l.456–466: "The input `x` has no
components of order less than `p^n`, by pushforward. Every character trivial on any `H ∈ ℋ` is
killed by the corresponding difference in `R_ℋ`." Here `G = T_n`, and `𝒮` is the set of the
images of the members of `ℋ` (with `T`), as in `CoverTower.levelSubgroups`.

* `diffProd as = ∏_{a ∈ as} (δ_a − 1)`, the image of `R_ℋ` in `ℤ[G]`.
* `newKernelNum_mul_diffProd`: if some `a ∈ as` lies in `W`, then `R_ℋ` kills the characters
  with kernel `W`.
* `retainedNum_empty` (`sorry`): for `𝒮 = ∅`, the retained characters are all those of exact
  order `p^n`, and `retainedNum p n ∅ = N·1 − N ε_P`.
* `retainedNum_sub_mul_diffProd`: if every member of `𝒮` contains some `a ∈ as`, then
  `(retainedNum − N)·R_ℋ = −N ε_P · R_ℋ` with `P = G^{p^{n-1}}`. On a vector `x` with
  `ε_P x = 0`, which is "no components of order less than `p^n`", `retainedNum` acts on
  `R_ℋ x` as `N = |G|`.
-/

noncomputable section

namespace SectionConjecture.GroupRing

open MonoidAlgebra

variable {G : Type*} [CommGroup G] [Fintype G]

omit [Fintype G] in
/-- **`R_ℋ = ∏_{a ∈ as} (δ_a − 1)`** in `ℤ[G]` (`eq:diffprod`, splitglobal.tex l.426–432). -/
def diffProd (as : List G) : MonoidAlgebra ℤ G :=
  (as.map fun a ↦ single a 1 - 1).prod

/-- **The characters of exact order `p^n`** (draft §5, splitglobal.tex l.456–466: "The input `x`
has no components of order less than `p^n`"). Let `G` be a finite abelian group of exponent
dividing `p^n`, `N = |G|` and `P = G^{p^{n-1}}`. With no subgroup to avoid, the retained kernels
are all the `W` with `G/W` cyclic of order `p^n`, and
`retainedNum p n ∅ = Σ_W (N ε_W − N ε_{W⁺}) = N·1 − N ε_P`.

Derivation. Compare coefficients at `g ∈ G`. For a subgroup `A`, the coefficient of
`averagingNum A` at `g` is `[G:A]·1_A(g) = Σ_{χ trivial on A} χ(g)`, the sum over the characters
`G → ℂ^×` trivial on `A`. This is `AddChar.sum_apply_eq_ite` (Mathlib,
`Analysis/Fourier/FiniteAbelian/PontryaginDuality.lean`) for `Additive (G ⧸ A)`, after lifting
the characters of `G/A` to `G` as in `card_ann` (`LogBound/Flags/Annihilator.lean`). Then:
* a character `χ` of exact order `p^n` has kernel `W` with `G/W ≅ im χ` cyclic of order `p^n`;
* for such `W`, the characters trivial on `W` but not on `W⁺ = W·G^{p^{n-1}}` are those with
  kernel exactly `W`: they factor through the cyclic `G/W`, and a character of `G/W` is faithful
  iff it is nontrivial on its subgroup of order `p`, the image of `G^{p^{n-1}}`;
* since the exponent divides `p^n`, `χ` has exact order `p^n` iff `χ^{p^{n-1}} ≠ 1`, iff `χ` is
  nontrivial on `P`.

So the coefficient of the left side is `Σ_{χ of exact order p^n} χ(g)`, and that of the right
side is `Σ_χ χ(g) − Σ_{χ trivial on P} χ(g)`. These are equal. -/
theorem retainedNum_empty {p n : ℕ} (hp : p.Prime) (hG : ∀ g : G, g ^ p ^ n = 1) :
    retainedNum p n (∅ : Set (Subgroup G)) =
      averagingNum ⊥ - averagingNum (powMonoidHom (p ^ (n - 1)) : G →* G).range := by
  sorry

/-- `subgroupSum ⊥ = 1`. -/
theorem subgroupSum_bot : subgroupSum (⊥ : Subgroup G) = 1 := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_subgroupSum, one_def, coeff_single, Finsupp.single_apply, Subgroup.mem_bot]
  simp [eq_comm]

/-- `averagingNum ⊥ = N • 1`. -/
theorem averagingNum_bot : averagingNum (⊥ : Subgroup G) = (Nat.card G : ℤ) • 1 := by
  rw [averagingNum, Subgroup.index_bot, subgroupSum_bot]

/-- Translation by an element of `W` fixes `averagingNum W`. -/
theorem averagingNum_mul_single {W : Subgroup G} {w : G} (hw : w ∈ W) :
    averagingNum W * single w 1 = averagingNum W := by
  rw [averagingNum, smul_mul_assoc, subgroupSum_mul_single hw]

omit [Fintype G] in
/-- If `x · (δ_a − 1) = 0` for some `a ∈ as`, then `x · R_ℋ = 0`. -/
theorem mul_diffProd_eq_zero {x : MonoidAlgebra ℤ G} {as : List G} {a : G} (ha : a ∈ as)
    (hx : x * (single a 1 - 1) = 0) : x * diffProd as = 0 := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
    rw [diffProd, List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp ha with rfl | hbs
    · rw [← mul_assoc, hx, zero_mul]
    · rw [mul_left_comm, ← diffProd, ih hbs, mul_zero]

/-- **`R_ℋ` kills the characters with kernel `W`** when some `a ∈ as` lies in `W`: those
characters are trivial on `a`. -/
theorem newKernelNum_mul_diffProd (p n : ℕ) {W : Subgroup G} {as : List G} {a : G}
    (ha : a ∈ as) (haW : a ∈ W) : newKernelNum p n W * diffProd as = 0 := by
  refine mul_diffProd_eq_zero ha ?_
  rw [newKernelNum, mul_sub, mul_one, sub_mul, averagingNum_mul_single haW,
    averagingNum_mul_single (le_plusSubgroup p n W haW), sub_self]

/-- **The coefficient calculation of K1 in `ℤ[T_n]`** (splitglobal.tex l.456–466). Let `G` have
exponent dividing `p^n`, and suppose every member of `𝒮` contains some `a ∈ as`. Then
`(retainedNum − N)·R_ℋ = −N ε_P · R_ℋ` for `P = G^{p^{n-1}}`. The characters of order less than
`p^n` are those trivial on `P`. A retained character contributes `0`, since `retainedNum` is `N`
times its idempotent. A character of exact order `p^n` that is not retained has some `S ∈ 𝒮` in its
kernel, and `R_ℋ` kills it. -/
theorem retainedNum_sub_mul_diffProd {p n : ℕ} (hp : p.Prime) (hG : ∀ g : G, g ^ p ^ n = 1)
    (𝒮 : Set (Subgroup G)) (as : List G) (has : ∀ S ∈ 𝒮, ∃ a ∈ as, a ∈ S) :
    (retainedNum p n 𝒮 - (Nat.card G : ℤ) • 1) * diffProd as =
      -(averagingNum (powMonoidHom (p ^ (n - 1)) : G →* G).range * diffProd as) := by
  classical
  have hsub : retainedKernels p n 𝒮 ⊆ retainedKernels p n (∅ : Set (Subgroup G)) := fun W hW ↦
    mem_retainedKernels.mpr ⟨(mem_retainedKernels.mp hW).1, (mem_retainedKernels.mp hW).2.1,
      fun _ h ↦ h.elim⟩
  have hsplit := Finset.sum_sdiff hsub (f := newKernelNum p n)
  have hkill : (∑ W ∈ retainedKernels p n ∅ \ retainedKernels p n 𝒮, newKernelNum p n W) *
      diffProd as = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun W hW ↦ ?_
    obtain ⟨hW0, hW𝒮⟩ := Finset.mem_sdiff.mp hW
    obtain ⟨hcyc, hcard, -⟩ := mem_retainedKernels.mp hW0
    have : ¬ ∀ S ∈ 𝒮, ¬ S ≤ W := fun h ↦ hW𝒮 (mem_retainedKernels.mpr ⟨hcyc, hcard, h⟩)
    push Not at this
    obtain ⟨S, hS, hSW⟩ := this
    obtain ⟨a, ha, haS⟩ := has S hS
    exact newKernelNum_mul_diffProd p n ha (hSW haS)
  have hret : retainedNum p n 𝒮 = retainedNum p n ∅ -
      ∑ W ∈ retainedKernels p n ∅ \ retainedKernels p n 𝒮, newKernelNum p n W := by
    rw [retainedNum, retainedNum, ← hsplit]
    abel
  rw [hret, retainedNum_empty hp hG, averagingNum_bot]
  linear_combination (-1 : MonoidAlgebra ℤ G) * hkill

end SectionConjecture.GroupRing

end
