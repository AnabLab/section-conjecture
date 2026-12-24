import SectionConjecture.AbelianVarieties.GoodReductionGalois

/-!
# Frobenius on the geometric special fibre

In Lemma 2.2 (`intnorms.tex`, lines 113–126), write `B` for the geometric special fibre in
characteristic `p`. If the relative Frobenius `F^D` of the dual kills its `p`-torsion, it factors
as `ψ ∘ [p]`. Duality gives `[p^D] = V^D ∘ F^D = [p] ∘ ψᵛ ∘ F^D` on `B`. For `D ≥ 1`, cancelling
`[p]` gives `[p^(D-1)] = ψᵛ ∘ F^D`, since every homomorphism from `B` to `B[p]` is zero.

We express this factorization by its kernel criterion and prove its iteration on points.
Lemma 4.1 (`splitlocal.tex`, lines 87–98 and 179–202) uses a uniform `D ≥ 2` for the family
of good models.
-/

noncomputable section

namespace SAV.AbVar.GoodModel

open SectionConjecture

variable {K : Type} [Field K] {A : SAV.AbVar K} {O : ValuationSubring K}
  (𝒜 : A.GoodModel O) (p : ℕ) [Fact p.Prime]

/-- The `D`-fold relative Frobenius on points of the geometric special fibre
(`intnorms.tex`, lines 113–126). Composing `f` with the `p^D`-power map on `R` records the
Frobenius twist of the target. -/
def specialFrobenius (D : ℕ) {R : Type} [CommRing R] [CharP R p]
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R) :
    𝒜.PointOf (f.comp (specialGeometric O)) →+
      𝒜.PointOf (((iterateFrobenius R p D).comp f).comp (specialGeometric O)) :=
  𝒜.pointMap (iterateFrobenius R p D) rfl

/-- The scheme-theoretic inclusion `ker(F^D) ≤ ker([p^(D-1)])` of Lemma 2.2
(`intnorms.tex`, lines 113–126), tested on all algebras over the geometric residue field,
including nonreduced ones. In residue characteristic `p`, this is equivalent to `[p^(D-1)]`
factoring through `F^D`, since this isogeny is the fppf quotient by its kernel. -/
def FrobeniusBound (D : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] [CharP R p]
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R)
    (x : 𝒜.PointOf (f.comp (specialGeometric O))),
    𝒜.specialFrobenius p D f x = 0 → p ^ (D - 1) • x = 0

variable {R : Type} [CommRing R]

-- The target point group depends on the ring map, but vanishing is a proposition.
private theorem pointMap_eq_zero_congr {u : O →+* R} {g g' : R →+* R}
    (h : g = g') (x : 𝒜.PointOf u) :
    𝒜.pointMap g rfl x = 0 ↔ 𝒜.pointMap g' rfl x = 0 := by
  subst g'
  rfl

variable [CharP R p]

/-- The zeroth Frobenius has trivial kernel, the base case of the iteration in
`intnorms.tex`, lines 125–126. -/
@[simp]
theorem specialFrobenius_zero_eq_zero_iff
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R)
    (x : 𝒜.PointOf (f.comp (specialGeometric O))) :
    𝒜.specialFrobenius p 0 f x = 0 ↔ x = 0 := by
  refine (pointMap_eq_zero_congr 𝒜 (iterateFrobenius_zero R p) x).trans ?_
  rw [pointMap_id]

/-- Composition of relative Frobenius on kernels (`intnorms.tex`, lines 125–126).
The second map acts on points with the coefficient map twisted by the first. -/
theorem specialFrobenius_add_eq_zero_iff (a b : ℕ)
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R)
    (x : 𝒜.PointOf (f.comp (specialGeometric O))) :
    𝒜.specialFrobenius p (a + b) f x = 0 ↔
      𝒜.specialFrobenius p a ((iterateFrobenius R p b).comp f)
        (𝒜.specialFrobenius p b f x) = 0 := by
  unfold specialFrobenius
  rw [pointMap_pointMap]
  exact pointMap_eq_zero_congr 𝒜 (iterateFrobenius_add R p a b) x

variable {𝒜 p}

/-- Iterating the bound of Lemma 2.2 (`intnorms.tex`, lines 125–126) gives the kernel
criterion for `[p^((D-1)*r)]` to factor through `F^(D*r)` for every `r`. -/
theorem FrobeniusBound.iterate {D : ℕ} (h : 𝒜.FrobeniusBound p D) (r : ℕ)
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R)
    (x : 𝒜.PointOf (f.comp (specialGeometric O)))
    (hx : 𝒜.specialFrobenius p (D * r) f x = 0) :
    p ^ ((D - 1) * r) • x = 0 := by
  induction r generalizing x with
  | zero =>
    rw [Nat.mul_zero, specialFrobenius_zero_eq_zero_iff] at hx
    simpa using hx
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm, specialFrobenius_add_eq_zero_iff] at hx
    rw [Nat.mul_succ, pow_add, mul_smul]
    apply ih
    rw [map_nsmul]
    exact h R _ _ hx

end SAV.AbVar.GoodModel
