import SectionConjecture.AbelianVarieties.GoodReductionGalois

/-!
# Frobenius on the geometric special fibre

In Lemma 2.2 (`intnorms.tex`, lines 113–126), write `B` for the geometric special fibre in
characteristic `p`. If the relative Frobenius `F^D` of the dual kills its `p`-torsion, it factors
as `ψ ∘ [p]`. Duality gives `[p^D] = V^D ∘ F^D = [p] ∘ ψᵛ ∘ F^D` on `B`. For `D ≥ 1`, cancelling
`[p]` gives `[p^(D-1)] = ψᵛ ∘ F^D`, since every homomorphism from `B` to `B[p]` is zero.

We express this factorization by its kernel criterion and prove its iteration on points.
In Lemma 4.1 (`splitlocal.tex`, lines 179–191), `[p^a]` on the geometric special fibre
factors through a product of abelian varieties over the geometric residue field.
`GoodModel.frobeniusBound_of_factorization` transfers a common bound `D₀` on the factors
to the bound `D₀ * (a + 1)` on the model, independently of the size of the product.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace SectionConjecture

variable {S : Type} [CommRing S] (G : Over (Spec (.of S))) [GrpObj G]
  (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]

/-- Points over the structure map `f`, in additive notation. This covers both the good
model and the geometric factors in `splitlocal.tex`, lines 179–191. -/
abbrev GroupPoint (f : S →+* R) := Additive (specOver f ⟶ G)

/-- Frobenius on test points (`intnorms.tex`, lines 113–126). Precomposition with
`Spec(φ)`, where `φ` is the `p^D`-power map, changes the structure map from `f` to `φ ∘ f`. -/
def pointFrobenius (D : ℕ) (f : S →+* R) :
    GroupPoint G f →+ GroupPoint G ((iterateFrobenius R p D).comp f) :=
  MonoidHom.toAdditive
    ((yonedaGrpObj G).map (specOverMap (f := f) (iterateFrobenius R p D) rfl).op).hom

private theorem pointFrobenius_zero_eq_zero_iff (f : S →+* R) (x : GroupPoint G f) :
    pointFrobenius G p 0 f x = 0 ↔ x = 0 := by
  change Additive.ofMul (specOverMap (iterateFrobenius R p 0) rfl ≫ x.toMul) = 0 ↔ x = 0
  rw [iterateFrobenius_zero]
  have hid : specOverMap (f := f) (RingHom.id R) rfl = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  rw [hid, Category.id_comp]
  rfl

private theorem pointFrobenius_add_eq_zero_iff (a b : ℕ) (f : S →+* R) (x : GroupPoint G f) :
    pointFrobenius G p (a + b) f x = 0 ↔
      pointFrobenius G p a ((iterateFrobenius R p b).comp f) (pointFrobenius G p b f x) = 0 := by
  change Additive.ofMul (specOverMap (iterateFrobenius R p (a + b)) rfl ≫ x.toMul) = 0 ↔
    Additive.ofMul (specOverMap (iterateFrobenius R p a) rfl ≫
      specOverMap (iterateFrobenius R p b) rfl ≫ x.toMul) = 0
  rw [iterateFrobenius_add, ← Category.assoc, specOverMap_comp]

-- The bound is needed at every twist of the coefficient map f. The map j is the
-- geometric special point for a model and the identity for a geometric factor.
private theorem iterate_pointFrobenius {k : Type} [Field k] (j : S →+* k) {D : ℕ}
    (h : ∀ (f : k →+* R) (x : GroupPoint G (f.comp j)),
      pointFrobenius G p D (f.comp j) x = 0 → p ^ (D - 1) • x = 0)
    (r : ℕ) (f : k →+* R) (x : GroupPoint G (f.comp j))
    (hx : pointFrobenius G p (D * r) (f.comp j) x = 0) :
    p ^ ((D - 1) * r) • x = 0 := by
  induction r generalizing x with
  | zero =>
    rw [Nat.mul_zero, pointFrobenius_zero_eq_zero_iff] at hx
    simpa using hx
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm, pointFrobenius_add_eq_zero_iff] at hx
    rw [Nat.mul_succ, pow_add, mul_smul]
    apply ih
    rw [map_nsmul]
    exact h ((iterateFrobenius R p (D * r)).comp f) _ hx

end SectionConjecture

open SectionConjecture

/-- The kernel condition of Lemma 2.2 (`intnorms.tex`, lines 113–126) on an abelian variety
over a field. In `splitlocal.tex`, lines 182–185, the factors are given over the geometric
residue field itself, so the condition does not require good models for them. -/
def SAV.AbVar.FrobeniusBound {k : Type} [Field k] (Y : SAV.AbVar k) (p : ℕ) [Fact p.Prime]
    (D : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] [CharP R p] (f : k →+* R) (y : GroupPoint Y.sch f),
    pointFrobenius Y.sch p D f y = 0 → p ^ (D - 1) • y = 0

namespace SAV.AbVar.GoodModel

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

variable {R : Type} [CommRing R] [CharP R p]

/-- The zeroth Frobenius has trivial kernel, the base case of the iteration in
`intnorms.tex`, lines 125–126. -/
@[simp]
theorem specialFrobenius_zero_eq_zero_iff
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R)
    (x : 𝒜.PointOf (f.comp (specialGeometric O))) :
    𝒜.specialFrobenius p 0 f x = 0 ↔ x = 0 :=
  pointFrobenius_zero_eq_zero_iff 𝒜.sch p (f.comp (specialGeometric O)) x

/-- Composition of relative Frobenius on kernels (`intnorms.tex`, lines 125–126).
The second map acts on points with the coefficient map twisted by the first. -/
theorem specialFrobenius_add_eq_zero_iff (a b : ℕ)
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R)
    (x : 𝒜.PointOf (f.comp (specialGeometric O))) :
    𝒜.specialFrobenius p (a + b) f x = 0 ↔
      𝒜.specialFrobenius p a ((iterateFrobenius R p b).comp f)
        (𝒜.specialFrobenius p b f x) = 0 :=
  pointFrobenius_add_eq_zero_iff 𝒜.sch p a b (f.comp (specialGeometric O)) x

variable {𝒜 p}

/-- Iterating the bound of Lemma 2.2 (`intnorms.tex`, lines 125–126) gives the kernel
criterion for `[p^((D-1)*r)]` to factor through `F^(D*r)` for every `r`. -/
theorem FrobeniusBound.iterate {D : ℕ} (h : 𝒜.FrobeniusBound p D) (r : ℕ)
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R)
    (x : 𝒜.PointOf (f.comp (specialGeometric O)))
    (hx : 𝒜.specialFrobenius p (D * r) f x = 0) :
    p ^ ((D - 1) * r) • x = 0 :=
  iterate_pointFrobenius 𝒜.sch p (specialGeometric O) (D := D) (h R) r f x hx

/-- Transfer in Lemma 4.1 (`splitlocal.tex`, lines 179–191). On each test algebra,
`v ∘ u = [p^a]` factors through the product of the geometric factors. For `u` we use
only the consequence of naturality that it sends the kernel of the indicated Frobenius
into the corresponding kernel in each factor. -/
theorem frobeniusBound_of_factorization {I : Type*} {D₀ : ℕ} (hD₀ : 1 ≤ D₀) (a : ℕ)
    (Y : I → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField O)))
    (hY : ∀ i, (Y i).FrobeniusBound p D₀)
    (hfac : ∀ (R : Type) [CommRing R] [CharP R p]
      (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R),
      ∃ (u : 𝒜.PointOf (f.comp (specialGeometric O)) →+ (∀ i, GroupPoint (Y i).sch f))
        (v : (∀ i, GroupPoint (Y i).sch f) →+ 𝒜.PointOf (f.comp (specialGeometric O))),
        (∀ x, v (u x) = p ^ a • x) ∧
        ∀ x, 𝒜.specialFrobenius p (D₀ * (a + 1)) f x = 0 →
          ∀ i, pointFrobenius (Y i).sch p (D₀ * (a + 1)) f (u x i) = 0) :
    𝒜.FrobeniusBound p (D₀ * (a + 1)) := by
  intro R _ _ f x hx
  obtain ⟨u, v, hvu, hu⟩ := hfac R f
  have hz : p ^ ((D₀ - 1) * (a + 1)) • u x = 0 := by
    funext i
    exact iterate_pointFrobenius (Y i).sch p (RingHom.id _) (D := D₀)
      (hY i R) (a + 1) f (u x i) (hu x hx i)
  have he : D₀ * (a + 1) - 1 = (D₀ - 1) * (a + 1) + a := by
    conv_lhs => rw [← Nat.sub_add_cancel hD₀, Nat.add_mul, Nat.one_mul,
      ← Nat.add_assoc, Nat.add_sub_cancel]
  rw [he, pow_add, mul_smul, ← hvu, ← map_nsmul, hz, map_zero]

/-- The lower cutoff in Lemma 4.1 (`splitlocal.tex`, line 191). When the transferred
exponent is one, iterating twice gives a trivial kernel for the second Frobenius. -/
theorem FrobeniusBound.max_two {D : ℕ} (h : 𝒜.FrobeniusBound p D) (hD : 1 ≤ D) :
    𝒜.FrobeniusBound p (max 2 D) := by
  by_cases h₂ : 2 ≤ D
  · rwa [max_eq_right h₂]
  have : D = 1 := by omega
  subst D
  rw [max_eq_left (by decide : 1 ≤ 2)]
  intro R _ _ f x hx
  have hx' : x = 0 := by simpa using h.iterate 2 f x hx
  rw [hx', smul_zero]

end SAV.AbVar.GoodModel
