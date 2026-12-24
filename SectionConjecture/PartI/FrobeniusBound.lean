import SectionConjecture.AbelianVarieties.Cube.BaseChange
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
`exists_common_frobeniusBound` deduces one exponent for the fixed list of factors from
the geometric input `exists_frobeniusBound_of_no_geometric_p_torsion`.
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

namespace SectionConjecture

/-- The geometric step of Lemma 2.2 (`intnorms.tex`, lines 113–126), also used for the
factors of Lemma 4.1 (§4, `splitlocal.tex`, lines 179–191). This needs further decomposition.

The fibre `X` of `G` at `j` is an abelian variety with `X[p](k) = 0`. A polarization gives
an isogeny `X → Xᵛ`. Each point of `Xᵛ[p](k)` lifts to a point of `X(k)` whose `p`-multiple
lies in the finite kernel. The lift has finite order prime to `p` by hypothesis, so its
image is zero. Thus the finite scheme `H = Xᵛ[p]` has just one closed point and is connected.
Its Artinian local coordinate ring has nilpotent augmentation ideal `I`. Choose `D ≥ 2`
with `I^(p^D) = 0`. Relative Frobenius pulls the generators of the twisted augmentation
ideal back to `p^D`-th powers in `I`, so `F^D` on `Xᵛ` kills `H` scheme-theoretically.
It descends along the faithfully flat quotient by `H`, giving `F^D = ψ ∘ [p]`.

Dualizing gives `V^D = [p] ∘ ψᵛ` on the twist of `X`. Since `V^D ∘ F^D = [p^D]`, the
difference `[p^(D-1)] - ψᵛ ∘ F^D` maps `X` into `X[p]`. It is constant because the target
is affine and `Γ(X, 𝒪) = k`, hence zero as a homomorphism. This cancels `[p]` and proves
the kernel inclusion over every test algebra, including nonreduced ones. Indeed, over
`f : k →+* R` the points of `X` are the points of `G` over `f.comp j`, and relative
Frobenius acts by precomposition with the spectrum of the `p^D`-power map on `R`. -/
theorem exists_frobeniusBound_of_no_geometric_p_torsion {S : Type} [CommRing S]
    (G : Over (Spec (.of S))) [GrpObj G] [IsCommMonObj G] [IsProper G.hom]
    [GeometricallyConnected G.hom] [Smooth G.hom] (p : ℕ) [Fact p.Prime]
    {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (j : S →+* k)
    (h : ∀ x : GroupPoint G j, p • x = 0 → x = 0) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (R : Type) [CommRing R] [CharP R p]
      (f : k →+* R) (x : GroupPoint G (f.comp j)),
      pointFrobenius G p D (f.comp j) x = 0 → p ^ (D - 1) • x = 0 := by
  sorry

/-- One Frobenius exponent for the fixed list in Lemma 4.1 (§4, `splitlocal.tex`,
lines 179–191). Iterate the bound of Lemma 2.2 (`intnorms.tex`, lines 113–126) at each
factor up to a common multiple. Twice the product works even for the empty list. -/
theorem exists_common_frobeniusBound (p : ℕ) [Fact p.Prime]
    {k : Type} [Field k] [IsAlgClosed k] [CharP k p] {t : ℕ} (Y : Fin t → SAV.AbVar k)
    (hY : ∀ i (x : (Y i).Point k), p • x = 0 → x = 0) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ i, (Y i).FrobeniusBound p D₀ := by
  choose D hD hF using fun i =>
    exists_frobeniusBound_of_no_geometric_p_torsion (Y i).sch p (RingHom.id k) (hY i)
  let D₀ := 2 * ∏ i, D i
  have hD₀ : 2 ≤ D₀ :=
    Nat.le_mul_of_pos_right 2 (Finset.prod_pos fun i _ => lt_of_lt_of_le (by decide) (hD i))
  refine ⟨D₀, hD₀, fun i => ?_⟩
  have hdvd : D i ∣ D₀ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem D (Finset.mem_univ i)) 2
  obtain ⟨r, hr⟩ := hdvd
  rw [hr] at hD₀ ⊢
  have hrpos : 1 ≤ r := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by decide) hD₀)
  have he : (D i - 1) * r ≤ D i * r - 1 := by
    rw [Nat.sub_mul, Nat.one_mul]
    exact Nat.sub_le_sub_left hrpos _
  intro R _ _ f x hx
  have hz := iterate_pointFrobenius (Y i).sch p (RingHom.id k) (D := D i) (hF i R) r f x hx
  obtain ⟨m, hm⟩ := pow_dvd_pow p he
  rw [hm, Nat.mul_comm _ m, mul_smul, hz, smul_zero]

end SectionConjecture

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
