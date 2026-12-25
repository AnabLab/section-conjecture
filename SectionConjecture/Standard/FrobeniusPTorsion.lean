import SectionConjecture.AbelianVarieties.FlatTorsion
import OAI.AlgebraicGeometry.GroupSchemes.LocalObstruction
import OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes
import OAI.AlgebraicGeometry.Picard.Homomorphisms.Frobenius
import OAI.AlgebraicGeometry.Picard.Homomorphisms.Affine

/-!
# Frobenius is nilpotent on the `p`-torsion of an abelian variety of `p`-rank zero

For a scheme `X` over a field `k` of characteristic `p`, write `Frob_X` for its absolute
Frobenius (`Frobenius.Construction.absoluteFrobenius`). If `k` is perfect, the projection
`X^{(p^N)} → X` is an isomorphism of schemes and composes with the iterated relative Frobenius
`F^N : X → X^{(p^N)}` to `Frob_X^N`. So a point `x` of a `k`-group scheme `X` is killed by `F^N`
exactly when `x ≫ Frob_X^N = 1 ≫ Frob_X^N`; on coordinate rings, the `p^N`-th powers of
functions vanishing at the origin pull back to zero.

* `absoluteFrobeniusPow`: the iterated absolute Frobenius `Frob_X^N`.
* `exists_absoluteFrobeniusPow_kills_pTorsion`: if `A` has `p`-rank `0`, some `F^N` with
  `N ≥ 1` kills the `p`-torsion of `A`.
-/

noncomputable section

-- Keep the original inference of morphism types when importing the group scheme lemmas.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)

namespace SectionConjecture.Standard

/-- The `N`-th power `Frob_X^N` of the absolute Frobenius of a scheme `X` over a field `k` of
characteristic `p`. -/
def absoluteFrobeniusPow (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (X : Over (Spec (.of k))) (N : ℕ) : X.left ⟶ X.left :=
  (show End X.left from Frobenius.Construction.absoluteFrobenius p Fact.out X.left
    (Frobenius.Construction.prime_eq_zero_of_map p
      (Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)) X.hom)) ^ N

/-- Iterates of absolute Frobenius are natural for arbitrary scheme morphisms. -/
theorem absoluteFrobeniusPow_naturality (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] (X Y : Over (Spec (.of k))) (f : X.left ⟶ Y.left) (n : ℕ) :
    absoluteFrobeniusPow p k X n ≫ f = f ≫ absoluteFrobeniusPow p k Y n := by
  induction n with
  | zero => exact (Category.id_comp f).trans (Category.comp_id f).symm
  | succ n ih =>
    change (_ ≫ absoluteFrobeniusPow p k X n) ≫ f = f ≫ (_ ≫ absoluteFrobeniusPow p k Y n)
    rw [Category.assoc, ih, ← Category.assoc, ← Category.assoc,
      Frobenius.Construction.absoluteFrobenius_naturality]

/-- Pullback by the iterated absolute Frobenius raises global sections to the
corresponding power of the characteristic. -/
theorem absoluteFrobeniusPow_appTop (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] (X : Over (Spec (.of k))) (n : ℕ) (x : Γ(X.left, ⊤)) :
    (absoluteFrobeniusPow p k X n).appTop x = x ^ (p ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_one]
    rfl
  | succ n ih =>
    change (_ ≫ absoluteFrobeniusPow p k X n).appTop x = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ih, pow_succ, pow_mul]
    rfl

/-- If all `k`-points of a finite algebra over an algebraically closed field agree on
`x` and `y`, then `x - y` lies in every prime ideal: each prime quotient is `k` itself. -/
private theorem sub_mem_of_forall_point_eq (k : Type) [Field k] [IsAlgClosed k]
    (R : Type) [CommRing R] [Algebra k R] [Module.Finite k R]
    (P : Ideal R) [P.IsPrime] {x y : R}
    (h : ∀ φ : R →ₐ[k] k, φ x = φ y) : x - y ∈ P := by
  have hb : Function.Bijective (Algebra.ofId k (R ⧸ P)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := R ⧸ P)
  let E : k ≃ₐ[k] (R ⧸ P) := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ P)) hb
  have hE : E.symm (Ideal.Quotient.mk P x) = E.symm (Ideal.Quotient.mk P y) :=
    h ((E.symm : (R ⧸ P) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k P))
  exact Ideal.Quotient.eq.mp (E.symm.injective hE)

/-- A ring endomorphism `e` of a finite algebra over an algebraically closed field of
characteristic `p` which preserves the value of every `k`-point agrees with the identity
after raising to a uniform positive power of `p`. -/
theorem exists_pow_eq_of_points (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] [IsAlgClosed k] (R : Type) [CommRing R] [Algebra k R] [Module.Finite k R]
    (e : R →+* R) (he : ∀ (φ : R →ₐ[k] k) (x : R), φ (e x) = φ x) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : R, (e x) ^ (p ^ N) = x ^ (p ^ N) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨1, Nat.one_pos, fun x ↦ Subsingleton.elim _ _⟩
  have hchar : CharP R p :=
    charP_of_injective_algebraMap (algebraMap k R).injective p
  refine ⟨Module.finrank k R + 1, Nat.succ_pos _, fun x ↦ ?_⟩
  have hnil : IsNilpotent (e x - x) := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    have hprime : P.IsPrime := hP
    exact sub_mem_of_forall_point_eq k R P fun φ ↦ he φ x
  have hlt : Module.finrank k R + 1 < p ^ (Module.finrank k R + 1) :=
    Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hzero : (e x - x) ^ p ^ (Module.finrank k R + 1) = 0 :=
    pow_eq_zero_of_le ((Nat.le_succ _).trans hlt.le)
      (OAI.AlgebraicGeometry.GroupSchemes.LocalObstruction.FiniteEtale.nilpotent_pow_finrank
        k R (e x - x) hnil)
  rw [sub_pow_char_pow] at hzero
  exact sub_eq_zero.mp hzero

/-- A finite scheme over a field has a finite coordinate algebra. An endomorphism fixing every
rational point acts identically after evaluation at any algebra map to the ground field. -/
theorem exists_algebra_of_finite (k : Type) [Field k] (X : Over (Spec (.of k)))
    [IsFinite X.hom] (e : X ⟶ X)
    (h : ∀ t : 𝟙_ (Over (Spec (.of k))) ⟶ X, t ≫ e = t) :
    ∃ a : Algebra k Γ(X.left, ⊤), letI := a;
      Module.Finite k Γ(X.left, ⊤) ∧
        ∀ (φ : Γ(X.left, ⊤) →ₐ[k] k) (x : Γ(X.left, ⊤)),
          φ (e.left.appTop x) = φ x := by
  let i : CommRingCat.of k ⟶ Γ(X.left, ⊤) :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop
  let : Algebra k Γ(X.left, ⊤) := i.hom.toAlgebra
  have hi : i.hom.Finite :=
    X.hom.finite_appTop.comp (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.finite
  refine ⟨inferInstance, hi, ?_⟩
  have : IsAffine X.left := isAffine_of_isAffineHom X.hom
  intro φ x
  let ψ : Γ(X.left, ⊤) ⟶ CommRingCat.of k := CommRingCat.ofHom φ.toRingHom
  let q : Spec (.of k) ⟶ X.left := Spec.map ψ ≫ X.left.isoSpec.inv
  have hψ : i ≫ ψ = 𝟙 (CommRingCat.of k) := by
    apply CommRingCat.hom_ext
    ext r
    exact φ.commutes r
  have hw : q ≫ X.hom = 𝟙 (Spec (.of k)) := by
    unfold q
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality,
      Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← Category.assoc, hψ, Spec.map_id]
  let t : 𝟙_ (Over (Spec (.of k))) ⟶ X := Over.homMk q hw
  have ht : q ≫ e.left = q := congrArg Over.Hom.left (h t)
  have he : e.left.appTop ≫ ψ = ψ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← cancel_mono X.left.isoSpec.inv, Category.assoc,
      Scheme.isoSpec_inv_naturality, ← Category.assoc]
    exact ht
  exact congrArg (fun f : Γ(X.left, ⊤) ⟶ CommRingCat.of k ↦ f x) he

/-- An endomorphism fixing all geometric points of a finite scheme acts as
the identity after post-composing with a sufficiently high Frobenius power. -/
theorem exists_absoluteFrobeniusPow_comp_eq (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] [IsAlgClosed k] (X : Over (Spec (.of k))) [IsFinite X.hom] (e : X ⟶ X)
    (h : ∀ t : 𝟙_ (Over (Spec (.of k))) ⟶ X, t ≫ e = t) :
    ∃ n : ℕ, 0 < n ∧ e.left ≫ absoluteFrobeniusPow p k X n = absoluteFrobeniusPow p k X n := by
  obtain ⟨a, hfin, he⟩ := exists_algebra_of_finite k X e h
  let : Algebra k Γ(X.left, ⊤) := a
  obtain ⟨n, hn, hpow⟩ := exists_pow_eq_of_points p k Γ(X.left, ⊤) e.left.appTop.hom he
  have : IsAffine X.left := isAffine_of_isAffineHom X.hom
  refine ⟨n, hn, ext_of_isAffine ?_⟩
  rw [Scheme.Hom.comp_appTop]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change e.left.appTop.hom ((absoluteFrobeniusPow p k X n).appTop x) =
    (absoluteFrobeniusPow p k X n).appTop x
  rw [absoluteFrobeniusPow_appTop, map_pow]
  exact hpow x

open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.DefinitionsTorsion.Construction
  (torsionScheme torsionInclusion torsionPointsEquiv)

/-- **Standard result.** Frobenius is nilpotent on the `p`-torsion of an abelian variety of
`p`-rank zero. Let `A` be an abelian variety over an algebraically closed field `k` of
characteristic `p` with no nonzero `k`-point of order `p`. Then some iterated relative Frobenius
`F^N`, `N ≥ 1`, kills the `p`-torsion subgroup scheme `A[p]`, tested on points with values in
every `k`-scheme `T` and stated through the absolute Frobenius of `A` (see the module docstring).

Proof: `A[p]` is a finite group scheme ((5.20)–(5.22)) with `A[p](k) = 0`, so it is connected
(van der Geer–Moonen, *Abelian varieties*, (4.45)); its rank is a power `p^n` ((4.47)), and the
augmentation ideal `I` of its coordinate ring satisfies `I^(p^n) = 0` (Exercise (4.4)(ii)).
Hence `F^n` kills `A[p]`. The draft uses this at `intnorms.tex`, lines 115–117, for the dual of
the special fibre.

Here the torsion scheme is finite by `AV.torsionScheme_finite_flat`. Each prime quotient
of its coordinate algebra is the ground field. Thus the unique geometric point detects
functions modulo the nilradical, and the dimension of the algebra bounds the required
nilpotence exponent. -/
theorem exists_absoluteFrobeniusPow_kills_pTorsion (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] [IsAlgClosed k] (A : AbelianScheme (Spec (.of k)))
    (hA : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver, x ^ p = 1 → x = 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ (T : Over (Spec (.of k))) (y : T ⟶ A.toOver), y ^ p = 1 →
      y.left ≫ absoluteFrobeniusPow p k A.toOver N =
        (1 : T ⟶ A.toOver).left ≫ absoluteFrobeniusPow p k A.toOver N := by
  let X := torsionScheme A.toOver p
  let i := torsionInclusion A.toOver p
  let E := torsionPointsEquiv A.toOver p
  have : IsFinite X.hom := (AV.torsionScheme_finite_flat A.toOver p (Fact.out : p.Prime).pos).1
  let e : X ⟶ X := (E X).symm ⟨1, one_pow _⟩
  have hei : e ≫ i = 1 := congrArg Subtype.val ((E X).apply_symm_apply ⟨1, one_pow _⟩)
  have he (t : 𝟙_ (Over (Spec (.of k))) ⟶ X) : t ≫ e = t := by
    apply (E _).injective
    apply Subtype.ext
    exact (hA _ (E _ (t ≫ e)).2).trans (hA _ (E _ t).2).symm
  obtain ⟨n, hn, h⟩ := exists_absoluteFrobeniusPow_comp_eq p k X e he
  refine ⟨n, hn, fun T y hy ↦ ?_⟩
  let t : T ⟶ X := (E T).symm ⟨y, hy⟩
  have hti : t ≫ i = y := congrArg Subtype.val ((E T).apply_symm_apply ⟨y, hy⟩)
  have htei : t ≫ e ≫ i = 1 := by rw [hei, MonObj.comp_one]
  rw [← hti, ← htei, Over.comp_left, Over.comp_left, Over.comp_left,
    Category.assoc, Category.assoc, Category.assoc,
    ← absoluteFrobeniusPow_naturality p k X A.toOver i.left, ← Category.assoc e.left, h]

end SectionConjecture.Standard
