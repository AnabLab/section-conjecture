import SectionConjecture.Standard.VerschiebungNilpotent
import OAI.AlgebraicGeometry.Picard.Homomorphisms.GroupDescent
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.AbelianGeometric
import OAI.AlgebraicGeometry.AbelianScheme.CartierDuality.MultiplicationFlat
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.CubicalMultiplicationIs
import OAI.AlgebraicGeometry.FormalGeometry.Completion.CubeIdentity

/-!
# Factoring `[p^(N-1)]` through `F^N` when `V^N` kills the `p`-torsion

Draft §2, Lemma 2.2 (`intnorms.tex`, lines 113–126). Let `A` be an abelian variety over an
algebraically closed field `k` of characteristic `p`. Write `F^n : A → A^{(p^n)}` for the
iterated relative Frobenius (`iterateRelativeFrobenius`) and `V^n` for the iterated
Verschiebung, so that `F^n ≫ V^n = [p^n]` (van der Geer–Moonen, *Abelian varieties*, (5.21)).

Suppose that `V^N` kills the `p`-torsion of `A^{(p^N)}`, with `N ≥ 1`. Multiplication by `p` on
`A^{(p^N)}` is finite, flat and surjective, so `V^N` descends along it: `V^N = [p] ≫ φ`. Since
`[p]` on `A` is an epimorphism, cancelling it in `[p] ≫ F^N ≫ φ = F^N ≫ V^N = [p] ≫ [p^(N-1)]`
gives `F^N ≫ φ = [p^(N-1)]` (`exists_iterateRelativeFrobenius_comp_eq_pow`). Hence every point
killed by `F^N` is killed by `p^(N-1)` (`pow_eq_one_of_comp_iterateRelativeFrobenius`). In the
draft, `φ` is the dual `ψᵛ` of the factorization `F^D = ψ ∘ [p]` on the dual abelian variety.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)
open SectionConjecture.Standard (abelianFrobeniusTwist iterateVerschiebung)

namespace SectionConjecture.AV

section Iterate

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]

/-- The iterated relative Frobenius
`F^n = F_{A^{(p^(n-1))}} ∘ ⋯ ∘ F_{A^{(p)}} ∘ F_A : A → A^{(p^n)}`
(van der Geer–Moonen, *Abelian varieties*, (5.21)). -/
def iterateRelativeFrobenius : (n : ℕ) → (A : AbelianScheme (Spec (.of k))) →
    A.toOver ⟶ ((abelianFrobeniusTwist p k)^[n] A).toOver
  | 0, _ => 𝟙 _
  | n + 1, A => Frobenius.Construction.relativeFrobenius p Fact.out
      (Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)) A.toOver ≫
        iterateRelativeFrobenius n (abelianFrobeniusTwist p k A)

/-- The iterated relative Frobenius is a homomorphism. -/
instance isMonHom_iterateRelativeFrobenius (n : ℕ) (A : AbelianScheme (Spec (.of k))) :
    IsMonHom (iterateRelativeFrobenius p k n A) := by
  induction n generalizing A with
  | zero => exact inferInstanceAs (IsMonHom (𝟙 _))
  | succ n ih =>
    have := ih (abelianFrobeniusTwist p k A)
    exact inferInstanceAs (IsMonHom (Frobenius.Construction.relativeFrobenius p Fact.out
      (Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)) A.toOver ≫
        iterateRelativeFrobenius p k n (abelianFrobeniusTwist p k A)))

variable {p k} in
/-- If `F^N ≫ φ = [p^(N-1)]` for a homomorphism `φ`, then every point killed by `F^N` is killed
by `p^(N-1)`. -/
theorem pow_eq_one_of_comp_iterateRelativeFrobenius {A : AbelianScheme (Spec (.of k))} {N : ℕ}
    {φ : ((abelianFrobeniusTwist p k)^[N] A).toOver ⟶ A.toOver} [IsMonHom φ]
    (hφ : iterateRelativeFrobenius p k N A ≫ φ = (𝟙 A.toOver) ^ (p ^ (N - 1)))
    {T : Over (Spec (.of k))} (x : T ⟶ A.toOver)
    (hx : x ≫ iterateRelativeFrobenius p k N A = 1) :
    x ^ (p ^ (N - 1)) = 1 := by
  rw [← Category.comp_id x, ← MonObj.comp_pow, ← hφ, ← Category.assoc, hx, MonObj.one_comp]

variable [PerfectRing k p]

/-- The iterated Verschiebung is a homomorphism. -/
instance isMonHom_iterateVerschiebung (n : ℕ) (A : AbelianScheme (Spec (.of k))) :
    IsMonHom (iterateVerschiebung p k n A) := by
  induction n generalizing A with
  | zero => exact inferInstanceAs (IsMonHom (𝟙 _))
  | succ n ih =>
    have := ih (abelianFrobeniusTwist p k A)
    exact inferInstanceAs (IsMonHom (iterateVerschiebung p k n (abelianFrobeniusTwist p k A) ≫
      Verschiebung.Construction.verschiebung p k A.toOver))

/-- `F^n ≫ V^n = [p^n]` (van der Geer–Moonen, *Abelian varieties*, (5.21)). -/
theorem iterateRelativeFrobenius_comp_iterateVerschiebung (n : ℕ)
    (A : AbelianScheme (Spec (.of k))) :
    iterateRelativeFrobenius p k n A ≫ iterateVerschiebung p k n A = (𝟙 A.toOver) ^ (p ^ n) := by
  induction n generalizing A with
  | zero => simp [iterateRelativeFrobenius, iterateVerschiebung]
  | succ n ih =>
    show (Frobenius.Construction.relativeFrobenius p Fact.out
        (Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)) A.toOver ≫
          iterateRelativeFrobenius p k n (abelianFrobeniusTwist p k A)) ≫
      (iterateVerschiebung p k n (abelianFrobeniusTwist p k A) ≫
        Verschiebung.Construction.verschiebung p k A.toOver) = _
    rw [Category.assoc, ← Category.assoc (iterateRelativeFrobenius p k n _), ih,
      MonObj.pow_comp, Category.id_comp, MonObj.comp_pow,
      Verschiebung.Construction.frobenius_comp_verschiebung, ← pow_mul, pow_succ']

end Iterate

/-- The inclusion of the kernel of `[n]` is killed by `n`. -/
theorem kernelInclusion_pow_eq_one {S : Scheme} {B : Over S} [GrpObj B] (n : ℕ) :
    Kernel.Construction.kernelInclusion ((𝟙 B) ^ n) ^ n = 1 := by
  have h := Limits.equalizer.condition ((𝟙 B) ^ n) 1
  rw [MonObj.comp_one] at h
  rw [← Category.comp_id (Kernel.Construction.kernelInclusion _), ← MonObj.comp_pow]
  exact h

section AlgClosed

variable {k : Type} [Field k] [IsAlgClosed k] (B : AbelianScheme (Spec (.of k)))

open OAI.AlgebraicGeometry.Quotients.FiniteDescent
  OAI.AlgebraicGeometry.FormalGeometry.Completion in
/-- Multiplication by `n ≥ 1` on an abelian variety over an algebraically closed field is
finite. -/
theorem isFinite_id_pow_left (n : ℕ) (hn : 0 < n) : IsFinite ((𝟙 B.toOver) ^ n).left := by
  have : GeometricallyIntegral B.toOver.hom :=
    AbelianGeometric.Construction.AbelianGeometricIntegral.geometricallyIntegral B.toOver
  exact CubicalMultiplicationIs.Construction.CubicalMultiplication.isFinite B.toOver
    (CubeIdentity.Construction.lineBundle_isCubical B.toOver) n hn

open OAI.AlgebraicGeometry.AbelianScheme.CartierDuality.MultiplicationFlat.Construction in
/-- Multiplication by `n ≥ 1` on an abelian variety over an algebraically closed field is
surjective and flat. -/
theorem surjective_flat_id_pow_left (n : ℕ) (hn : 0 < n) :
    Surjective ((𝟙 B.toOver) ^ n).left ∧ Flat ((𝟙 B.toOver) ^ n).left := by
  have := isFinite_id_pow_left B n hn
  exact Multiplication.surjective_flat_power_of_isFinite B.toOver n

/-- Multiplication by `n ≥ 1` on an abelian variety over an algebraically closed field is an
epimorphism: it is finite, flat and surjective, hence an fpqc covering. -/
theorem epi_id_pow (n : ℕ) (hn : 0 < n) : Epi ((𝟙 B.toOver) ^ n) := by
  obtain ⟨_, _⟩ := surjective_flat_id_pow_left B n hn
  have := isFinite_id_pow_left B n hn
  have : EffectiveEpi ((𝟙 B.toOver) ^ n) :=
    GroupDescent.Construction.effectiveEpi_over_of_fpqc _
  infer_instance

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- If `V^N` kills the `p`-torsion of `A^{(p^N)}`, with `N ≥ 1`, then `[p^(N-1)]` factors
through `F^N`. Descend `V^N` along `[p]` on `A^{(p^N)}` to `φ`, and cancel the epimorphism
`[p]` in `[p] ≫ F^N ≫ φ = F^N ≫ V^N = [p^N]` (draft §2, `intnorms.tex`, lines 118–124). -/
theorem exists_iterateRelativeFrobenius_comp_eq_pow (A : AbelianScheme (Spec (.of k))) {N : ℕ}
    (hN : 0 < N)
    (hV : ∀ (T : Over (Spec (.of k))) (y : T ⟶ ((abelianFrobeniusTwist p k)^[N] A).toOver),
      y ^ p = 1 → y ≫ iterateVerschiebung p k N A = 1) :
    ∃ φ : ((abelianFrobeniusTwist p k)^[N] A).toOver ⟶ A.toOver, IsMonHom φ ∧
      iterateRelativeFrobenius p k N A ≫ φ = (𝟙 A.toOver) ^ (p ^ (N - 1)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨_, _⟩ := surjective_flat_id_pow_left ((abelianFrobeniusTwist p k)^[N] A) p hp
  have := isFinite_id_pow_left ((abelianFrobeniusTwist p k)^[N] A) p hp
  have : IsMonHom ((𝟙 ((abelianFrobeniusTwist p k)^[N] A).toOver) ^ p) :=
    GroupDescent.Construction.groupHom_pow_isMonHom _ p
  obtain ⟨φ, ⟨hφ, hφV⟩, -⟩ := GroupDescent.Construction.exists_unique_groupDescent_of_fpqc
    ((𝟙 ((abelianFrobeniusTwist p k)^[N] A).toOver) ^ p) (iterateVerschiebung p k N A)
    (hV _ _ (kernelInclusion_pow_eq_one p))
  refine ⟨φ, hφ, ?_⟩
  have := epi_id_pow A p hp
  apply (cancel_epi ((𝟙 A.toOver) ^ p)).mp
  rw [← Category.assoc, MonObj.pow_comp, Category.id_comp,
    ← Category.comp_id (iterateRelativeFrobenius p k N A), ← MonObj.comp_pow, Category.assoc, hφV,
    iterateRelativeFrobenius_comp_iterateVerschiebung, MonObj.comp_pow, Category.comp_id,
    ← pow_mul, ← pow_succ', Nat.sub_add_cancel hN]

end AlgClosed

end SectionConjecture.AV
