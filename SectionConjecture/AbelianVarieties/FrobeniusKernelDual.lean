import SectionConjecture.AbelianVarieties.FrobeniusKernelDual.DualKernel
import SectionConjecture.AbelianVarieties.FrobeniusKernelDual.Iterate
import OAI.AlgebraicGeometry.Picard.Homomorphisms.GroupDescent
import SectionConjecture.Standard.DualIsogeny
import SectionConjecture.Standard.FrobeniusPTorsion
import OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledIsogenyCount

/-!
# Points killed by `F^N` are killed by `p^(N-1)`, from the dual

Draft §2, proof of Lemma 2.2 (`intnorms.tex`, lines 113–122). Let `A` be an abelian variety
over an algebraically closed field `k` of characteristic `p`, with dual `Aᵗ`. If some iterated
relative Frobenius `F^N` kills `Aᵗ[p]`, then `F^N = ψ ∘ [p]` on `Aᵗ`. Dualizing, with
Frobenius–Verschiebung duality, gives `[p^N] = V^N F^N = [p] ψᵗ F^N` on `A`, and cancelling `[p]`
gives `[p^(N-1)] = ψᵗ F^N`. So every point of `A` killed by `F^N` is killed by `p^(N-1)`.

As in `Standard/FrobeniusPTorsion.lean`, "killed by `F^N`" is stated through the absolute
Frobenius (`Standard.absoluteFrobeniusPow`): `x ≫ Frob^N = 1 ≫ Frob^N`.

The file also imports the standard results and the isogeny count of openai/math
(`UnbundledIsogenyCount`) that `Standard.exists_iterateVerschiebung_eq_one` combines with this
step.
-/

noncomputable section

-- Keep the original inference of morphism types when importing the group scheme lemmas.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)

open UnbundledDualPullback.Construction.UnbundledPicard (dualPicardPullback)

namespace SectionConjecture.AV

/-- If an fpqc group homomorphism `f` kills `p`-torsion and `f ≫ g = [m * p]`,
then `g` has `m`-torsion kernel. This is the fpqc descent step used in the proof of
Lemma 2.2 (Draft, `intnorms.tex`, lines 117–122). -/
theorem pow_eq_one_of_comp_eq_one {S : Scheme.{0}} {A B : Over S} [GrpObj A] [GrpObj B]
    (f : A ⟶ B) [IsMonHom f] [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (g : B ⟶ A) (m p : ℕ) (hfg : f ≫ g = (𝟙 A) ^ (m * p))
    (h : ∀ (T : Over S) (y : T ⟶ A), y ^ p = 1 → y ≫ f = 1)
    (T : Over S) (x : T ⟶ B) (hx : x ≫ g = 1) : x ^ m = 1 := by
  let U : Over S := Over.mk (Limits.pullback.fst x.left f.left ≫ T.hom)
  let π : U ⟶ T := Over.homMk (Limits.pullback.fst x.left f.left) rfl
  let y : U ⟶ A := Over.homMk (Limits.pullback.snd x.left f.left) (by
    change Limits.pullback.snd _ _ ≫ A.hom = Limits.pullback.fst _ _ ≫ T.hom
    rw [← Over.w f, ← Category.assoc, ← Limits.pullback.condition, Category.assoc, Over.w x])
  have hπy : π ≫ x = y ≫ f := Over.OverMorphism.ext Limits.pullback.condition
  have : Flat π.left := inferInstanceAs (Flat (Limits.pullback.fst x.left f.left))
  have : Surjective π.left := inferInstanceAs (Surjective (Limits.pullback.fst x.left f.left))
  have : QuasiCompact π.left := inferInstanceAs (QuasiCompact (Limits.pullback.fst x.left f.left))
  have : EffectiveEpi π :=
    OAI.AlgebraicGeometry.Picard.Homomorphisms.GroupDescent.Construction.effectiveEpi_over_of_fpqc π
  have hy : (y ^ m) ^ p = 1 := calc
    (y ^ m) ^ p = y ≫ (𝟙 A) ^ (m * p) := by
      rw [← pow_mul, MonObj.comp_pow, Category.comp_id]
    _ = π ≫ (x ≫ g) := by
      rw [← hfg, ← Category.assoc, ← hπy, Category.assoc]
    _ = 1 := by rw [hx, MonObj.comp_one]
  apply (cancel_epi π).mp
  rw [MonObj.comp_pow, hπy, ← MonObj.pow_comp, h U (y ^ m) hy, MonObj.comp_one]

/-- If an iterated Frobenius `F^N` kills the `p`-torsion of the dual `Aᵗ` (given by
`D`), then every point of `A` killed by `F^N` is killed by `p^(N-1)`. Draft, proof of Lemma 2.2
(`intnorms.tex`, lines 117–122): from `F^N = ψ ∘ [p]` on `Aᵗ`, dualizing and using
Frobenius–Verschiebung duality (`intnorms.tex`, line 119, citing Mumford, *Abelian varieties*,
§15; van der Geer–Moonen, *Abelian varieties*, (7.34), with `Ker(f)ᴰ ≅ Ker(fᵗ)` (7.5) and
biduality (7.9)) gives `[p^N] = [p] ψᵗ F^N`; cancelling `[p]` (a homomorphism from an abelian
variety to the finite group scheme `A[p]` is zero) gives `[p^(N-1)] = ψᵗ F^N`.

We use the equivalent kernel argument. A point in the kernel of the dual isogeny
lifts fpqc locally along Frobenius on the dual. Its lift raised to `p^(N-1)` belongs
to the `p`-torsion, so the hypothesis kills this power after applying Frobenius.
Cartier characters then detect the same annihilator on the original kernel. -/
theorem pow_eq_one_of_absoluteFrobenius_pow_of_dual (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] [IsAlgClosed k] (A : AbelianScheme (Spec (.of k)))
    (D : UnbundledDualData.Construction.UnbundledPicard.DualData A.toOver) (N : ℕ)
    (hD : ∀ (T : Over (Spec (.of k))) (y : T ⟶ D.abelian), y ^ p = 1 →
      y.left ≫ Standard.absoluteFrobeniusPow p k D.abelian N =
        (1 : T ⟶ D.abelian).left ≫ Standard.absoluteFrobeniusPow p k D.abelian N)
    (T : Over (Spec (.of k))) (x : T ⟶ A.toOver)
    (hx : x.left ≫ Standard.absoluteFrobeniusPow p k A.toOver N =
      (1 : T ⟶ A.toOver).left ≫ Standard.absoluteFrobeniusPow p k A.toOver N) :
    x ^ (p ^ (N - 1)) = 1 := by
  cases N with
  | zero =>
    have h : x.left = (1 : T ⟶ A.toOver).left := by
      change x.left ≫ 𝟙 _ = (1 : T ⟶ A.toOver).left ≫ 𝟙 _ at hx
      simpa only [Category.comp_id] using hx
    simpa using (Over.OverMorphism.ext h : x = 1)
  | succ n =>
    obtain ⟨B, E, f, g, hf, hg, h⟩ := exists_dual_frobenius_iterate p k A D (n + 1)
    have := hf.isMonHom
    have := hf.finite
    have := hf.flat
    have := hf.surj
    have hfp : LocallyOfFinitePresentation (f.left ≫ B.toOver.hom) := by
      rw [Over.w]
      infer_instance
    have : LocallyOfFinitePresentation f.left :=
      FinitePresentation.Construction.locallyOfFinitePresentation_of_comp_of_finiteType
        hfp inferInstance
    have := hg.isMonHom
    have := hg.finite
    have := hg.flat
    have := hg.surj
    have h' : g ≫ dualPicardPullback D E f = (𝟙 D.abelian) ^ (p ^ n * p) := by
      rw [← pow_succ]
      exact h
    exact pow_eq_one_of_dual_kernel D E f (p ^ n)
      (pow_eq_one_of_comp_eq_one g _ (p ^ n) p h'
        fun U y hy ↦ hg.comp_eq_one y (hD U y hy)) T x (hf.comp_eq_one x hx)

end SectionConjecture.AV
