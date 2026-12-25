import SectionConjecture.Standard.FrobeniusPTorsion
import OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledDualFrobenius
import OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledDualGroupComparison

/-!
# Iterating relative Frobenius on an abelian variety and its dual

Draft §2, proof of Lemma 2.2 (`intnorms.tex`, lines 117–122). We record the projection
from the iterated twist to the original scheme so we can detect the relative kernel
using the absolute Frobenius. Functoriality of pullback reduces the duality calculation
to a single Frobenius step.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open UnbundledDualData.Construction.UnbundledPicard (DualData)
open UnbundledDualPullback.Construction.UnbundledPicard
open UnbundledPoincareDetection.Construction.UnbundledPicard (poincareClass)
open SheafMaps.Construction
  (relativePicardPullback relativePicardPullback_toRelativePicard_apply)
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.PicardSheaf
  (toRelativePicard)
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle
  (classOf pullbackClass pullbackClass_id pullbackClass_comp)
open AbelianSchemes.Construction (AbelianScheme)
open UnbundledDualGroupComparison.Construction.UnbundledPicard

namespace SectionConjecture.AV

section Pullback

variable {S : Scheme.{0}} {A B C : Over S} [GrpObj A] [GrpObj B] [GrpObj C]
    (D : DualData A) (E : DualData B) (H : DualData C)

omit [GrpObj A] in
/-- Pulling back the Poincaré class of `x` along `f` is represented by the pullback of the
universal line bundle first along `x ▷ B` and then along `T ◁ f`. -/
private theorem pullback_poincareClass (f : A ⟶ B) {T : Over S} (x : T ⟶ E.abelian) :
    (relativePicardPullback f).hom.app (.op T) (poincareClass E x) =
      (toRelativePicard A).app (.op T) (pullbackClass (T ◁ f).left
        (pullbackClass (x ▷ B).left (classOf E.poincare))) := by
  dsimp only [poincareClass]
  exact relativePicardPullback_toRelativePicard_apply f T
    (pullbackClass (x ▷ B).left (classOf E.poincare))

/-- The dual of the identity homomorphism is the identity. -/
theorem dualPicardPullback_id : dualPicardPullback D D (𝟙 A) = 𝟙 D.abelian := by
  symm
  refine dualPicardPullback_unique D D (𝟙 A) (𝟙 D.abelian) fun T x => ?_
  have hq : ∀ q, pullbackClass (T ◁ 𝟙 A).left q = q := fun q =>
    (congrArg (fun z : T ⊗ A ⟶ T ⊗ A => pullbackClass z.left q)
      (MonoidalCategory.whiskerLeft_id T A)).trans (pullbackClass_id q)
  have h₁ := congrArg (fun y : T ⟶ D.abelian => poincareClass D y) (Category.comp_id x)
  have h₂ := congrArg (fun y => (toRelativePicard A).app (.op T) y)
    (hq (pullbackClass (x ▷ A).left (classOf D.poincare)))
  exact h₁.trans ((pullback_poincareClass D (𝟙 A) x).trans h₂).symm

/-- Dual pullback is contravariantly functorial: the dual of `f ≫ g` is the dual of `g`
followed by the dual of `f`. -/
theorem dualPicardPullback_comp (f : A ⟶ B) (g : B ⟶ C) [IsMonHom f] [IsMonHom g] :
    dualPicardPullback D H (f ≫ g) =
      dualPicardPullback E H g ≫ dualPicardPullback D E f := by
  symm
  refine dualPicardPullback_unique D H (f ≫ g)
    (dualPicardPullback E H g ≫ dualPicardPullback D E f) fun T x => ?_
  have hq : ∀ q, pullbackClass (T ◁ (f ≫ g)).left q =
      pullbackClass (T ◁ f).left (pullbackClass (T ◁ g).left q) := fun q =>
    (congrArg (fun z : T ⊗ A ⟶ T ⊗ C => pullbackClass z.left q)
      (MonoidalCategory.whiskerLeft_comp T f g)).trans
      (pullbackClass_comp (T ◁ f).left (T ◁ g).left q)
  have h₁ := congrArg (fun y : T ⟶ D.abelian => poincareClass D y)
    (Category.assoc x (dualPicardPullback E H g) (dualPicardPullback D E f)).symm
  have h₂ := dualPicardPullback_poincare D E f (x ≫ dualPicardPullback E H g)
  have h₃ := congrArg (fun y => (relativePicardPullback f).hom.app (.op T) y)
    ((dualPicardPullback_poincare E H g x).trans (pullback_poincareClass H g x))
  have h₄ := relativePicardPullback_toRelativePicard_apply f T
    (pullbackClass (T ◁ g).left (pullbackClass (x ▷ C).left (classOf H.poincare)))
  have h₅ := congrArg (fun y => (toRelativePicard A).app (.op T) y)
    (hq (pullbackClass (x ▷ C).left (classOf H.poincare)))
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans
    (h₅.symm.trans (pullback_poincareClass H (f ≫ g) x).symm))))

end Pullback

section Iteration

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]

/-- A relative Frobenius iterate together with a projection to the original scheme.
The projection and the structure map jointly determine a point on the twist. -/
structure IsFrobeniusIterate (n : ℕ) {X Y : Over (Spec (.of k))} [GrpObj X] [GrpObj Y]
    (f : X ⟶ Y) : Prop where
  /-- Iterated Frobenius preserves the group law. -/
  isMonHom : IsMonHom f
  /-- The relative Frobenius of a smooth group is finite. -/
  finite : IsFinite f.left
  /-- The relative Frobenius of a smooth group is flat. -/
  flat : Flat f.left
  /-- Relative Frobenius is surjective. -/
  surj : Surjective f.left
  /-- Composing with the projection gives the absolute Frobenius iterate. -/
  projection : ∃ q : Y.left ⟶ X.left,
    f.left ≫ q = Standard.absoluteFrobeniusPow p k X n ∧
    ∀ (T : Scheme.{0}) (a b : T ⟶ Y.left), a ≫ q = b ≫ q → a ≫ Y.hom = b ≫ Y.hom → a = b

variable {p k}

/-- A point killed by absolute Frobenius is killed by the corresponding relative iterate. -/
theorem IsFrobeniusIterate.comp_eq_one {n : ℕ} {X Y : Over (Spec (.of k))}
    [GrpObj X] [GrpObj Y] {f : X ⟶ Y} (hf : IsFrobeniusIterate p k n f)
    {T : Over (Spec (.of k))} (x : T ⟶ X)
    (hx : x.left ≫ Standard.absoluteFrobeniusPow p k X n =
      (1 : T ⟶ X).left ≫ Standard.absoluteFrobeniusPow p k X n) : x ≫ f = 1 := by
  obtain ⟨q, hq, hmono⟩ := hf.projection
  have := hf.isMonHom
  apply Over.OverMorphism.ext
  apply hmono
  · rw [← hq, ← Category.assoc, ← Category.assoc, ← Over.comp_left, ← Over.comp_left,
      MonObj.one_comp] at hx
    exact hx
  · rw [Over.w, Over.w]

/-- The identity is the zeroth relative Frobenius. -/
theorem isFrobeniusIterate_zero (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (X : Over (Spec (.of k))) [GrpObj X] : IsFrobeniusIterate p k 0 (𝟙 X) := by
  refine ⟨inferInstance, inferInstanceAs (IsFinite (𝟙 X.left)),
    inferInstanceAs (Flat (𝟙 X.left)), inferInstanceAs (Surjective (𝟙 X.left)),
    𝟙 _, Category.id_comp _, ?_⟩
  intro T a b h _
  simpa only [Category.comp_id] using h

/-- Add one relative Frobenius, composing the projections of the two twists. -/
theorem IsFrobeniusIterate.step {n : ℕ} {X Y : Over (Spec (.of k))} [GrpObj X] [GrpObj Y]
    [Smooth Y.hom] {f : X ⟶ Y} (hf : IsFrobeniusIterate p k n f)
    (hS : (p : Γ(Spec (.of k), ⊤)) = 0) :
    letI := Group.Construction.frobeniusTwist_grp p Fact.out hS Y
    IsFrobeniusIterate p k (n + 1)
      (f ≫ Frobenius.Construction.relativeFrobenius p Fact.out hS Y) := by
  let F := Frobenius.Construction.relativeFrobenius p Fact.out hS Y
  let σ := Frobenius.Construction.absoluteFrobenius p Fact.out (Spec (.of k)) hS
  have := hf.isMonHom
  have := hf.finite
  have := hf.flat
  have := hf.surj
  let := Group.Construction.frobeniusTwist_grp p Fact.out hS Y
  have : IsMonHom F := Group.Construction.relativeFrobenius_isMonHom p Fact.out hS Y
  have : IsFinite F.left := Properties.Construction.relativeFrobenius_finite p Fact.out hS Y
  have : Flat F.left := Smooth.Construction.relativeFrobenius_smooth_flat p Fact.out hS Y
  have : Surjective F.left := Properties.Construction.relativeFrobenius_surjective p Fact.out hS Y
  refine ⟨inferInstanceAs (IsMonHom (f ≫ F)), inferInstanceAs (IsFinite (f.left ≫ F.left)),
    inferInstanceAs (Flat (f.left ≫ F.left)), inferInstanceAs (Surjective (f.left ≫ F.left)), ?_⟩
  obtain ⟨q, hq, hmono⟩ := hf.projection
  refine ⟨Limits.pullback.fst Y.hom σ ≫ q, ?_, ?_⟩
  · change (f.left ≫ F.left) ≫ Limits.pullback.fst Y.hom σ ≫ q = _
    have hX := Frobenius.Construction.prime_eq_zero_of_map p hS X.hom
    have hY := Frobenius.Construction.prime_eq_zero_of_map p hS Y.hom
    have hF : F.left ≫ Limits.pullback.fst Y.hom σ =
        Frobenius.Construction.absoluteFrobenius p Fact.out Y.left hY :=
      Frobenius.Construction.relativeFrobenius_comp_fst p Fact.out hS Y
    have hq' := Frobenius.Construction.absoluteFrobenius_naturality p Fact.out hY hX q
    calc
      _ = f.left ≫ (F.left ≫ Limits.pullback.fst Y.hom σ) ≫ q := by
        rw [Category.assoc]
        exact congrArg (f.left ≫ ·) (Category.assoc F.left (Limits.pullback.fst Y.hom σ) q).symm
      _ = (f.left ≫ q) ≫ Frobenius.Construction.absoluteFrobenius p Fact.out X.left hX :=
        by rw [hF, hq', Category.assoc]
      _ = _ := by
        rw [hq]
        unfold Standard.absoluteFrobeniusPow
        rw [pow_succ']
        rfl
  · intro T a b h₁ h₂
    apply Limits.pullback.hom_ext _ h₂
    apply hmono
    · exact (Category.assoc a (Limits.pullback.fst Y.hom σ) q).trans
        (h₁.trans (Category.assoc b (Limits.pullback.fst Y.hom σ) q).symm)
    · have h (c : T ⟶ Limits.pullback Y.hom σ) :
          (c ≫ Limits.pullback.fst Y.hom σ) ≫ Y.hom =
          (c ≫ Limits.pullback.snd Y.hom σ) ≫ σ := by
        rw [Category.assoc, Limits.pullback.condition, Category.assoc]
      exact (h a).trans ((congrArg (· ≫ σ) h₂).trans (h b).symm)

end Iteration

section IteratedDual

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (A : AbelianScheme (Spec (.of k))) (D : DualData A.toOver)

/-- Iterating relative Frobenius on an abelian variety and on its dual gives
isogenies `f` and `g` with `fᵗ ∘ g = [p^n]` (draft §2, lines 117–122). -/
theorem exists_dual_frobenius_iterate (n : ℕ) :
    ∃ (B : AbelianScheme (Spec (.of k))) (E : DualData B.toOver)
      (f : A.toOver ⟶ B.toOver) (g : D.abelian ⟶ E.abelian)
      (hf : IsFrobeniusIterate p k n f),
      IsFrobeniusIterate p k n g ∧
        (letI := hf.isMonHom
         g ≫ dualPicardPullback D E f = (𝟙 D.abelian) ^ (p ^ n)) := by
  induction n with
  | zero =>
    refine ⟨A, D, 𝟙 _, 𝟙 _, isFrobeniusIterate_zero p k _, isFrobeniusIterate_zero p k _, ?_⟩
    rw [Category.id_comp, dualPicardPullback_id, pow_zero, pow_one]
  | succ n ih =>
    obtain ⟨B, E, f, g, hf, hg, h⟩ := ih
    have := hf.isMonHom
    have := hg.isMonHom
    have hS := Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)
    let σ := Frobenius.Construction.absoluteFrobenius p Fact.out (Spec (.of k)) hS
    let B' := B.pullback σ
    let E' : DualData B'.toOver := E.pullback σ
    let u : B.toOver ⟶ B'.toOver :=
      Frobenius.Construction.relativeFrobenius p Fact.out hS B.toOver
    let v : E.abelian ⟶ E'.abelian :=
      Frobenius.Construction.relativeFrobenius p Fact.out hS E.abelian
    have : IsMonHom u := Group.Construction.relativeFrobenius_isMonHom p Fact.out hS B.toOver
    have hv : v ≫ dualPicardPullback E E' u = (𝟙 E.abelian) ^ p :=
      frobenius_dual_givenGroupPow E p Fact.out hS
    refine ⟨B', E', f ≫ u, g ≫ v, hf.step hS, hg.step hS, ?_⟩
    have hgp : g ≫ (𝟙 E.abelian) ^ p = ((𝟙 D.abelian) ^ p) ≫ g := by
      rw [MonObj.comp_pow, MonObj.pow_comp, Category.comp_id, Category.id_comp]
    change g ≫ dualPicardPullback D E f = _ at h
    change (g ≫ v) ≫ dualPicardPullback D E' (f ≫ u) = _
    rw [dualPicardPullback_comp D E E' f u, Category.assoc, ← Category.assoc v, hv,
      ← Category.assoc, hgp, Category.assoc, h, MonObj.comp_pow, Category.comp_id,
      ← pow_mul, pow_succ']

end IteratedDual

end SectionConjecture.AV
