import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import OAI.NumberTheory.PiExponent.Geometry.CurveMorphismFinite
import SectionConjecture.Standard.ModelMorphism

/-!
# Finite étale covers at the generic point of a curve

Two facts used to check that a Galois cover of curves is a torsor
(`isIso_sigmaDesc_of_galois`, `Standard/GaloisCurveCover.lean`) at the generic point:
* `isIso_of_isPullback_of_preconnected`: a morphism of finite étale schemes over a connected
  scheme `S` is an isomorphism if its base change to one nonempty `S`-scheme is one;
* `isPullback_generic_of_isFinite`: the generic fibre of a finite morphism of models `P → X`
  of curve function fields `B ⊆ N` is `Spec N`.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- **Standard result.** A morphism of finite étale schemes over a connected scheme `S` is an
isomorphism if its base change to some nonempty `S`-scheme `Y` is an isomorphism.

Here `f : A → B` is a morphism over `S` (structure maps `f ≫ b` and `b`), `A'` and `B'` are the
base changes of `A` and `B` along `g : Y → S` (pullback squares `hA`, `hB`), and `f' : A' → B'`
is the base change of `f`. When `Y` is a geometric point of `S`, this says that the fibre functor
of the Galois category of finite étale covers of `S` reflects isomorphisms: the Stacks Project,
Lemma 58.5.5 (Tag 0BNB).

Proof: `f` is finite and étale, so its rank `finrank f` is locally constant on `B`, and `f` is an
isomorphism iff its rank is `1` (Mathlib's `Scheme.Hom.isIso_iff_finrank_eq`). The set where the
rank isn't `1` is open and closed in `B`, so its image in `S` is open and closed (`b` is finite
and étale). If it were nonempty it would be all of `S`, and so it would meet the image of `Y`;
but over `Y` the rank of `f` is that of `f'`, which is `1`.

Compare `pi1`'s `IsFiniteEtale.isIso_of_isIso_snd` and its instance that `pullback g` reflects
isomorphisms of `FiniteEtale S` (`Pi1/FundamentalGroup/Galois.lean`). -/
theorem isIso_of_isPullback_of_preconnected {S A B Y A' B' : Scheme.{u}} [PreconnectedSpace S]
    [Nonempty Y] (f : A ⟶ B) (b : B ⟶ S) [IsFinite (f ≫ b)] [Etale (f ≫ b)] [IsFinite b]
    [Etale b] (g : Y ⟶ S) {fA : A' ⟶ A} {gA : A' ⟶ Y} (hA : IsPullback fA gA (f ≫ b) g)
    {fB : B' ⟶ B} {gB : B' ⟶ Y} (hB : IsPullback fB gB b g) (f' : A' ⟶ B') [IsIso f']
    (h₁ : f' ≫ fB = fA ≫ f) (h₂ : f' ≫ gB = gA) : IsIso f := by
  have : IsFinite f := IsFinite.of_comp f b
  have : Etale f := MorphismProperty.of_postcomp @Etale (W' := @Etale) f b ‹_› ‹_›
  -- `A'` is also the base change of `f` along `fB`.
  have hsq : IsPullback fA f' f fB :=
    (IsPullback.of_right (by rw [h₂]; exact hA.flip) h₁ hB.flip).flip
  rw [f.isIso_iff_finrank_eq]
  by_contra hne
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hne
  have hV : IsClopen {z | f.finrank z ≠ 1} :=
    (f.isLocallyConstant_finrank.isClopen_fiber 1).compl
  have hbV : b '' {z | f.finrank z ≠ 1} = Set.univ :=
    IsClopen.eq_univ ⟨b.isClosedMap _ hV.1, b.isOpenMap _ hV.2⟩ ⟨b z₀, z₀, hz₀, rfl⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨z, hz, hzy⟩ : g y ∈ b '' {z | f.finrank z ≠ 1} := hbV ▸ Set.mem_univ _
  obtain ⟨w, hw₁, -⟩ := Scheme.Pullback.exists_preimage_pullback z y hzy
  have hw : fB (hB.isoPullback.inv w) = z := by
    rw [← Scheme.Hom.comp_apply, hB.isoPullback_inv_fst, hw₁]
  apply hz
  rw [← hw, ← Scheme.Hom.finrank_of_isPullback fA f' f fB hsq,
    Scheme.Hom.finrank_eq_one_of_isIso]
  rfl

variable {C B N : Type} [Field C] [Field B] [Field N] [Algebra C B] [Algebra C N] [Algebra B N]
  [IsScalarTower C B N]

/-- **Standard result.** The generic fibre of a finite morphism of models of curve function fields
`B ⊆ N` is `Spec N`.

Let `X`, `P` be smooth projective curves over `C` with function fields `B ⊆ N` (flat monomorphisms
`ηX : Spec B → X`, `ηP : Spec N → P`), and let `r : P → X` be finite with
`ηP ≫ r = Spec(B → N) ≫ ηX`. Then `P ×_X Spec B = Spec N`. Algebraically: over an affine open
`Spec A` of `X` with preimage `Spec A'`, `A ⊆ A'` is finite, so `A' ⊗_A B` is a domain integral
over the field `B`, hence a field (M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative
Algebra*, Prop. 5.7), and it lies between `A'` and its fraction field `N`.

Proof: `F = P ×_X Spec B → P` is a flat monomorphism, a base change of `ηX`. A point of `F` lies
over the generic point of `X`; a closed point of `P` would map to a closed point (`r` is finite),
so it lies over the generic point of `P`, like the point of `Spec N`. So `Spec N → F` is
surjective, and it is a flat monomorphism (a base change of `ηP` along `F → P`), hence an
isomorphism. -/
theorem isPullback_generic_of_isFinite (X P : SmoothProjCurve C) (ηX : SAV.spec C B ⟶ X.toOver)
    (hηX : Flat ηX.left ∧ Mono ηX.left) (ηP : SAV.spec C N ⟶ P.toOver)
    (hηP : Flat ηP.left ∧ Mono ηP.left) (r : P.toOver ⟶ X.toOver)
    (hr : ηP ≫ r = SAV.specMap (IsScalarTower.toAlgHom C B N) ≫ ηX) [IsFinite r.left] :
    IsPullback ηP.left (Spec.map (CommRingCat.ofHom (algebraMap B N))) r.left ηX.left := by
  obtain ⟨_, _⟩ := hηX
  obtain ⟨_, _⟩ := hηP
  have : IsIntegral P.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton P.toOver.hom
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have hr' : ηP.left ≫ r.left = Spec.map (CommRingCat.ofHom (algebraMap B N)) ≫ ηX.left :=
    congr($(hr).left)
  let j : Spec (.of N) ⟶ pullback r.left ηX.left := pullback.lift ηP.left _ hr'
  have hj : j ≫ pullback.fst r.left ηX.left = ηP.left := pullback.lift_fst _ _ _
  have hj₂ : j ≫ pullback.snd r.left ηX.left = Spec.map (CommRingCat.ofHom (algebraMap B N)) :=
    pullback.lift_snd _ _ _
  have : Mono j := mono_of_mono_fac hj
  have : Flat j := MorphismProperty.of_isPullback
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) ⟨by rw [Category.id_comp, hj]⟩) ‹Flat ηP.left›
  -- The points of `Spec B`, `Spec N` go to the generic points.
  have : Nonempty (SAV.spec C B).left := inferInstanceAs (Nonempty (Spec (.of B)))
  have : Nonempty (SAV.spec C N).left := inferInstanceAs (Nonempty (Spec (.of N)))
  have : IrreducibleSpace (SAV.spec C B).left := inferInstanceAs (IrreducibleSpace (Spec (.of B)))
  have : IrreducibleSpace (SAV.spec C N).left := inferInstanceAs (IrreducibleSpace (Spec (.of N)))
  have : IsDominant ηX.left := ηX.left.isDominant_of_flat
  have : IsDominant ηP.left := ηP.left.isDominant_of_flat
  have hX (z : Spec (.of B)) : ηX.left z = genericPoint X.toOver.left := by
    rw [Subsingleton.elim z (genericPoint _)]
    exact ηX.left.apply_genericPoint
  have hP (z : Spec (.of N)) : ηP.left z = genericPoint P.toOver.left := by
    rw [Subsingleton.elim z (genericPoint _)]
    exact ηP.left.apply_genericPoint
  -- Only the generic point of `P` lies over the generic point of `X`.
  have hT (y : P.toOver.left) (hy : r.left y = genericPoint X.toOver.left) :
      y = genericPoint P.toOver.left := by
    by_contra hne
    have hc := r.left.isClosedMap _
      (OAI.PiExponent.CurveMorphismFinite.isClosed_singleton_of_ne_genericPoint _
        P.dim_eq_one.le y hne)
    rw [Set.image_singleton, hy] at hc
    have : Subsingleton X.toOver.left := ⟨fun a c ↦ by
      have h (t : X.toOver.left) : t = genericPoint X.toOver.left := by
        have ht : t ∈ closure {genericPoint X.toOver.left} := by
          rw [(genericPoint_spec X.toOver.left).def]
          trivial
        rwa [hc.closure_eq] at ht
      rw [h a, h c]⟩
    have := topologicalKrullDim_zero_of_discreteTopology X.toOver.left
    rw [X.dim_eq_one] at this
    exact absurd this (by decide)
  have : Surjective j := ⟨fun z ↦ by
    obtain ⟨t⟩ : Nonempty (Spec (.of N)) := inferInstance
    refine ⟨t, (pullback.fst r.left ηX.left).injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hj, hP]
    refine (hT _ ?_).symm
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hX]⟩
  have : IsIso j := Flat.isIso_of_surjective_of_mono j
  exact IsPullback.of_iso_pullback ⟨hr'⟩ (asIso j) hj hj₂

end SectionConjecture.Standard
