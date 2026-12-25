import SectionConjecture.Standard.PointHilbert.ChartAlgebra
import SectionConjecture.Standard.PointHilbert.Family

/-!
# The open charts of the Hilbert functor of points

Let `𝒳` be a separated finite-type scheme over `Spec R`, `Spec A → 𝒳` an affine open subscheme and
`b : Fin g → A`. The families `Z ⊆ 𝒳 ×_R T` that lie in `Spec A` and for which the `b k` form a
basis of the algebra of `Z` over `T` are represented by the affine scheme `Spec Q` of
`PointHilbert.ChartAlgebra`, and form an open subfunctor of the Hilbert functor
(`PointHilbert.isChart_family`).
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open SectionConjecture.RelPic (changeParam changeParam_fst changeParam_snd)

namespace SectionConjecture.PointHilbert

variable {R : Type} [CommRing R]

/-- An affine open subscheme `Spec A` of an `R`-scheme. -/
structure AffOpen (𝒳 : SFT (Spec (.of R))) where
  /-- The ring of functions. -/
  A : Type
  [ring : CommRing A]
  [algebra : Algebra R A]
  /-- The inclusion. -/
  u : Spec (.of A) ⟶ 𝒳.X
  [isOpenImmersion : IsOpenImmersion u]
  comp_π : u ≫ 𝒳.π = Spec.map (CommRingCat.ofHom (algebraMap R A))

attribute [instance] AffOpen.ring AffOpen.algebra AffOpen.isOpenImmersion

variable (R) in
/-- The spectrum of an `R`-algebra as an `R`-scheme. -/
abbrev sp (B : Type) [CommRing B] [Algebra R B] : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)))

/-- The map of spectra of a map of `R`-algebras. -/
def spMap {B B' : Type} [CommRing B] [CommRing B'] [Algebra R B] [Algebra R B'] (q : B →ₐ[R] B') :
    sp R B' ⟶ sp R B :=
  Over.homMk (Spec.map (CommRingCat.ofHom q.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact q.comp_algebraMap)

lemma spMap_comp {B B' B'' : Type} [CommRing B] [CommRing B'] [CommRing B''] [Algebra R B]
    [Algebra R B'] [Algebra R B''] (q : B →ₐ[R] B') (q' : B' →ₐ[R] B'') :
    spMap (q'.comp q) = spMap q' ≫ spMap q :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom q.toRingHom)
    (CommRingCat.ofHom q'.toRingHom))

lemma exists_spMap {B B' : Type} [CommRing B] [CommRing B'] [Algebra R B] [Algebra R B']
    (f : sp R B' ⟶ sp R B) : ∃ q : B →ₐ[R] B', spMap q = f := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (f.left : Spec (.of B') ⟶ Spec (.of B))
  have hw : Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B')) := by
    rw [hφ]
    exact Over.w f
  rw [← Spec.map_comp] at hw
  have hw' := Spec.map_injective hw
  exact ⟨{ φ.hom with
    commutes' := fun r ↦ congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of B' ↦ k.hom r) hw' },
    Over.OverMorphism.ext hφ⟩

variable {𝒳 : SFT (Spec (.of R))} {U : AffOpen 𝒳} {g : ℕ} {b : Fin g → U.A}

section Frame

variable {B C : Type} [CommRing B] [CommRing C] [Algebra R B] [Algebra B C]

variable (U B) in
/-- The map `Spec C → 𝒳 ×_R Spec B` given by a map `A → C`. -/
def frameMap (α : U.A →+* C)
    (h : ∀ r, α (algebraMap R U.A r) = algebraMap B C (algebraMap R B r)) :
    Spec (.of C) ⟶ pullback 𝒳.π (sp R B).hom :=
  pullback.lift (Spec.map (CommRingCat.ofHom α) ≫ U.u)
    (Spec.map (CommRingCat.ofHom (algebraMap B C))) (by
      change _ = Spec.map _ ≫ Spec.map _
      rw [Category.assoc, U.comp_π, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext h)

@[reassoc]
lemma frameMap_fst (α : U.A →+* C) (h) :
    frameMap U B α h ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom α) ≫ U.u :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma frameMap_snd (α : U.A →+* C) (h) : frameMap U B α h ≫ pullback.snd 𝒳.π (sp R B).hom =
    Spec.map (CommRingCat.ofHom (algebraMap B C)) :=
  pullback.lift_snd _ _ _

/-- The maps `Spec C → 𝒳 ×_R Spec B` are compatible with base change. -/
theorem isPullback_frameMap {B' C' : Type} [CommRing B'] [CommRing C'] [Algebra R B']
    [Algebra B' C'] (α : U.A →+* C) (α' : U.A →+* C') (h) (h') (q : B →ₐ[R] B') (θ : C →+* C')
    (hθ : ∀ a, θ (α a) = α' a)
    (hp : IsPushout (CommRingCat.ofHom (algebraMap B C)) (CommRingCat.ofHom q.toRingHom)
      (CommRingCat.ofHom θ) (CommRingCat.ofHom (algebraMap B' C'))) :
    IsPullback (frameMap U B' α' h') (Spec.map (CommRingCat.ofHom θ))
      (changeParam 𝒳 (spMap q)) (frameMap U B α h) := by
  have sq := (isPullback_SpecMap_of_isPushout _ _ _ _ hp).flip
  refine IsPullback.of_right ?_ ?_ (isPullback_changeParam 𝒳 (spMap q)).flip
  · rw [frameMap_snd, frameMap_snd]
    exact sq
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, changeParam_fst, frameMap_fst, frameMap_fst,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      exact (RingHom.ext hθ).symm
    · rw [Category.assoc, Category.assoc, changeParam_snd, frameMap_snd, frameMap_snd_assoc]
      exact sq.w

/-- If `A ⊗ B → C` is surjective, then `Spec C → 𝒳 ×_R Spec B` is a monomorphism. -/
lemma mono_frameMap (α : U.A →+* C) (h)
    (hs : Submodule.span B (Set.range α) = ⊤) : Mono (frameMap U B α h) := by
  let D := TensorProduct R U.A B
  let : Algebra R C := ((algebraMap B C).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B C := .of_algebraMap_eq fun _ ↦ rfl
  let α' : U.A →ₐ[R] C := { α with commutes' := h }
  let d : D →ₐ[R] C := Algebra.TensorProduct.lift α' (IsScalarTower.toAlgHom R B C)
    fun _ _ ↦ Commute.all _ _
  have hd1 (a : U.A) : d (a ⊗ₜ 1) = α a :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, mul_one]; rfl)
  have hd2 (x : B) : d (1 ⊗ₜ x) = algebraMap B C x :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul]; rfl)
  have hd : Function.Surjective d := by
    intro c
    have hc : c ∈ Submodule.span B (Set.range α) := hs ▸ Submodule.mem_top
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a ⊗ₜ 1, hd1 a⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
    | smul r x _ hx =>
      obtain ⟨x, rfl⟩ := hx
      exact ⟨(1 ⊗ₜ r) * x, by rw [map_mul, hd2, Algebra.smul_def]⟩
  let i : Spec (.of C) ⟶ Spec (.of D) := Spec.map (CommRingCat.ofHom d.toRingHom)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ hd
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R U.A B)
  have h1 : i ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      Spec.map (CommRingCat.ofHom α) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext hd1
  have h2 : i ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R) (A := U.A) (B := B)).toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap B C)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext hd2
  refine ⟨fun x y hxy ↦ ?_⟩
  rw [← cancel_mono i]
  refine sq.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ← cancel_mono U.u]
    have := congrArg (· ≫ pullback.fst _ _) hxy
    simp only [Category.assoc, frameMap_fst] at this
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, reassoc_of% h1]
    exact this
  · have := congrArg (· ≫ pullback.snd _ _) hxy
    simp only [Category.assoc, frameMap_snd] at this
    rw [Category.assoc, Category.assoc]
    exact (congrArg (x ≫ ·) h2).trans (this.trans (congrArg (y ≫ ·) h2).symm)

namespace IsFrame

lemma span_eq_top {α : U.A →+* C} (h : IsFrame (R := R) (B := B) b α) :
    Submodule.span B (Set.range α) = ⊤ := by
  obtain ⟨-, e, he⟩ := h
  rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact Submodule.subset_span ⟨b k, (he k).symm⟩

/-- A frame gives a family. -/
theorem isFam {α : U.A →+* C} (h : IsFrame (R := R) (B := B) b α) :
    IsFam 𝒳 g (T := sp R B) (frameMap U B α h.comp) := by
  have := mono_frameMap α h.comp h.span_eq_top
  obtain ⟨e, -⟩ := h.basis
  have : Module.Finite B C := .of_basis e
  have : Module.Free B C := .of_basis e
  have hs := frameMap_snd (𝒳 := 𝒳) α h.comp
  have h1 : IsFinite (frameMap U B α h.comp ≫ pullback.snd 𝒳.π (sp R B).hom) := by
    rw [hs, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : IsFinite (frameMap U B α h.comp) := IsFinite.of_comp _ (pullback.snd 𝒳.π (sp R B).hom)
  refine ⟨(IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨inferInstance, inferInstance⟩, ?_, h1, ?_,
    fun t ↦ ?_⟩
  · rw [hs, Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  · rw [hs, LocallyOfFinitePresentation.SpecMap_iff]
    have : Algebra.FinitePresentation B C := by
      have : Module.FinitePresentation B C := Module.finitePresentation_of_projective B C
      infer_instance
    exact RingHom.finitePresentation_algebraMap.mpr this
  · rw [hs]
    refine (Scheme.Hom.finrank_SpecMap_algebraMap B C t).trans ?_
    have : Nontrivial B := t.nontrivial
    refine (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := B) (M := C)) t).trans ?_
    exact (Module.finrank_eq_card_basis e).trans (Fintype.card_fin g)

/-- Frames are compatible with base change. -/
theorem isPullback {B' C' : Type} [CommRing B'] [CommRing C'] [Algebra R B'] [Algebra B' C']
    {α : U.A →+* C} {α' : U.A →+* C'} (h : IsFrame (R := R) (B := B) b α)
    (h' : IsFrame (R := R) (B := B') b α') (q : B →ₐ[R] B') (θ : C →+* C')
    (hq : ∀ x, θ (algebraMap B C x) = algebraMap B' C' (q x)) (hθ : ∀ a, θ (α a) = α' a) :
    IsPullback (frameMap U B' α' h'.comp) (Spec.map (CommRingCat.ofHom θ))
      (changeParam 𝒳 (spMap q)) (frameMap U B α h.comp) :=
  isPullback_frameMap α α' _ _ q θ hθ (h.isPushout h' q.toRingHom θ hq hθ)

/-- The pulled back family of a frame. -/
theorem pull_toFam {B' C' : Type} [CommRing B'] [CommRing C'] [Algebra R B'] [Algebra B' C']
    {α : U.A →+* C} {α' : U.A →+* C'} (h : IsFrame (R := R) (B := B) b α)
    (h' : IsFrame (R := R) (B := B') b α') (q : B →ₐ[R] B') (θ : C →+* C')
    (hq : ∀ x, θ (algebraMap B C x) = algebraMap B' C' (q x)) (hθ : ∀ a, θ (α a) = α' a) :
    h.isFam.toFam.pull (spMap q) = h'.isFam.toFam :=
  PointHilbert.pull_toFam h.isFam h'.isFam (h.isPullback h' q θ hq hθ)

end IsFrame

/-- Two maps `A → C`, `A → C'` that give the same closed subscheme are isomorphic. -/
lemma exists_ringEquiv {C' : Type} [CommRing C'] [Algebra B C'] {α : U.A →+* C} {α' : U.A →+* C'}
    {h h'} (hi : IsFam 𝒳 g (T := sp R B) (frameMap U B α h))
    (hi' : IsFam 𝒳 g (T := sp R B) (frameMap U B α' h')) (e : hi.toFam = hi'.toFam) :
    ∃ θ : C →+* C', Function.Bijective θ ∧ (∀ x, θ (algebraMap B C x) = algebraMap B C' x) ∧
      ∀ a, θ (α a) = α' a := by
  have := hi.closed
  have := hi'.closed
  obtain ⟨i, hi⟩ := exists_iso_of_ker_eq _ _ (congrArg Subtype.val e).symm
  obtain ⟨θ, hθ⟩ := Spec.map_surjective (i.hom : Spec (.of C') ⟶ Spec (.of C))
  have : IsIso (Spec.map θ) := by
    rw [hθ]
    exact (i : Spec (.of C') ≅ Spec (.of C)).isIso_hom
  rw [← hθ] at hi
  refine ⟨θ.hom, isIso_SpecMap_iff.mp this, fun x ↦ ?_, fun a ↦ ?_⟩
  · have := congrArg (· ≫ pullback.snd _ _) hi
    simp only [Category.assoc, frameMap_snd] at this
    rw [← Spec.map_comp] at this
    exact congrArg (fun k : CommRingCat.of B ⟶ CommRingCat.of C' ↦ k.hom x)
      (Spec.map_injective this)
  · have := congrArg (· ≫ pullback.fst _ _) hi
    simp only [Category.assoc, frameMap_fst] at this
    rw [← Category.assoc, cancel_mono, ← Spec.map_comp] at this
    exact congrArg (fun k : CommRingCat.of U.A ⟶ CommRingCat.of C' ↦ k.hom a)
      (Spec.map_injective this)

end Frame

section Universal

variable (U b) in
/-- The universal family on a chart. -/
def family : Fam 𝒳 g (sp R (ChartAlgebra.Q R b)) :=
  (ChartAlgebra.isFrame (R := R) (b := b)).isFam.toFam

/-- Every frame comes from the universal family. -/
lemma exists_pull_family {B C : Type} [CommRing B] [CommRing C] [Algebra R B] [Algebra B C]
    {α : U.A →+* C} (h : IsFrame (R := R) (B := B) b α) :
    ∃ q : ChartAlgebra.Q R b →ₐ[R] B, (family U b).pull (spMap q) = h.isFam.toFam := by
  obtain ⟨q, θ, hq, hθ⟩ := ChartAlgebra.exists_map h
  exact ⟨q, ChartAlgebra.isFrame.pull_toFam h q θ hq hθ⟩

open TensorProduct in
/-- The base change of a frame. -/
lemma IsFrame.baseChange {B C B' : Type} [CommRing B] [CommRing C] [CommRing B'] [Algebra R B]
    [Algebra B C] [Algebra R B'] {α : U.A →+* C} (h : IsFrame (R := R) (B := B) b α)
    (q : B →ₐ[R] B') : let := q.toRingHom.toAlgebra
    IsFrame (R := R) (B := B') b
      ((Algebra.TensorProduct.includeRight (R := B) (A := B') (B := C)).toRingHom.comp α) := by
  let := q.toRingHom.toAlgebra
  obtain ⟨hc, e, he⟩ := h
  refine ⟨fun r ↦ ?_, Algebra.TensorProduct.basis B' e, fun k ↦ ?_⟩
  · change (1 : B') ⊗ₜ[B] α _ = _
    rw [hc]
    refine (Algebra.TensorProduct.includeRight.commutes (algebraMap R B r)).trans ?_
    refine (Algebra.TensorProduct.algebraMap_apply _).trans ?_
    refine Eq.trans ?_ (Algebra.TensorProduct.algebraMap_apply _).symm
    exact congrArg (· ⊗ₜ[B] (1 : C)) (q.commutes r)
  · rw [Algebra.TensorProduct.basis_apply, he]
    rfl

/-- The pulled back universal family is given by a frame. -/
lemma exists_isFrame_pull {B : Type} [CommRing B] [Algebra R B] (q : ChartAlgebra.Q R b →ₐ[R] B) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra B C)
      (α : U.A →+* C) (h : IsFrame (R := R) (B := B) b α) (θ : ChartAlgebra.C R b →+* C),
      (∀ x, θ (algebraMap _ _ x) = algebraMap B C (q x)) ∧
      (∀ a, θ (ChartAlgebra.toC R b a) = α a) ∧
      (family U b).pull (spMap q) = h.isFam.toFam := by
  let := q.toRingHom.toAlgebra
  have hf := (ChartAlgebra.isFrame (R := R) (b := b)).baseChange q
  have hq (x : ChartAlgebra.Q R b) : (Algebra.TensorProduct.includeRight
      (R := ChartAlgebra.Q R b) (A := B) (B := ChartAlgebra.C R b)).toRingHom
        (algebraMap _ _ x) = algebraMap B _ (q x) :=
    (AlgHom.commutes _ x).trans (Algebra.TensorProduct.algebraMap_apply _)
  exact ⟨_, _, _, _, hf, _, hq, fun a ↦ rfl, ChartAlgebra.isFrame.pull_toFam hf q _ hq
    fun _ ↦ rfl⟩

lemma spMap_injective_of_family {B : Type} [CommRing B] [Algebra R B]
    {q q' : ChartAlgebra.Q R b →ₐ[R] B}
    (h : (family U b).pull (spMap q) = (family U b).pull (spMap q')) : q = q' := by
  obtain ⟨C, _, _, α, hf, θ, h1, h2, h3⟩ := exists_isFrame_pull q
  obtain ⟨C', _, _, α', hf', θ', h1', h2', h3'⟩ := exists_isFrame_pull q'
  obtain ⟨σ, -, hσ, hσ'⟩ := exists_ringEquiv hf'.isFam hf.isFam (h3'.symm.trans (h.symm.trans h3))
  exact ChartAlgebra.map_unique hf h1 h2 (θ' := σ.comp θ')
    (fun x ↦ (congrArg σ (h1' x)).trans (hσ _)) fun a ↦ (congrArg σ (h2' a)).trans (hσ' a)

/-- An affine `R`-scheme is the spectrum of an `R`-algebra. -/
lemma exists_eq_sp {B : CommRingCat.{0}} (f : Spec B ⟶ Spec (.of R)) :
    ∃ (_ : Algebra R B), Over.mk f = sp R B := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  exact ⟨φ.hom.toAlgebra, rfl⟩

lemma family_injective_aux {B : Type} [CommRing B] [Algebra R B] {T : Over (Spec (.of R))}
    (hT : T = sp R B) (f f' : T ⟶ sp R (ChartAlgebra.Q R b))
    (h : (family U b).pull f = (family U b).pull f') : f = f' := by
  subst hT
  obtain ⟨q, rfl⟩ := exists_spMap f
  obtain ⟨q', rfl⟩ := exists_spMap f'
  rw [spMap_injective_of_family h]

/-- The map to a chart is determined by the family. -/
theorem family_injective {T : Over (Spec (.of R))} (f f' : T ⟶ sp R (ChartAlgebra.Q R b))
    (h : (family U b).pull f = (family U b).pull f') : f = f' := by
  refine Over.OverMorphism.ext (Scheme.Cover.hom_ext T.left.affineCover _ _ fun i ↦ ?_)
  let a : Over.mk (T.left.affineCover.f i ≫ T.hom) ⟶ T := Over.homMk (T.left.affineCover.f i) rfl
  suffices a ≫ f = a ≫ f' from congrArg (fun k ↦ k.left) this
  have h' : (family U b).pull (a ≫ f) = (family U b).pull (a ≫ f') := by
    have key (k : T ⟶ sp R (ChartAlgebra.Q R b)) :
        (family U b).pull (a ≫ k) = ((family U b).pull k).pull a :=
      OverGluing.map_comp_op (F := famFunctor 𝒳 g) a k (family U b)
    rw [key, key, h]
  obtain ⟨_, hB⟩ := exists_eq_sp (T.left.affineCover.f i ≫ T.hom)
  exact family_injective_aux hB _ _ h'

end Universal

end SectionConjecture.PointHilbert
