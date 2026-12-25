import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Noetherian.QuasiProjectiveChowCover
import OAI.ArithmeticGeometry.Models.SpreadingOut.ProperCoproducts
import OAI.NumberTheory.Transcendence.Geo.Limit.Rings
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import SectionConjecture.Standard.ConnectedFibres.Flat

/-!
# Noetherian models of proper flat morphisms

A proper flat morphism of finite presentation `X ⟶ Spec R` is the base change of a proper flat
morphism over a Noetherian ring (`exists_noetherian_model`); see [EGA IV₃, Théorème 8.10.5 (xii) and
Théorème 11.2.6] and [Stacks, Tags 081F and 04AI].

Properness is descended with a Chow cover of a separated Noetherian model by schemes immersed into
proper ones: the immersions become closed at a finite stage.
-/

open CategoryTheory Limits AlgebraicGeometry
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.NumberTheory.Transcendence.Spread

universe u

namespace SectionConjecture.Standard.ConnectedFibres

section Chow

variable {X Z P S T : Scheme.{u}} (f : X ⟶ S) (q : Z ⟶ X) (i : Z ⟶ P) (p : P ⟶ S) (g : T ⟶ S)

/-- The base change of `Z` along `T ⟶ S`, in two ways. -/
theorem exists_isPullback_chow (h : i ≫ p = q ≫ f) :
    ∃ b : pullback i (pullback.fst p g) ⟶ pullback f g,
      IsPullback (pullback.fst i (pullback.fst p g)) b q (pullback.fst f g) ∧
      b ≫ pullback.snd f g = pullback.snd i (pullback.fst p g) ≫ pullback.snd p g := by
  have h1 := (IsPullback.of_hasPullback i (pullback.fst p g)).paste_vert
    (IsPullback.of_hasPullback p g)
  rw [h] at h1
  exact ⟨_, IsPullback.of_bot' h1 (IsPullback.of_hasPullback f g),
    (IsPullback.of_hasPullback f g).lift_snd _ _ _⟩

/-- The immersion of a Chow cover becomes closed after a base change that makes `f` proper. -/
theorem isClosedImmersion_chow (h : i ≫ p = q ≫ f) [IsProper q] [IsImmersion i] [IsProper p]
    [IsProper (pullback.snd f g)] :
    IsClosedImmersion (pullback.snd i (pullback.fst p g)) := by
  obtain ⟨b, hb, hb'⟩ := exists_isPullback_chow f q i p g h
  have : IsProper b := MorphismProperty.of_isPullback hb ‹_›
  have : IsProper (pullback.snd i (pullback.fst p g) ≫ pullback.snd p g) := by
    rw [← hb']; infer_instance
  have : IsProper (pullback.snd i (pullback.fst p g)) := IsProper.of_comp _ (pullback.snd p g)
  exact IsClosedImmersion.of_isPreimmersion _
    (pullback.snd i (pullback.fst p g)).isClosedMap.isClosed_range

end Chow

/-- If the immersions of a finite Chow cover become closed after base change, `f` becomes proper. -/
theorem isProper_of_chow {R : Type u} [CommRing R] {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] {ι : Type u} [Finite ι] {Z P : ι → Scheme.{u}} (q : ∀ k, Z k ⟶ X)
    (hq : ∀ x, ∃ k, ∃ z, q k z = x) (i : ∀ k, Z k ⟶ P k) (p : ∀ k, P k ⟶ S)
    (h : ∀ k, i k ≫ p k = q k ≫ f) [∀ k, IsProper (p k)] (g : Spec (.of R) ⟶ S)
    (hi : ∀ k, IsClosedImmersion (pullback.snd (i k) (pullback.fst (p k) g))) :
    IsProper (pullback.snd f g) := by
  choose b hb hb' using fun k => exists_isPullback_chow f (q k) (i k) (p k) g (h k)
  have h1 : IsProper (Sigma.desc fun k => b k ≫ pullback.snd f g) := by
    open OAI.ArithmeticGeometry.Models.SpreadingOut.ProperCoproducts.Construction in
    refine proper_finite_sigma_desc
      R _ fun k => ?_
    rw [hb']
    have := hi k
    infer_instance
  have h2 : Sigma.desc (fun k => b k ≫ pullback.snd f g) = Sigma.desc b ≫ pullback.snd f g := by
    apply Sigma.hom_ext
    simp
  rw [h2] at h1
  have h3 : Surjective (Sigma.desc b) := by
    apply Surjective.sigmaDesc_of_union_range_eq_univ
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨k, z, hz⟩ := hq (pullback.fst f g x)
    obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback (hb k) z x hz
    exact Set.mem_iUnion.mpr ⟨k, w, hw⟩
  have : UniversallyClosed (pullback.snd f g) :=
    UniversallyClosed.of_comp_surjective (Sigma.desc b) _
  exact ⟨⟩

/-- **Properness descends to a finite stage** of a tower of affine schemes. -/
theorem eventually_isProper {I : Type u} [Preorder I] [OrderTop I] [Stages I] (A : RingTower I)
    [A.Good] {i : I} (hi : i ≠ ⊤) [IsNoetherianRing (A.obj i)] {Y : Scheme.{u}}
    (g : Y ⟶ A.spec.obj i) [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
    [IsProper (pullback.snd g (A.spec.map (le_top (a := i))))] :
    ∀ᶠ j in stages I, ∀ h : i ≤ j, IsProper (pullback.snd g (A.spec.map h)) := by
  have hfacts : BasicFacts.{u} := BasicFacts.assembled
  have hN : IsNoetherian (A.spec.obj i) := inferInstanceAs (IsNoetherian (Spec (A.obj i)))
  have : IsNoetherian Y :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian g
      __ := QuasiCompact.compactSpace_of_compactSpace g }
  let D := Noetherian.QuasiProjectiveChowCover.NoetherianQuasiProjectiveChowCover.build
    (C := A.obj i) g
  have : Finite D.index := D.finite
  have hP (k) : IsProper (D.ambient k).hom := (D.projective k).proper
  let T := A.spec.after hi
  have hT : T.Natural (Tower.const _ (T.obj ⊥)) (fun _ => T.map bot_le) := T.natural_bot
  have key (k : D.index) : ∀ᶠ j in stages (Tower.After hi),
      IsClosedImmersion (pullback.snd (D.embedding k)
        (pullback.fst (D.ambient k).hom (T.map (bot_le (a := j))))) := by
    have hNP : IsLocallyNoetherian (D.ambient k).left :=
      LocallyOfFiniteType.isLocallyNoetherian (D.ambient k).hom
    have h1 := Tower.cartesian_const (I := Tower.After hi) (D.ambient k).hom
    have h2 := Tower.cartesian_const (I := Tower.After hi) (D.embedding k)
    let PT := Tower.pb h1.natural hT
    have hPT : PT.Cartesian T (fun j => pullback.snd (D.ambient k).hom (T.map bot_le)) :=
      Tower.Cartesian.pb_snd hT h1
    have hPfp : IsFP (D.ambient k).hom := by
      have : LocallyOfFinitePresentation (D.ambient k).hom :=
        LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
      exact { }
    have : PT.Good := hPT.good fun j => inferInstanceAs (IsFP (pullback.snd _ _))
    have hPT' : PT.Natural (Tower.const _ (D.ambient k).left)
        (fun j => pullback.fst (D.ambient k).hom (T.map bot_le)) :=
      Tower.natural_pb_fst h1.natural hT
    let ZT := Tower.pb h2.natural hPT'
    have hZT : ZT.Cartesian PT (fun j => pullback.snd (D.embedding k)
        (pullback.fst (D.ambient k).hom (T.map (bot_le (a := j))))) :=
      Tower.Cartesian.pb_snd hPT' h2
    have hZfp : IsFP (D.embedding k) := by
      have := D.immersion k
      have := D.quasiCompact k
      have : LocallyOfFinitePresentation (D.embedding k) :=
        LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
      exact { }
    have : ZT.Good := hZT.good fun j => inferInstanceAs (IsFP (pullback.snd _ _))
    refine hZT.spread @IsClosedImmersion (fun j => inferInstance) ?_
    have := D.proper k
    have := D.immersion k
    have : IsProper (pullback.snd g (T.map (bot_le (a := ⊤)))) := ‹_›
    exact isClosedImmersion_chow g (D.projection k) (D.embedding k) (D.ambient k).hom _
      (D.embedding_base k)
  have := Fintype.ofFinite D.index
  rw [Tower.eventually_after hi]
  filter_upwards [Filter.eventually_all.mpr key] with j hj h
  exact isProper_of_chow (R := A.obj j.val) g D.projection D.covers D.embedding
    (fun k => (D.ambient k).hom) D.embedding_base (A.spec.map h) hj

section Flat

set_option backward.isDefEq.respectTransparency.types false

variable {B : Type u} [CommRing B]

open TensorProduct in
theorem flat_snd_spec_iff (C E : Type u) [CommRing C] [CommRing E] [Algebra B C] [Algebra B E] :
    Flat (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap B E)))) ↔ Module.Flat E (E ⊗[B] C) := by
  have h := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct B E C)).flip
  rw [← h.isoPullback_inv_snd, MorphismProperty.cancel_left_of_respectsIso (P := @Flat),
    Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff (R := E) (S := E ⊗[B] C)

theorem flat_snd_iff {Y S T : Scheme.{u}} (g : Y ⟶ S) (ψ : T ⟶ S) (𝒰 : Y.OpenCover) :
    Flat (pullback.snd g ψ) ↔ ∀ k, Flat (pullback.snd (𝒰.f k ≫ g) ψ) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) (𝒰.pullback₁ (pullback.fst g ψ))]
  refine forall_congr' fun k => ?_
  have h := (IsPullback.of_hasPullback (pullback.fst g ψ) (𝒰.f k)).flip.paste_vert
    (IsPullback.of_hasPullback g ψ)
  change Flat (pullback.fst (pullback.fst g ψ) (𝒰.f k) ≫ pullback.snd g ψ) ↔ _
  rw [← h.isoPullback_inv_snd]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Flat) h.isoPullback.inv _).symm

theorem exists_finset_flat_spec [IsNoetherianRing B] (R : Type u) [CommRing R] [Algebra B R]
    {C : CommRingCat.{u}} (g : Spec C ⟶ Spec (.of B)) (hfin : LocallyOfFiniteType g)
    (hg : Flat (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap B R))))) :
    ∃ t : Finset R, ∀ D : Subalgebra B R, (t : Set R) ⊆ D → IsNoetherianRing D →
      Flat (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap B D)))) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  let : Algebra B C := φ.hom.toAlgebra
  have h1 : Algebra.FiniteType B C :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp hfin
  have h2 := (flat_snd_spec_iff (B := B) C R).mp hg
  obtain ⟨t, ht⟩ := exists_finset_flat (B := B) (S := C) R
  exact ⟨t, fun D hD hN => (flat_snd_spec_iff (B := B) C D).mpr (ht D hD hN)⟩

/-- **Flatness descends to a finite stage**, for schemes of finite type over a Noetherian ring. -/
theorem exists_finset_flat_scheme [IsNoetherianRing B] (R : Type u) [CommRing R] [Algebra B R]
    {Y : Scheme.{u}} (g : Y ⟶ Spec (.of B)) [QuasiCompact g] [LocallyOfFiniteType g]
    [Flat (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap B R))))] :
    ∃ t : Finset R, ∀ D : Subalgebra B R, (t : Set R) ⊆ D → IsNoetherianRing D →
      Flat (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap B D)))) := by
  classical
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  let 𝒰 := Y.affineCover.finiteSubcover
  have key (k : 𝒰.I₀) : ∃ t : Finset R, ∀ D : Subalgebra B R, (t : Set R) ⊆ D →
      IsNoetherianRing D →
        Flat (pullback.snd (𝒰.f k ≫ g) (Spec.map (CommRingCat.ofHom (algebraMap B D)))) := by
    have : IsOpenImmersion (𝒰.f k) := 𝒰.map_prop k
    have : LocallyOfFiniteType (𝒰.f k ≫ g) :=
      MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance ‹_›
    exact exists_finset_flat_spec R (𝒰.f k ≫ g) this
      ((flat_snd_iff g (Spec.map (CommRingCat.ofHom (algebraMap B R))) 𝒰).mp ‹_› k)
  choose t ht using key
  refine ⟨Finset.univ.biUnion t, fun D hD hN => (flat_snd_iff g _ 𝒰).mpr fun k => ?_⟩
  exact ht k D ((Finset.coe_subset.mpr
    (Finset.subset_biUnion_of_mem t (Finset.mem_univ k))).trans hD) hN

end Flat

set_option backward.isDefEq.respectTransparency.types false in
theorem respectsIso_flat : MorphismProperty.RespectsIso @Flat.{u} := inferInstance

theorem snd_of_isPullback (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {X Y S T : Scheme.{u}}
    {f : X ⟶ T} {g : Y ⟶ S} {a : X ⟶ Y} {q : T ⟶ S} (h : IsPullback a f g q) (hf : P f) :
    P (pullback.snd g q) := by
  rw [← h.isoPullback_inv_snd]
  exact (MorphismProperty.cancel_left_of_respectsIso P h.isoPullback.inv f).mpr hf

theorem exists_isPullback_stage {I : Type u} [Preorder I] [OrderTop I] (S : Tower I) {i j : I}
    (h : i ≤ j) {X Y : Scheme.{u}} {f : X ⟶ S.obj ⊤} {g : Y ⟶ S.obj i} {a : X ⟶ Y}
    (ha : IsPullback a f g (S.map le_top)) :
    ∃ a' : X ⟶ pullback g (S.map h), IsPullback a' f (pullback.snd g (S.map h)) (S.map le_top) := by
  rw [← S.map_comp h le_top] at ha
  exact ⟨_, IsPullback.of_right' ha (IsPullback.of_hasPullback g (S.map h))⟩

/-- **Separatedness descends to a finite stage** of a good tower. -/
theorem eventually_isSeparated {I : Type u} [Preorder I] [OrderTop I] [Stages I] (S : Tower I)
    [S.Good] {i : I} (hi : i ≠ ⊤) {Y : Scheme.{u}} (g : Y ⟶ S.obj i) [IsFP g]
    [IsSeparated (pullback.snd g (S.map (le_top (a := i))))] :
    ∀ᶠ j in stages I, ∀ h : i ≤ j, IsSeparated (pullback.snd g (S.map h)) := by
  have hfacts : BasicFacts.{u} := BasicFacts.assembled
  let T := S.after hi
  have h1 := Tower.cartesian_const (I := Tower.After hi) g
  have hT : T.Natural (Tower.const _ (T.obj ⊥)) (fun _ => T.map bot_le) := T.natural_bot
  let YT := Tower.pb h1.natural hT
  have hYT : YT.Cartesian T (fun j => pullback.snd g (T.map bot_le)) := Tower.Cartesian.pb_snd hT h1
  have : YT.Good := hYT.good fun j => inferInstanceAs (IsFP (pullback.snd _ _))
  rw [Tower.eventually_after hi]
  filter_upwards [hYT.spread @IsSeparated
    (fun j => inferInstanceAs (LocallyOfFinitePresentation (pullback.snd _ _))) ‹_›] with j hj h
  exact hj

/-- **Noetherian models.** A proper flat morphism of finite presentation to an affine scheme is the
base change of a proper flat morphism over a Noetherian ring. -/
theorem exists_noetherian_model {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsNoetherianRing D) (φ : D →+* R) (Y : Scheme.{u})
      (g : Y ⟶ Spec (.of D)) (a : X ⟶ Y), IsProper g ∧ Flat g ∧
        IsPullback a f g (Spec.map (CommRingCat.ofHom φ)) := by
  classical
  have hfacts : BasicFacts.{u} := BasicFacts.assembled
  let s : Finset R → Subring R := fun t => Subring.closure t
  have hs : Monotone s := fun t t' h => Subring.closure_mono (Finset.coe_subset.mpr h)
  let A := RingTower.union s hs
  have hA : A.Good := RingTower.good_union s hs fun x =>
    ⟨{x}, Subring.subset_closure (Finset.mem_coe.mpr (Finset.mem_singleton_self x))⟩
  have hN (t : Finset R) : IsNoetherianRing (s t) := is_noetherian_subring_closure _ t.finite_toSet
  have hfp : IsFP f := { }
  have := respectsIso_flat.{u}
  let f' : X ⟶ A.spec.obj ⊤ := f
  have hf' : IsFP f' := hfp
  have hprop : IsProper f' := ‹_›
  have hflat : Flat f' := ‹_›
  -- a separated model
  obtain ⟨i, hi, Y, g, a, hg, ha⟩ := (Approximation.descends A.spec f').exists_stage
  have : IsSeparated (pullback.snd g (A.spec.map (le_top (a := i)))) :=
    snd_of_isPullback @IsSeparated ha inferInstance
  obtain ⟨j, hj, hsep, hij⟩ :=
    ((eventually_isSeparated A.spec hi g).and (eventually_ge_stages hi)).exists_stage
  obtain ⟨j, rfl⟩ := WithTop.ne_top_iff_exists.mp hj
  replace hsep := hsep hij
  obtain ⟨a', ha'⟩ := exists_isPullback_stage A.spec hij ha
  -- a proper flat model
  have hNj : IsNoetherianRing (A.obj j) := hN j
  have h1 : IsProper (pullback.snd (pullback.snd g (A.spec.map hij))
      (A.spec.map (le_top (a := (j : WithTop (Finset R)))))) :=
    snd_of_isPullback @IsProper ha' hprop
  have h2 : Flat (pullback.snd (pullback.snd g (A.spec.map hij))
      (A.spec.map (le_top (a := (j : WithTop (Finset R)))))) := snd_of_isPullback @Flat ha' hflat
  have hfpj : IsFP (pullback.snd g (A.spec.map hij)) := inferInstance
  have hqc : QuasiCompact (pullback.snd g (A.spec.map hij)) := hfpj.toQuasiCompact
  have hft : LocallyOfFiniteType (pullback.snd g (A.spec.map hij)) := inferInstance
  have h3 := eventually_isProper A WithTop.coe_ne_top (pullback.snd g (A.spec.map hij))
  have h4 := @exists_finset_flat_scheme (s j) _ (hN j) R _ _ _
    (pullback.snd g (A.spec.map hij)) hqc hft h2
  obtain ⟨t, ht⟩ := h4
  obtain ⟨k, hk, ⟨hpr, hjk⟩, htk⟩ := ((h3.and (eventually_ge_stages (i := (j : WithTop (Finset R)))
    WithTop.coe_ne_top)).and (eventually_ge_stages (i := (t : WithTop (Finset R)))
    WithTop.coe_ne_top)).exists_stage
  obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.mp hk
  replace hpr := hpr hjk
  have hjk' : j ≤ k := WithTop.coe_le_coe.mp hjk
  have htk' : t ≤ k := WithTop.coe_le_coe.mp htk
  let D : Subalgebra (s j) R :=
    { s k with algebraMap_mem' := fun r => hs hjk' r.2 }
  have hD := ht D (fun x hx => Subring.subset_closure (htk' hx)) (hN k)
  obtain ⟨b, hb⟩ := exists_isPullback_stage A.spec hjk ha'
  exact ⟨s k, inferInstance, hN k, (s k).subtype, _, _, b, hpr, hD, hb⟩

end SectionConjecture.Standard.ConnectedFibres
