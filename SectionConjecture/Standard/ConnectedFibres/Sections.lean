import OAI.AlgebraicGeometry.FormalGeometry.Completion.ClopenIdempotents
import OAI.AlgebraicGeometry.FormalGeometry.Completion.Proper.FieldGeometricConnectedness
import OAI.AlgebraicGeometry.FormalGeometry.Completion.Proper.FiberComponents
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Global functions and connected components of proper schemes over a field

Let `X` be a proper geometrically reduced scheme over a field `K`, and `h⁰` the dimension of the
space of its global functions. We prove that `X` is geometrically connected if and only if
`h⁰ = 1` (`geometricallyConnected_iff_h0_eq_one`), and that over a large enough finite extension of
`K`, the scheme `X` is a disjoint union of `h⁰` nonempty open subschemes
(`exists_finset_isPartition`). Such a partition gives a free module of rank `h⁰` inside the global
functions of every flat thickening of `X` (`IsPartition.piece_injective`).
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open OAI.AlgebraicGeometry.FormalGeometry.Completion

universe u

namespace SectionConjecture.Standard.ConnectedFibres

/-- The homomorphism from `B` to the global functions of a scheme over `Spec B`. -/
noncomputable def structureHom {B : Type u} [CommRing B] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of B)) : B →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ f.appTop).hom

theorem structureHom_comp {B : Type u} [CommRing B] {X Y : Scheme.{u}}
    (g : Y ⟶ X) (f : X ⟶ Spec (.of B)) (b : B) :
    structureHom (g ≫ f) b = g.appTop (structureHom f b) := by
  rw [structureHom, Scheme.Hom.comp_appTop]
  rfl

theorem res_res {X : Scheme.{u}} {U V W : X.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (s : Γ(X, U)) :
    X.presheaf.map (homOfLE h2).op (X.presheaf.map (homOfLE h1).op s) =
      X.presheaf.map (homOfLE (h2.trans h1)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- A decomposition of a scheme into nonempty disjoint open subschemes. -/
structure IsPartition {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens) : Prop where
  nonempty : ∀ i, (U i : Set X).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (U i) (U j)
  cover : ∀ x, ∃ i, x ∈ U i

namespace IsPartition

variable {X Y : Scheme.{u}} {ι : Type*} {U : ι → X.Opens}

theorem isClosed (hU : IsPartition U) (i : ι) : IsClosed (U i : Set X) := by
  have : (U i : Set X)ᶜ = ⋃ j ∈ {j | j ≠ i}, (U j : Set X) := by
    ext x
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun hx => ?_, fun ⟨j, hj, hxj⟩ hxi => ?_⟩
    · obtain ⟨j, hj⟩ := hU.cover x
      exact ⟨j, fun h => hx (h ▸ hj), hj⟩
    · exact (hU.disjoint j i hj).le_bot ⟨hxj, hxi⟩
  rw [← isOpen_compl_iff, this]
  exact isOpen_biUnion fun j _ => (U j).isOpen

theorem preimage (hU : IsPartition U) (g : Y ⟶ X) [Surjective g] :
    IsPartition fun i => g ⁻¹ᵁ U i where
  nonempty i := by
    obtain ⟨x, hx⟩ := hU.nonempty i
    obtain ⟨y, rfl⟩ := g.surjective x
    exact ⟨y, hx⟩
  disjoint i j hij := by
    rw [disjoint_iff_inf_le]
    exact fun x hx => (hU.disjoint i j hij).le_bot hx
  cover x := hU.cover (g x)

/-- If the preimages of open sets under a surjective morphism form a partition, so do the sets. -/
theorem of_preimage (g : Y ⟶ X) [Surjective g] (hU : IsPartition fun i => g ⁻¹ᵁ U i) :
    IsPartition U where
  nonempty i := by
    obtain ⟨y, hy⟩ := hU.nonempty i
    exact ⟨g y, hy⟩
  disjoint i j hij := by
    rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨y, rfl⟩ := g.surjective x
    exact ((hU.disjoint i j hij).le_bot (show y ∈ g ⁻¹ᵁ U i ⊓ g ⁻¹ᵁ U j from hx)).elim
  cover x := by
    obtain ⟨y, rfl⟩ := g.surjective x
    exact hU.cover y

/-- Partitions lift along surjective closed immersions. -/
theorem exists_lift (g : X ⟶ Y) [Surjective g] [IsClosedImmersion g] (hU : IsPartition U) :
    ∃ V : ι → Y.Opens, IsPartition V := by
  have hg : IsHomeomorph g := by
    rw [isHomeomorph_iff_isEmbedding_surjective]
    exact ⟨g.isClosedEmbedding.isEmbedding, g.surjective⟩
  refine ⟨fun i => ⟨g '' U i, hg.isOpenMap _ (U i).isOpen⟩, of_preimage g ?_⟩
  convert hU with i
  ext x
  exact hg.injective.mem_set_image

section Functions

variable [Fintype ι] {B : Type u} [CommRing B] (f : X ⟶ Spec (.of B)) (hU : IsPartition U)

/-- The function equal to the constant `b i` on `U i`. -/
noncomputable def piece : (ι → B) →+ Γ(X, ⊤) where
  toFun b := ∑ i, structureHom f (b i) *
    ClopenIdempotents.Construction.clopenIndicator (U i) (hU.isClosed i)
  map_zero' := by simp
  map_add' b c := by simp [add_mul, Finset.sum_add_distrib]

theorem piece_smul (a : B) (b : ι → B) :
    hU.piece f (a • b) = structureHom f a * hU.piece f b := by
  simp [piece, Finset.mul_sum, mul_assoc]

theorem piece_restrict (b : ι → B) (j : ι) :
    X.presheaf.map (homOfLE (show U j ≤ ⊤ from le_top)).op (hU.piece f b) =
      X.presheaf.map (homOfLE (show U j ≤ ⊤ from le_top)).op (structureHom f (b j)) := by
  classical
  change X.presheaf.map (homOfLE (show U j ≤ ⊤ from le_top)).op (∑ i, structureHom f (b i) *
    ClopenIdempotents.Construction.clopenIndicator (U i) (hU.isClosed i)) = _
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_mul, ClopenIdempotents.Construction.clopenIndicator_restrict, mul_one]
  · intro i _ hij
    have hle : U j ≤ ClopenIdempotents.Construction.clopenComplement (U i) (hU.isClosed i) :=
      fun x hx hx' => (hU.disjoint i j hij).le_bot ⟨hx', hx⟩
    have h := ClopenIdempotents.Construction.clopenIndicator_restrict_complement (U i)
      (hU.isClosed i)
    have h2 := congrArg (X.presheaf.map (homOfLE hle).op) h
    rw [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h2
    rw [map_mul]
    exact (congrArg _ h2).trans (mul_zero _)
  · simp

omit [Fintype ι] in
include hU in
theorem ext_restrict {s t : Γ(X, ⊤)} (h : ∀ i, X.presheaf.map (homOfLE (show U i ≤ ⊤ from
    le_top)).op s = X.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op t) : s = t := by
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf U ⊤ (fun i => homOfLE le_top) ?_ s t h
  intro x _
  exact Opens.mem_iSup.mpr (hU.cover x)

/-- Over an Artinian local base (or any local ring whose maximal ideal is nilpotent), the functions
that are constant on the pieces of a flat scheme form a free module. -/
theorem piece_injective [Flat f] [IsLocalRing B] (hB : IsNilpotent (IsLocalRing.maximalIdeal B)) :
    Function.Injective (hU.piece f) := by
  refine (injective_iff_map_eq_zero _).mpr fun b hb => funext fun i => ?_
  obtain ⟨x, hx⟩ := hU.nonempty i
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx (U i).isOpen
  replace hVU : V ≤ U i := hVU
  have h1 := congrArg (X.presheaf.map (homOfLE hVU).op) (hU.piece_restrict f b i)
  rw [hb, map_zero, map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1
  let φ : B →+* Γ(X, V) := ((Scheme.ΓSpecIso (.of B)).inv ≫ f.appLE ⊤ V le_top).hom
  have h2 : φ (b i) = 0 := by
    rw [h1]
    change f.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of B)).inv (b i)) = _
    rfl
  have h3 : φ.Flat := by
    refine RingHom.Flat.comp (RingHom.Flat.of_bijective
      (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv.bijective) ?_
    exact Flat.flat_appLE f (isAffineOpen_top _) hV le_top
  let : Algebra B Γ(X, V) := φ.toAlgebra
  have : Module.Flat B Γ(X, V) := h3
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : Nontrivial Γ(X, V) := inferInstance
  have : Module.FaithfullyFlat B Γ(X, V) := by
    refine Module.FaithfullyFlat.of_comap_surjective fun p => ?_
    obtain ⟨q⟩ : Nonempty (PrimeSpectrum Γ(X, V)) := inferInstance
    refine ⟨q, PrimeSpectrum.ext ?_⟩
    have hm (p : PrimeSpectrum B) : p.asIdeal = IsLocalRing.maximalIdeal B := by
      obtain ⟨n, hn⟩ := hB
      refine le_antisymm (IsLocalRing.le_maximalIdeal p.2.ne_top) (p.2.le_of_pow_le (n := n) ?_)
      rw [hn]
      exact bot_le
    rw [hm p, hm]
  exact (FaithfulSMul.algebraMap_injective B Γ(X, V)) (h2.trans (map_zero φ).symm)

/-- If every piece has only constant functions, all functions are constant on the pieces. -/
theorem piece_surjective (h : ∀ i, Function.Surjective (structureHom ((U i).ι ≫ f))) :
    Function.Surjective (hU.piece f) := by
  intro s
  choose b hb using fun i => h i ((U i).ι.appTop s)
  refine ⟨b, hU.ext_restrict fun i => ?_⟩
  rw [hU.piece_restrict]
  have := hb i
  rw [structureHom_comp, Scheme.Opens.ι_appTop] at this
  have hle : U i ≤ (U i).ι ''ᵁ ⊤ := by simp
  replace this := congrArg (X.presheaf.map (homOfLE hle).op) this
  exact (res_res _ hle _).symm.trans (this.trans (res_res _ hle _))

end Functions

end IsPartition

section Field

/-- Global functions of a proper scheme over an affine base commute with flat affine base change. -/
theorem isPushout_appTop {X Y S T : Scheme.{u}} [IsAffine S] [IsAffine T] {f : X ⟶ S} [IsProper f]
    {q : T ⟶ S} [Flat q] {a : Y ⟶ X} {g : Y ⟶ T} (h : IsPullback a g f q) :
    IsPushout f.appTop q.appTop a.appTop g.appTop := by
  have h1 := Proper.FlatSections.Construction.proper_flat_affine_sections_isPushout f q
  refine h1.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Scheme.Γ.mapIso h.isoPullback.op) ?_ ?_ ?_ ?_
  · simp
  · simp
  · change _ ≫ h.isoPullback.hom.appTop = _
    rw [← Scheme.Hom.comp_appTop, h.isoPullback_hom_fst, Iso.refl_hom, Category.id_comp]
  · change _ ≫ h.isoPullback.hom.appTop = _
    rw [← Scheme.Hom.comp_appTop, h.isoPullback_hom_snd, Iso.refl_hom, Category.id_comp]

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

/-- The dimension of the space of global functions. -/
noncomputable def h0 : ℕ :=
  letI := (structureHom f).toAlgebra
  Module.finrank K Γ(X, ⊤)

/-- A reduced proper scheme over an algebraically closed field has a partition into `h⁰`
pieces. -/
theorem exists_isPartition [IsAlgClosed K] [IsProper f] [IsReduced X] :
    ∃ U : Fin (h0 f) → X.Opens, IsPartition U := by
  classical
  have : IsNoetherian X := Proper.FiberComponents.Construction.properField_isNoetherian K f
  let V : _root_.ConnectedComponents X → X.Opens := fun c =>
    Proper.FiberComponents.Construction.noetherianComponentOpen X (Quotient.out c)
  have hmem (c) (x : X) : x ∈ V c ↔ (x : _root_.ConnectedComponents X) = c := by
    change x ∈ connectedComponent (Quotient.out c) ↔ _
    rw [← ConnectedComponents.coe_eq_coe']
    exact Eq.congr_right (Quotient.out_eq c)
  have hV : IsPartition V :=
    { nonempty := fun c => ⟨Quotient.out c, (hmem c _).mpr (Quotient.out_eq c)⟩
      disjoint := fun i j hij => by
        rw [disjoint_iff_inf_le]
        exact fun x hx => hij (((hmem _ _).mp hx.1).symm.trans ((hmem _ _).mp hx.2))
      cover := fun x => ⟨x, (hmem _ _).mpr rfl⟩ }
  have : Finite (_root_.ConnectedComponents X) :=
    NoetherianComponents.Construction.noetherian_connectedComponents_finite X
  have := Fintype.ofFinite (_root_.ConnectedComponents X)
  have hs (c) : Function.Surjective (structureHom ((V c).ι ≫ f)) := by
    have : IsIso ((V c).ι ≫ f).appTop :=
      Proper.FiberComponents.Construction.proper_geometric_component_appTop_isIso K f _
    exact (ConcreteCategory.bijective_of_isIso
      ((Scheme.ΓSpecIso (.of K)).inv ≫ ((V c).ι ≫ f).appTop)).surjective
  have : Flat f := inferInstance
  have h1 : Fintype.card (_root_.ConnectedComponents X) = h0 f := by
    let := (structureHom f).toAlgebra
    let e : (_root_.ConnectedComponents X → K) →ₗ[K] Γ(X, ⊤) :=
      { hV.piece f with map_smul' := hV.piece_smul f }
    have he : Function.Bijective e :=
      ⟨hV.piece_injective f (by
        rw [IsLocalRing.maximalIdeal_eq_bot]; exact IsNilpotent.zero), hV.piece_surjective f hs⟩
    rw [h0, ← (LinearEquiv.ofBijective e he).finrank_eq, Module.finrank_fintype_fun_eq_card]
  let e := (Fintype.equivFinOfCardEq h1).symm
  exact ⟨V ∘ e, fun i => hV.nonempty _, fun i j hij => hV.disjoint _ _ (e.injective.ne hij),
    fun x => (hV.cover x).imp' e.symm fun i hi => by simpa using hi⟩

/-- Functions on a proper scheme over a field commute with field extensions. -/
theorem exists_tmul_sections [IsProper f] (L : Type u) [Field L] [Algebra K L] {Y : Scheme.{u}}
    (a : Y ⟶ X) (g : Y ⟶ Spec (.of L))
    (h : IsPullback a g f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    letI := (structureHom f).toAlgebra
    ∃ e : TensorProduct K L Γ(X, ⊤) ≃+* Γ(Y, ⊤),
      ∀ (l : L) (s : Γ(X, ⊤)), e (l ⊗ₜ s) = structureHom g l * a.appTop s := by
  let := (structureHom f).toAlgebra
  have h1 := isPushout_appTop h
  have h2 : IsPushout (CommRingCat.ofHom (algebraMap K Γ(X, ⊤)))
      (CommRingCat.ofHom (algebraMap K L)) a.appTop (CommRingCat.ofHom (structureHom g)) := by
    refine h1.of_iso (Scheme.ΓSpecIso (.of K)) (Iso.refl _) (Scheme.ΓSpecIso (.of L)) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.comp_id]
      change _ = (Scheme.ΓSpecIso (.of K)).hom ≫ (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop
      rw [Iso.hom_inv_id_assoc]
    · exact Scheme.ΓSpecIso_naturality _
    · simp
    · rw [Iso.refl_hom, Category.comp_id]
      change _ = (Scheme.ΓSpecIso (.of L)).hom ≫ (Scheme.ΓSpecIso (.of L)).inv ≫ g.appTop
      rw [Iso.hom_inv_id_assoc]
  let i := (CommRingCat.isPushout_tensorProduct K L Γ(X, ⊤)).isoIsPushout _ _ h2.flip
  refine ⟨i.commRingCatIsoToRingEquiv, fun l s => ?_⟩
  have h3 : i.hom (l ⊗ₜ 1) = structureHom g l := congrArg (fun φ => φ.hom l)
    ((CommRingCat.isPushout_tensorProduct K L Γ(X, ⊤)).inl_isoIsPushout_hom _ _ h2.flip)
  have h4 : i.hom (1 ⊗ₜ s) = a.appTop s := congrArg (fun φ => φ.hom s)
    ((CommRingCat.isPushout_tensorProduct K L Γ(X, ⊤)).inr_isoIsPushout_hom _ _ h2.flip)
  change i.hom (l ⊗ₜ s) = _
  rw [← h3, ← h4, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem h0_eq_of_isPullback [IsProper f] (L : Type u) [Field L] [Algebra K L] {Y : Scheme.{u}}
    (a : Y ⟶ X) (g : Y ⟶ Spec (.of L))
    (h : IsPullback a g f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) : h0 g = h0 f := by
  let i1 := (structureHom f).toAlgebra
  let i2 := (structureHom g).toAlgebra
  obtain ⟨e, he⟩ := exists_tmul_sections f L a g h
  let e' : TensorProduct K L Γ(X, ⊤) ≃ₗ[L] Γ(Y, ⊤) :=
    { e with
      map_smul' := fun l x => by
        change e (l • x) = structureHom g l * e x
        have h1 := he l 1
        rw [map_one, mul_one] at h1
        rw [← h1, ← map_mul]
        congr 1
        induction x with
        | tmul m s => simp [TensorProduct.smul_tmul']
        | add x y hx hy => rw [smul_add, mul_add, hx, hy] }
  rw [h0, h0, ← e'.finrank_eq, Module.finrank_baseChange]

theorem h0_eq_one_of_bijective (h : Function.Bijective (structureHom f)) : h0 f = 1 := by
  let := (structureHom f).toAlgebra
  rw [h0, ← (LinearEquiv.ofBijective (Algebra.linearMap K Γ(X, ⊤)) h).finrank_eq,
    Module.finrank_self]

/-- A proper geometrically reduced scheme over a field is geometrically connected if and only if
its functions are the constants. -/
theorem geometricallyConnected_iff_h0_eq_one [IsProper f] [GeometricallyReduced f] :
    GeometricallyConnected f ↔ h0 f = 1 := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · let L := AlgebraicClosure K
    let q := Spec.map (CommRingCat.ofHom (algebraMap K L))
    have h := IsPullback.of_hasPullback f q
    have : IsReduced (pullback f q) := GeometricallyReduced.geometrically_isReduced _ _ _ h
    have : ConnectedSpace (pullback f q : Scheme.{u}) :=
      GeometricallyConnected.geometrically_connectedSpace _ _ _ h
    have : IsIso (pullback.snd f q).appTop :=
      Proper.ConnectedField.Construction.proper_connected_reduced_appTop_isIso L _
    rw [← h0_eq_of_isPullback f L _ _ h]
    exact h0_eq_one_of_bijective _ (ConcreteCategory.bijective_of_isIso
      ((Scheme.ΓSpecIso (.of L)).inv ≫ (pullback.snd f q).appTop))
  · have : IsIso f.appTop := by
      let := (structureHom f).toAlgebra
      have : Nontrivial Γ(X, ⊤) := Module.nontrivial_of_finrank_pos (R := K) (by
        rw [show Module.finrank K Γ(X, ⊤) = 1 from hf]; exact one_pos)
      have h1 : Function.Bijective (structureHom f) := by
        refine ⟨(structureHom f).injective, fun s => ?_⟩
        obtain ⟨c, hc⟩ :=
          (finrank_eq_one_iff_of_nonzero' (K := K) (1 : Γ(X, ⊤)) one_ne_zero).mp hf s
        exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]; rfl⟩
      have : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr h1
      exact (isIso_comp_left_iff (Scheme.ΓSpecIso (.of K)).inv f.appTop).mp this
    open Proper.FieldGeometricConnectedness.Construction in
    exact proper_field_geometricallyConnected_of_appTop_isIso K f

theorem structureHom_map {A B : Type u} [CommRing A] [CommRing B] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of B)) (φ : A →+* B) (x : A) :
    structureHom (g ≫ Spec.map (CommRingCat.ofHom φ)) x = structureHom g (φ x) := by
  rw [structureHom, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl

theorem exists_finset_lift {M E : Type u} [CommRing M] [Algebra K M] [Field E] [Algebra K E]
    (z : TensorProduct K E M) : ∃ t : Finset E, ∀ (L : Type u) [Field L] [Algebra K L]
      (σ : L →ₐ[K] E) (_ : (t : Set E) ⊆ σ.range), ∃ w : TensorProduct K L M,
        Algebra.TensorProduct.map σ (AlgHom.id K M) w = z := by
  classical
  induction z with
  | tmul l m =>
    refine ⟨{l}, fun L _ _ σ h => ?_⟩
    obtain ⟨x, hx⟩ := h (Finset.mem_coe.mpr (Finset.mem_singleton_self l))
    refine ⟨x ⊗ₜ m, ?_⟩
    rw [Algebra.TensorProduct.map_tmul]
    exact congrArg (· ⊗ₜ m) hx
  | add x y hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨t', ht'⟩ := hy
    refine ⟨t ∪ t', fun L _ _ σ h => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at h
    obtain ⟨w, rfl⟩ := ht L σ h.1
    obtain ⟨w', rfl⟩ := ht' L σ h.2
    exact ⟨w + w', map_add _ _ _⟩

/-- Over a large enough finite extension `L` of `K`, a proper geometrically reduced scheme over
`K` has a partition into `h⁰` pieces. -/
theorem exists_finset_isPartition [IsProper f] [GeometricallyReduced f] :
    ∃ s : Finset (AlgebraicClosure K), ∀ (L : Type u) [Field L] [Algebra K L]
      (σ : L →ₐ[K] AlgebraicClosure K) (_ : (s : Set (AlgebraicClosure K)) ⊆ σ.range)
      (Y : Scheme.{u}) (a : Y ⟶ X) (g : Y ⟶ Spec (.of L))
      (_ : IsPullback a g f (Spec.map (CommRingCat.ofHom (algebraMap K L)))),
        ∃ U : Fin (h0 f) → Y.Opens, IsPartition U := by
  classical
  let q := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have h₀ := IsPullback.of_hasPullback f q
  have : IsReduced (pullback f q) := GeometricallyReduced.geometrically_isReduced _ _ _ h₀
  have hex := exists_isPartition (pullback.snd f q)
  rw [h0_eq_of_isPullback f _ _ _ h₀] at hex
  obtain ⟨V, hV⟩ := hex
  let := (structureHom f).toAlgebra
  obtain ⟨e, he⟩ := exists_tmul_sections f _ _ _ h₀
  choose t ht using fun i => exists_finset_lift (e.symm
    (ClopenIdempotents.Construction.clopenIndicator (V i) (hV.isClosed i)))
  refine ⟨Finset.univ.biUnion t, fun L _ _ σ hσ Y a g h => ?_⟩
  choose w hw using fun i => ht i L σ ((Finset.coe_subset.mpr
    (Finset.subset_biUnion_of_mem t (Finset.mem_univ i))).trans hσ)
  obtain ⟨eL, heL⟩ := exists_tmul_sections f L a g h
  let qσ := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hq : qσ ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = q := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact σ.comp_algebraMap
  let b : pullback f q ⟶ Y := h.lift (pullback.fst f q) (pullback.snd f q ≫ qσ) (by
    rw [Category.assoc, hq, pullback.condition])
  have hba : b ≫ a = pullback.fst f q := h.lift_fst ..
  have hbg : b ≫ g = pullback.snd f q ≫ qσ := h.lift_snd ..
  have hb : IsPullback b (pullback.snd f q) g qσ := by
    refine IsPullback.of_right (h₁₂ := a) (v₁₃ := f)
      (h₂₂ := Spec.map (CommRingCat.ofHom (algebraMap K L))) ?_ hbg h
    rw [hba, hq]
    exact h₀
  have : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) hb.flip
    ⟨fun x => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have key (z : TensorProduct K L Γ(X, ⊤)) :
      b.appTop (eL z) = e (Algebra.TensorProduct.map σ (AlgHom.id K _) z) := by
    induction z with
    | tmul l x =>
      rw [Algebra.TensorProduct.map_tmul, heL, he, map_mul, ← structureHom_comp, hbg,
        structureHom_map, ← hba, Scheme.Hom.comp_appTop]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  refine ⟨fun i => Y.basicOpen (eL (w i)), IsPartition.of_preimage b ?_⟩
  convert hV with i
  rw [Scheme.preimage_basicOpen_top, key, hw, RingEquiv.apply_symm_apply,
    ClopenIdempotents.Construction.clopenIndicator_basicOpen]

/-- Over some finite extension `L` of `K`, a proper geometrically reduced scheme over `K` has a
partition into `h⁰` pieces. -/
theorem exists_finiteDimensional_isPartition [IsProper f] [GeometricallyReduced f] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧
      ∀ (Y : Scheme.{u}) (a : Y ⟶ X) (g : Y ⟶ Spec (.of L))
        (_ : IsPullback a g f (Spec.map (CommRingCat.ofHom (algebraMap K L)))),
          ∃ U : Fin (h0 f) → Y.Opens, IsPartition U := by
  obtain ⟨s, hs⟩ := exists_finset_isPartition f
  let L := IntermediateField.adjoin K (s : Set (AlgebraicClosure K))
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  refine ⟨L, inferInstance, inferInstance, this, hs L L.val fun x hx => ?_⟩
  exact ⟨⟨x, IntermediateField.subset_adjoin K _ hx⟩, rfl⟩

end Field

end SectionConjecture.Standard.ConnectedFibres
