import SectionConjecture.Standard.ConnectedFibres.ResidueExtension
import SectionConjecture.Standard.ConnectedFibres.Sections
import SectionConjecture.Standard.ProjectivePresentation
import TauCeti.AlgebraicGeometry.Fibers
import TauCeti.RingTheory.Idempotents.Connected.ScalarExtension
import OAI.AlgebraicGeometry.FormalGeometry.Completion.Projective.Functions
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Zariski's connectedness theorem over a Noetherian local ring

Let `R` be a Noetherian local ring and `f : X ⟶ Spec R` flat and projective with
`Γ(X, 𝒪_X) = R`. Then the special fibre of `f` is geometrically connected
(`connectedSpace_fibre_of_isIso_appTop`): R. Hartshorne, *Algebraic Geometry*, Springer GTM 52,
1977, III, Corollary 11.3; A. Grothendieck, J. Dieudonné, EGA III₁, Corollaire 4.3.2 and
Proposition 4.3.4.

openai/math proves that the special fibre is connected, from the theorem on formal functions
(`projective_infinitesimal_connected`). For geometric connectedness, let `L` be a finite extension
of the residue field `k`. There is a flat local Noetherian `R`-algebra `A` whose residue field
contains `L`. The hypotheses pass to `X_A`, so its special fibre is connected, and it maps onto the
base change to `L`. Finite extensions suffice, since idempotents of `k̄ ⊗ Γ(X_k, 𝒪)` are defined
over a finite extension of `k` (`geometricallyConnected_of_finite`).

`isIso_appTop_of_genericFibre` gives the hypothesis `Γ(X, 𝒪_X) = R` when `R` is a discrete valuation
ring, `X` is integral and the generic fibre is geometrically connected and geometrically reduced.
-/

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open OAI.AlgebraicGeometry.FormalGeometry.Completion

universe u

namespace SectionConjecture.Standard

open ConnectedFibres

/-- If `L ⊗ M` has connected spectrum for every finite extension `L` of the field `k`, then so has
`κ ⊗ M` for every field extension `κ`. -/
theorem connectedSpace_primeSpectrum_tensorProduct_of_finite {k M : Type u} [Field k] [CommRing M]
    [Algebra k M] (h : ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L],
      ConnectedSpace (PrimeSpectrum (L ⊗[k] M))) (κ : Type u) [Field κ] [Algebra k κ] :
    ConnectedSpace (PrimeSpectrum (κ ⊗[k] M)) := by
  let kb := AlgebraicClosure k
  have : Nontrivial M := by
    by_contra h0
    rw [not_nontrivial_iff_subsingleton] at h0
    have h1 := h k
    have h2 : Nontrivial (k ⊗[k] M) := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    exact not_subsingleton _ (inferInstance : Subsingleton (k ⊗[k] M))
  have hnt (E : Type u) [Field E] [Algebra k E] : Nontrivial (E ⊗[k] M) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left k E M
      (FaithfulSMul.algebraMap_injective k M)
  have h1 : ConnectedSpace (PrimeSpectrum (kb ⊗[k] M)) := by
    have := hnt kb
    refine TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun z hz => ?_
    obtain ⟨t, ht⟩ := exists_finset_lift z
    let L := IntermediateField.adjoin k (t : Set kb)
    have : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin fun x _ =>
      Algebra.IsIntegral.isIntegral x
    obtain ⟨w, rfl⟩ := ht L L.val fun x hx => ⟨⟨x, IntermediateField.subset_adjoin k _ hx⟩, rfl⟩
    have hinj : Function.Injective (Algebra.TensorProduct.map L.val (AlgHom.id k M)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := M) L.val.toLinearMap
        Subtype.val_injective
    have hw : IsIdempotentElem w := hinj (by simpa only [map_mul] using hz.eq)
    have := h L
    have := hnt L
    rcases TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mp
      (h L) w hw with h0 | h0
    · exact Or.inl (by rw [h0, map_zero])
    · exact Or.inr (by rw [h0, map_one])
  let Ω := AlgebraicClosure κ
  let σ : kb →ₐ[k] Ω := IsAlgClosed.lift
  let : Algebra kb Ω := σ.toRingHom.toAlgebra
  have : IsScalarTower k kb Ω := .of_algebraMap_eq fun x => (σ.commutes x).symm
  have h2 : ConnectedSpace (PrimeSpectrum (Ω ⊗[k] M)) := by
    have h3 := TauCeti.connectedSpace_primeSpectrum_tensorProduct_of_isAlgClosed kb (kb ⊗[k] M) Ω
    exact (PrimeSpectrum.homeomorphOfRingEquiv
      ((Algebra.TensorProduct.comm kb _ Ω).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange k kb Ω Ω M).toRingEquiv)).connectedSpace_iff.mp h3
  let τ : κ →ₐ[k] Ω := IsScalarTower.toAlgHom k κ Ω
  have := hnt κ
  exact TauCeti.connectedSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.map τ (AlgHom.id k M)).toRingHom
    (Module.Flat.rTensor_preserves_injective_linearMap (M := M) τ.toLinearMap
      (algebraMap κ Ω).injective)

/-- A scheme is connected if and only if the spectrum of its ring of global functions is. -/
theorem connectedSpace_iff_primeSpectrum (X : Scheme.{u}) :
    ConnectedSpace X ↔ ConnectedSpace (PrimeSpectrum Γ(X, ⊤)) := by
  have ht {W V : X.Opens} (hd : Disjoint W V) (hc : W ⊔ V = ⊤) : IsClopen (W : Set X) := by
    refine ⟨?_, W.isOpen⟩
    have : (W : Set X) = (V : Set X)ᶜ := by
      refine Set.Subset.antisymm (fun x hx hx' => hd.le_bot ⟨hx, hx'⟩) fun x hx => ?_
      have hx1 : x ∈ W ⊔ V := hc ▸ TopologicalSpace.Opens.mem_top x
      exact hx1.resolve_right hx
    rw [this]
    exact V.isOpen.isClosed_compl
  constructor
  · intro h
    have : Nonempty (⊤ : X.Opens) := ⟨⟨Nonempty.some inferInstance, trivial⟩⟩
    have : Nontrivial Γ(X, ⊤) := inferInstance
    refine TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun e he => ?_
    have h1 : IsClopen (X.basicOpen e : Set X) := by
      refine ht (V := X.basicOpen (1 - e)) ?_ ?_
      · rw [disjoint_iff, ← Scheme.basicOpen_mul, mul_sub, mul_one, he.eq, sub_self,
          Scheme.basicOpen_zero]
      · have h1 := Scheme.basicOpen_add_le X e (1 - e)
        rwa [add_sub_cancel, Scheme.basicOpen_one, top_le_iff] at h1
    rcases isClopen_iff.mp h1 with h2 | h2
    · left
      refine GlobalIdempotentExt.Construction.global_idempotent_ext he .zero ?_
      rw [Scheme.basicOpen_zero]
      exact TopologicalSpace.Opens.ext h2
    · right
      refine GlobalIdempotentExt.Construction.global_idempotent_ext he .one ?_
      rw [Scheme.basicOpen_one]
      exact TopologicalSpace.Opens.ext h2
  · intro h
    have : Nontrivial Γ(X, ⊤) := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    rw [connectedSpace_iff_clopen]
    refine ⟨GlobalDomainConnected.Construction.scheme_nonempty_of_nontrivial_globalFunctions X,
      fun s hs => ?_⟩
    let U : X.Opens := ⟨s, hs.isOpen⟩
    refine (TauCeti.eq_zero_or_eq_one_of_isIdempotentElem
      (ClopenIdempotents.Construction.clopenIndicator_isIdempotent U hs.isClosed)).imp
      (fun h => ?_) fun h => ?_
    · exact congrArg (fun U : X.Opens => (U : Set X))
        ((ClopenIdempotents.Construction.clopenIndicator_eq_zero_iff U hs.isClosed).mp h)
    · exact congrArg (fun U : X.Opens => (U : Set X))
        ((ClopenIdempotents.Construction.clopenIndicator_eq_one_iff U hs.isClosed).mp h)

/-- A proper scheme over a field `k` is geometrically connected if its base change to every finite
extension of `k` is connected. -/
theorem geometricallyConnected_of_finite {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f]
    (h : ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L],
      ConnectedSpace (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u})) :
    GeometricallyConnected f := by
  let := (structureHom f).toAlgebra
  have key (L : Type u) [Field L] [Algebra k L] (Y : Scheme.{u}) (a : Y ⟶ X)
      (g : Y ⟶ Spec (.of L))
      (hY : IsPullback a g f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
      ConnectedSpace Y ↔ ConnectedSpace (PrimeSpectrum (L ⊗[k] Γ(X, ⊤))) := by
    obtain ⟨e, -⟩ := exists_tmul_sections f L a g hY
    rw [connectedSpace_iff_primeSpectrum,
      (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff]
  refine ⟨fun L _ y Y a g hY => ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = y := ⟨_, Spec.map_preimage _⟩
  let : Algebra k L := φ.hom.toAlgebra
  exact (key L Y a g hY).mpr (connectedSpace_primeSpectrum_tensorProduct_of_finite (fun L _ _ _ =>
    (key L _ _ _ (IsPullback.of_hasPullback _ _)).mp (h L)) L)

/-- A nonempty proper flat scheme over a local ring meets all fibres. -/
theorem surjective_of_isProper_of_flat {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    [Nonempty X] (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] : Surjective f := by
  refine ⟨fun y => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨z, -, hz⟩ := (Scheme.Hom.isClosedMap f).specializingMap
    (show f x ⤳ closedPoint R from specializes_closedPoint _)
  obtain ⟨w, -, hw⟩ := (Flat.generalizingMap f)
    (show y ⤳ f z from hz ▸ specializes_closedPoint y)
  exact ⟨w, hw⟩

/-- The global functions of a proper, geometrically connected and geometrically reduced scheme over
a field are the constants. -/
theorem structureHom_surjective {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsProper f] [GeometricallyConnected f] [GeometricallyReduced f] :
    Function.Surjective (structureHom f) := by
  have hf := (geometricallyConnected_iff_h0_eq_one f).mp ‹_›
  let := (structureHom f).toAlgebra
  have : Nontrivial Γ(X, ⊤) := Module.nontrivial_of_finrank_pos (R := K) (by
    rw [show Module.finrank K Γ(X, ⊤) = 1 from hf]; exact one_pos)
  intro s
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := K) (1 : Γ(X, ⊤)) one_ne_zero).mp hf s
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]; rfl⟩

/-- Let `X` be integral and proper over a discrete valuation ring `R`, with geometrically connected
and geometrically reduced generic fibre. Then `Γ(X, 𝒪_X) = R`: a global function is integral over
`R`, and on the generic fibre it is a constant `c ∈ K`, so `c ∈ R`. -/
theorem isIso_appTop_of_genericFibre {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of R)) [IsProper f]
    [GeometricallyConnected (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))]
    [GeometricallyReduced (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))] :
    IsIso f.appTop := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let j := pullback.fst f q
  let g := pullback.snd f q
  have : IsOpenImmersion q := TauCeti.isOpenImmersion_Spec_map_fractionRing R K
  have : ConnectedSpace (pullback f q : Scheme.{u}) :=
    GeometricallyConnected.connectedSpace_of_subsingleton g
  have hnt : Nontrivial Γ((pullback f q : Scheme.{u}), ⊤) := by
    have : Nonempty (⊤ : (pullback f q : Scheme.{u}).Opens) :=
      ⟨⟨Nonempty.some inferInstance, trivial⟩⟩
    infer_instance
  have hj : Function.Injective j.appTop := by
    have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense
      (Set.range_nonempty _)⟩
    have : IsSchemeTheoreticallyDominant j := .of_isDominant j
    exact j.app_injective ⊤
  have hcomp (r : R) : j.appTop (structureHom f r) = structureHom g (algebraMap R K r) := by
    rw [← structureHom_comp, ← structureHom_map g (algebraMap R K)]
    exact congrArg (fun h => structureHom h r) (pullback.condition (f := f) (g := q))
  have hbij : Function.Bijective (structureHom f) := by
    refine ⟨fun a b hab => ?_, fun s => ?_⟩
    · have h1 := congrArg j.appTop hab
      rw [hcomp, hcomp] at h1
      exact IsFractionRing.injective R K ((structureHom g).injective h1)
    · obtain ⟨c, hc⟩ := structureHom_surjective g (j.appTop s)
      have h1 : (structureHom f).IsIntegralElem s := by
        have h2 : (structureHom f).IsIntegral := by
          refine RingHom.IsIntegral.trans _ _ ?_ (isIntegral_appTop_of_universallyClosed f)
          exact RingHom.isIntegral_of_surjective _
            (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.surjective
        exact h2 s
      obtain ⟨p, hp, hps⟩ := h1
      have h2 : IsIntegral R c := by
        refine ⟨p, hp, (structureHom g).injective ?_⟩
        rw [map_zero, Polynomial.hom_eval₂, hc]
        have h3 := congrArg j.appTop.hom hps
        rw [map_zero, Polynomial.hom_eval₂] at h3
        rw [← h3]
        congr 1
        ext r
        exact (hcomp r).symm
      obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
      exact ⟨r, hj ((hcomp r).trans hc)⟩
  have : IsIso ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  exact (isIso_comp_left_iff (Scheme.ΓSpecIso (.of R)).inv f.appTop).mp this

section Projective

variable {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}} [Nonempty X]
  (f : X ⟶ Spec (.of R)) [IsProjective f] [IsProper f] [Flat f] [IsIso f.appTop]

/-- The special fibre of a flat projective `X` over `R` with `Γ(X, 𝒪_X) = R` is connected, also
after base change to a subfield `L` of the residue field that receives `R`. -/
theorem connectedSpace_pullback_of_ringHom [IsNoetherianRing R] {L : Type} [Field L] [Algebra R L]
    (φ : L →+* ResidueField R) (hφ : ∀ r, φ (algebraMap R L r) = residue R r) :
    ConnectedSpace (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L))) : Scheme.{0}) := by
  have := surjective_of_isProper_of_flat f
  obtain ⟨P⟩ := nonempty_projectivePresentation f
  have : X.IsSeparated := (Scheme.isSeparated_iff _).mpr (by
    rw [← terminal.comp_from f]; infer_instance)
  have h1 := Projective.Functions.Construction.projective_infinitesimal_connected f P
  let I := maximalIdeal R
  let q : Spec (.of (R ⧸ I ^ (0 + 1))) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (0 + 1))))
  have h2 : ConnectedSpace (pullback f q : Scheme.{0}) := h1
  have hI : I = I ^ (0 + 1) := by simp
  let ψ : L →+* R ⧸ I ^ (0 + 1) := (Ideal.quotEquivOfEq hI).toRingHom.comp φ
  have hψ : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap R L)) = q := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    change Ideal.quotEquivOfEq hI (φ (algebraMap R L r)) = _
    rw [hφ]
    rfl
  let p := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R L)))
  let b : pullback f q ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ψ)) (by
      rw [Category.assoc, hψ, pullback.condition])
  have hb : IsPullback b (pullback.snd f q) p (Spec.map (CommRingCat.ofHom ψ)) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (v₁₃ := f)
      (h₂₂ := Spec.map (CommRingCat.ofHom (algebraMap R L))) ?_ (pullback.lift_snd ..)
      (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, hψ]
    exact IsPullback.of_hasPullback f q
  have : Nontrivial (R ⧸ I ^ (0 + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr (by simpa using (maximalIdeal.isMaximal R).ne_top)
  have : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) hb.flip
    ⟨fun x => ⟨Nonempty.some (inferInstanceAs (Nonempty (PrimeSpectrum (R ⧸ I ^ (0 + 1))))),
      Subsingleton.elim (α := PrimeSpectrum L) _ _⟩⟩
  exact b.surjective.connectedSpace b.continuous

/-- **Zariski's connectedness theorem** over a Noetherian local ring `R`, for `f : X ⟶ Spec R` flat
and projective with `Γ(X, 𝒪_X) = R`: the base change of the special fibre to every extension of the
residue field is connected. -/
theorem connectedSpace_fibre_of_isIso_appTop [IsNoetherianRing R] {κ : Type} [Field κ] [Algebra R κ]
    (hκ : RingHom.ker (algebraMap R κ) = maximalIdeal R) :
    ConnectedSpace (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R κ))) : Scheme.{0}) := by
  have loc {L : Type} [Field L] [Algebra R L] (hL : RingHom.ker (algebraMap R L) = maximalIdeal R) :
      IsLocalHom (algebraMap R L) := ⟨fun a ha => by
    by_contra h0
    have h1 : a ∈ maximalIdeal R := h0
    rw [← hL] at h1
    exact ha.ne_zero h1⟩
  let k := ResidueField R
  let qk := Spec.map (CommRingCat.ofHom (algebraMap R k))
  -- the fibre over a finite extension of the residue field
  have hfin (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L] : ConnectedSpace
      (pullback (pullback.snd f qk) (Spec.map (CommRingCat.ofHom (algebraMap k L))) :
        Scheme.{0}) := by
    let : Algebra R L := ((algebraMap k L).comp (algebraMap R k)).toAlgebra
    have t1 : IsScalarTower R k L := .of_algebraMap_eq fun _ => rfl
    have : IsLocalHom (algebraMap R k) := inferInstanceAs (IsLocalHom (residue R))
    have : IsLocalHom (algebraMap R L) := RingHom.isLocalHom_comp (algebraMap k L) (algebraMap R k)
    have : Module.Finite R k := .of_surjective (Algebra.linearMap R k) residue_surjective
    have : Module.Finite R L := .trans k L
    obtain ⟨t, ht⟩ := (inferInstance : Algebra.FiniteType R L).out
    obtain ⟨A, _, _, _, _, _, _, φ, hφ⟩ := exists_flat_local_of_finset t R
      (fun x _ => Algebra.IsIntegral.isIntegral x) ht
    let qA := Spec.map (CommRingCat.ofHom (algebraMap R A))
    have : Flat qA := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
    let fA := pullback.snd f qA
    have := surjective_of_isProper_of_flat f
    have : Nonempty (pullback f qA : Scheme.{0}) := by
      obtain ⟨x, -⟩ := fA.surjective (closedPoint A)
      exact ⟨x⟩
    have : IsIso fA.appTop :=
      (Proper.FlatSections.Construction.proper_flat_affine_sections_isPushout f
        qA).isIso_inr_of_isIso
    -- `L` maps to the residue field of `A`
    let : Algebra A (ResidueField A) := inferInstance
    have h1 := connectedSpace_pullback_of_ringHom fA (L := ResidueField A) (.id _) fun _ => rfl
    let qL := Spec.map (CommRingCat.ofHom (algebraMap R L))
    let qkA := Spec.map (CommRingCat.ofHom (algebraMap A (ResidueField A)))
    have hq : Spec.map (CommRingCat.ofHom φ) ≫ qL = qkA ≫ qA := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext r
      exact hφ r
    have hq' : Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ qk = qL := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hL : IsPullback (pullback.fst (pullback.snd f qk)
        (Spec.map (CommRingCat.ofHom (algebraMap k L))) ≫ pullback.fst f qk)
        (pullback.snd _ _) f qL :=
      hq' ▸ (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback f qk)
    have hA : IsPullback (pullback.fst fA qkA ≫ pullback.fst f qA) (pullback.snd _ _) f
        (Spec.map (CommRingCat.ofHom φ) ≫ qL) :=
      hq ▸ (IsPullback.of_hasPullback fA qkA).paste_horiz (IsPullback.of_hasPullback f qA)
    let b := hL.lift _ (pullback.snd fA qkA ≫ Spec.map (CommRingCat.ofHom φ))
      (by rw [hA.w, Category.assoc])
    have hb : IsPullback b (pullback.snd fA qkA) (pullback.snd _ _)
        (Spec.map (CommRingCat.ofHom φ)) := by
      refine IsPullback.of_right ?_ (hL.lift_snd ..) hL
      rw [hL.lift_fst]
      exact hA
    have : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) hb.flip
      ⟨fun x => ⟨closedPoint (ResidueField A), Subsingleton.elim (α := PrimeSpectrum L) _ _⟩⟩
    exact b.surjective.connectedSpace b.continuous
  have hgeom : GeometricallyConnected (pullback.snd f qk) := geometricallyConnected_of_finite _ hfin
  have := loc hκ
  let σ : k →+* κ := ResidueField.lift (algebraMap R κ)
  have hσ : Spec.map (CommRingCat.ofHom σ) ≫ qk =
      Spec.map (CommRingCat.ofHom (algebraMap R κ)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let b := pullback.lift (f := f) (g := qk) (pullback.fst _ _)
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R κ))) ≫
      Spec.map (CommRingCat.ofHom σ)) (by rw [Category.assoc, hσ, pullback.condition])
  refine hgeom.geometrically_connectedSpace (Spec.map (CommRingCat.ofHom σ)) b
    (pullback.snd _ _) ?_
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (v₁₃ := f) (h₂₂ := qk) ?_
    (pullback.lift_snd ..) (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_fst, hσ]
  exact IsPullback.of_hasPullback _ _

end Projective

end SectionConjecture.Standard
