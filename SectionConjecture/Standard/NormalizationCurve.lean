import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IntegralScheme
import SectionConjecture.Curves.ModelPlaces
import SectionConjecture.Standard.CurveCoverEtale
import SectionConjecture.Standard.ModelMorphism
import SectionConjecture.Standard.NormalizationGeneric

/-!
# Curves over a proper scheme, through the generic point

Facts about a smooth projective curve `X` over `K` with generic point `η : Spec F → X`, for N1a.2
(#1977, `Standard/NormalModelRealize.lean`).

* `evalAt η V`: the value in `F` of a section of an open `V` that contains the generic point.
* `evalAt_comp`, `evalAt_appLE`, `evalAt_specMap`: how it behaves under morphisms.
* `isFractionRing_evalAt`, `isIntegrallyClosedIn_evalAt`: for `V` affine, `F` is the fraction field
  of `Γ(X, V)`, and `Γ(X, V)` is integrally closed in `F`.
* `exists_hom_of_isProper`: `Spec F → Y` extends to `X → Y`, for `Y` proper over `K`.
* `isFinite_of_transcendental`: `X → Y` is finite if some function on `Y` has a transcendental
  value in `F`.
-/

noncomputable section

namespace SectionConjecture.Normalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The value in `F` of a section over `V`, at a point `η : Spec F → Y` that factors through `V`. -/
def evalAt {Y : Scheme.{0}} (η : Spec (.of F) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ η ⁻¹ᵁ V) :
    Γ(Y, V) →+* F :=
  (η.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of F)).hom).hom

/-- The value of a section pulled back along `q : Y → P`. -/
theorem evalAt_comp {Y P : Scheme.{0}} (η : Spec (.of F) ⟶ Y) (q : Y ⟶ P) (U : P.Opens)
    (h : ⊤ ≤ (η ≫ q) ⁻¹ᵁ U) (x : Γ(P, U)) :
    evalAt (η ≫ q) U h x = evalAt η (q ⁻¹ᵁ U) h (q.app U x) := by
  simp only [evalAt, Scheme.Hom.comp_appLE, Category.assoc, CommRingCat.hom_comp,
    RingHom.comp_apply]

/-- The value of a section does not change when it is restricted. -/
theorem evalAt_map {Y : Scheme.{0}} (η : Spec (.of F) ⟶ Y) {V W : Y.Opens} (hVW : V ≤ W)
    (h : ⊤ ≤ η ⁻¹ᵁ V) (x : Γ(Y, W)) :
    evalAt η V h (Y.presheaf.map (homOfLE hVW).op x) =
      evalAt η W (h.trans (η.preimage_mono hVW)) x := by
  simp only [evalAt, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [← Scheme.Hom.map_appLE η h (homOfLE hVW).op]
  rfl

/-- The value of a section pulled back along `q : Y → P` and restricted to `V`. -/
theorem evalAt_appLE {Y P : Scheme.{0}} (η : Spec (.of F) ⟶ Y) (q : Y ⟶ P) {U : P.Opens}
    {V : Y.Opens} (e : V ≤ q ⁻¹ᵁ U) (h : ⊤ ≤ η ⁻¹ᵁ V) (h' : ⊤ ≤ (η ≫ q) ⁻¹ᵁ U) (x : Γ(P, U)) :
    evalAt η V h (q.appLE U V e x) = evalAt (η ≫ q) U h' x := by
  simp only [evalAt, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [← Scheme.Hom.appLE_comp_appLE η q U V ⊤ e h]
  rfl

/-- The value of a constant function at `Spec φ : Spec F → Spec R`. -/
theorem evalAt_specMap {R : Type} [CommRing R] (φ : R →+* F)
    (h : ⊤ ≤ Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤) (a : R) :
    evalAt (Spec.map (CommRingCat.ofHom φ)) ⊤ h ((Scheme.ΓSpecIso (.of R)).inv a) = φ a := by
  have e : (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ h ≫ (Scheme.ΓSpecIso (.of F)).hom =
      (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom φ := by
    rw [← Scheme.ΓSpecIso_naturality]
    congr 1
  have e' := (congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·) e).trans (Iso.inv_hom_id_assoc _ _)
  exact congr(($e').hom a)

section Integral

variable {Y : Scheme.{0}} [IsIntegral Y] (η : Spec (.of F) ⟶ Y) [Flat η] [Mono η]

set_option backward.isDefEq.respectTransparency false in
/-- A flat monomorphism `η : Spec F → Y` to an integral scheme identifies `F` with the function
field of `Y`, and the value of a section is its image in the function field. -/
theorem exists_evalAt_eq : ∃ u : Y.functionField ≃+* F, ∀ (V : Y.Opens) [Nonempty V]
    (h : ⊤ ≤ η ⁻¹ᵁ V) (x : Γ(Y, V)), evalAt η V h x = u (Y.germToFunctionField V x) := by
  obtain ⟨u, hu, hη⟩ := SmoothProjCurve.exists_stalk_spec_map η
  refine ⟨RingEquiv.ofBijective u.hom (isIso_SpecMap_iff.mp hu), fun V _ h x => ?_⟩
  subst hη
  have hV : genericPoint Y ∈ V :=
    ((genericPoint_spec Y).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  have : (Spec.map u ≫ Y.fromSpecStalk (genericPoint Y)).appLE V ⊤ h ≫
      (Scheme.ΓSpecIso (.of F)).hom = Y.germToFunctionField V ≫ u := by
    simp only [Scheme.Hom.comp_appLE, Scheme.fromSpecStalk_app hV, Category.assoc,
      Scheme.Hom.map_appLE_assoc]
    have e : (Spec.map u).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso (.of F)).hom =
        (Scheme.ΓSpecIso _).hom ≫ u := by
      rw [← Scheme.ΓSpecIso_naturality]
      congr 1
    refine (congrArg (fun a => Y.presheaf.germ V (genericPoint Y) hV ≫
      (Scheme.ΓSpecIso _).inv ≫ a) e).trans ?_
    rw [Iso.inv_hom_id_assoc]
  exact congr(($this).hom x)

/-- `F` is the fraction field of the functions on a nonempty affine open of `Y`. -/
theorem isFractionRing_evalAt {V : Y.Opens} (hV : IsAffineOpen V) [Nonempty V]
    (h : ⊤ ≤ η ⁻¹ᵁ V) :
    letI := (evalAt η V h).toAlgebra
    IsFractionRing Γ(Y, V) F := by
  let _ := (evalAt η V h).toAlgebra
  obtain ⟨u, hu⟩ := exists_evalAt_eq η
  have := functionField_isFractionRing_of_isAffineOpen Y V hV
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors Γ(Y, V))
    (AlgEquiv.ofRingEquiv (f := u) fun x => (hu V h x).symm)

end Integral

variable (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver)

/-- The functions on a nonempty affine open of a smooth projective curve are integrally closed in
the function field `F`. -/
theorem isIntegrallyClosedIn_evalAt (hη : Flat η.left ∧ Mono η.left) {V : X.toOver.left.Opens}
    (hV : IsAffineOpen V) [Nonempty V] (h : ⊤ ≤ η.left ⁻¹ᵁ V) :
    letI := (evalAt η.left V h).toAlgebra
    IsIntegrallyClosedIn Γ(X.toOver.left, V) F := by
  let _ := (evalAt η.left V h).toAlgebra
  obtain ⟨_, _⟩ := hη
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsFractionRing Γ(X.toOver.left, V) F := isFractionRing_evalAt η.left hV h
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn F).mp
    (OAI.NumericalDimensionOne.integrallyClosed_affine_of_stalks X.isIntegrallyClosed_stalk hV)

/-- **A map from the generic point of a curve to a proper scheme extends to the curve.** -/
theorem exists_hom_of_isProper (hη : Flat η.left ∧ Mono η.left) {Y : Scheme.{0}}
    (sY : Y ⟶ Spec (.of K)) [IsProper sY] (g : Spec (.of F) ⟶ Y)
    (hg : g ≫ sY = Spec.map (CommRingCat.ofHom (algebraMap K F))) :
    ∃ h : X.toOver.left ⟶ Y, η.left ≫ h = g ∧ h ≫ sY = X.toOver.hom := by
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsLocallyNoetherian X.toOver.left :=
    LocallyOfFiniteType.isLocallyNoetherian X.toOver.hom
  have : SmoothOfRelativeDimension 1 X.toOver.hom :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun x ↦ by
      exact_mod_cast (X.toOver.hom.rdim_eq_dim x).trans X.dim_eq_one⟩
  obtain ⟨i, hi⟩ := (Scheme.Hom.flat_mono_iff_generic η.left).mp hη
  have hη' : η.left ≫ X.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K F)) := Over.w η
  obtain ⟨f, hf, hfo⟩ :=
    OAI.NumericalDimensionOne.exists_extension_from_functionField_of_smooth_curve
      X.toOver.hom sY (i.inv ≫ g) (by
        rw [← cancel_epi i.hom, Category.assoc, Iso.hom_inv_id_assoc, hg, ← Category.assoc, hi,
          hη'])
  exact ⟨f, by rw [← hi, Category.assoc, hf, Iso.hom_inv_id_assoc], hfo⟩

/-- **A nonconstant map from a curve is finite**: if some section on `Y` has a transcendental value
at the generic point of `X`, then `h : X → Y` is finite. -/
theorem isFinite_of_transcendental {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of K)) [IsProper sY]
    (h : X.toOver.left ⟶ Y) (hh : h ≫ sY = X.toOver.hom) (U : Y.Opens)
    (hU : ⊤ ≤ (η.left ≫ h) ⁻¹ᵁ U) (t : Γ(Y, U))
    (ht : Transcendental K (evalAt (η.left ≫ h) U hU t)) : IsFinite h := by
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsLocallyNoetherian X.toOver.left := LocallyOfFiniteType.isLocallyNoetherian X.toOver.hom
  have : CompactSpace X.toOver.left := QuasiCompact.compactSpace_of_compactSpace X.toOver.hom
  have : IsNoetherian X.toOver.left := {}
  have : SmoothOfRelativeDimension 1 X.toOver.hom :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun x ↦ by
      exact_mod_cast (X.toOver.hom.rdim_eq_dim x).trans X.dim_eq_one⟩
  have : IsProper (h ≫ sY) := hh ▸ inferInstance
  have : IsProper h := IsProper.of_comp h sY
  have : IsProper (h.toImage ≫ h.imageι) := by rwa [Scheme.Hom.toImage_imageι]
  have : IsProper h.toImage := IsProper.of_comp h.toImage h.imageι
  have : Nontrivial h.image := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    -- otherwise `h` maps `X` into `U`, and `t` gives a global function, which is algebraic
    obtain ⟨z⟩ : Nonempty (Spec (.of F)) := inferInstance
    have hz : h (η.left z) ∈ U := hU (Set.mem_univ z)
    have htop : (⊤ : X.toOver.left.Opens) ≤ h ⁻¹ᵁ U := fun x _ => by
      have e (y) : h y = h.imageι (h.toImage y) := by
        rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
      change h x ∈ U
      rw [e, Subsingleton.elim (h.toImage x) (h.toImage (η.left z)), ← e]
      exact hz
    have hint : (X.toOver.hom.appTop).hom.IsIntegral :=
      isIntegral_appTop_of_universallyClosed X.toOver.hom
    let r : Γ(X.toOver.left, ⊤) := h.appLE U ⊤ htop t
    have hr : evalAt η.left ⊤ le_top r = evalAt (η.left ≫ h) U hU t := by
      exact evalAt_appLE η.left h htop le_top hU t
    refine ht ?_
    rw [← hr, isAlgebraic_iff_isIntegral]
    have hK : (evalAt η.left ⊤ le_top).comp (X.toOver.hom.appTop).hom =
        (algebraMap K F).comp (Scheme.ΓSpecIso (.of K)).hom.hom := by
      have hη' : η.left ≫ X.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K F)) := Over.w η
      have e : X.toOver.hom.appTop ≫ η.left.appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso (.of F)).hom =
          (Scheme.ΓSpecIso (.of K)).hom ≫ CommRingCat.ofHom (algebraMap K F) := by
        rw [← Scheme.ΓSpecIso_naturality, ← hη', Scheme.Hom.comp_appTop, Category.assoc]
        congr 1
      exact congr(($e).hom)
    obtain ⟨P, hP, hP0⟩ := hint r
    refine ⟨P.map (Scheme.ΓSpecIso (.of K)).hom.hom, hP.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← hK, ← Polynomial.hom_eval₂]
    exact (congrArg _ hP0).trans (map_zero _)
  have : IsIntegral h.image := by
    open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction in
    exact IntegralScheme.IntegralSchemeImage.integral h
  have : IsFinite h.toImage :=
    OAI.NumericalDimensionOne.finite_of_proper_dominant_from_smooth_curve X.toOver.hom h.toImage
  rw [← Scheme.Hom.toImage_imageι h]
  infer_instance

end SectionConjecture.Normalization
