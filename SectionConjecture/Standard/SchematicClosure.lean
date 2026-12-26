import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RingHom.QuasiFinite
import OAI.AlgebraicGeometry.Albanese.Construction.GroupLifts
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite

/-!
# Schematic closures over a Dedekind domain

Let `R` be a Dedekind domain with fraction field `K`, let `X` be a scheme over `R` and let
`j : Z ⟶ X_K` be a morphism of `K`-schemes. The schematic closure `schematicClosure j` of `Z` in
`X` is the scheme-theoretic image of `Z ⟶ X_K ⟶ X` (Mathlib's `Scheme.Hom.image`). This file
proves the properties of EGA IV₂, (2.8.5), over such a base:

* `flat_schematicClosure_hom`: the closure is flat over `R`, its sections being torsion-free;
* `isIso_toGenericFibreSchematicClosure`: if `j` is a closed immersion, the generic fibre of the
  closure is `Z`;
* `schematicClosureLift`: a morphism to `X` from a flat `R`-scheme whose generic fibre factors
  through `Z` factors through the closure;
* `isFinite_schematicClosure_hom`: if `X` is proper over `R` and `Z` is finite over `K`, the
  closure is finite over `R`;
* `grpObjSchematicClosure`, `isMonHom_schematicClosureι`: if `j` is a closed immersion of group
  schemes, the closure is a closed subgroup scheme of `X`.

The finiteness rests on a Krull–Akizuki statement, `quasiFinite_of_injective_linearMap`: an
algebra over a one-dimensional Noetherian domain that embeds into a finite-dimensional vector space
over the fraction field is quasi-finite. Its special fibres come from the Krull–Akizuki length
bound `TauCeti.isFiniteLength_quotient_lsmul`. The group law is restricted to the closure with
`OAI.AlgebraicGeometry.Albanese.Construction.GroupLifts.groupOfMono`.

Searched Mathlib, TauCeti and openai/math for the flatness, the finiteness or the group structure
of schematic closures: none has them. Mathlib has the scheme-theoretic image, the lifting property
`IsClosedImmersion.lift` and scheme-theoretic dominance, which are used here.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

namespace SectionConjecture.Standard

/-! ### Commutative algebra -/

/-- Let `P` be a prime of `R` and `N` a finitely generated submodule of an `R`-module `M`. If
every element of `M` has a multiple by an element outside `P` that lies in `N ⊔ P • ⊤`, then the
fibre `κ(P) ⊗[R] M` is a finite `κ(P)`-module. -/
theorem finite_fiber_of_exists_smul_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Ideal R) [P.IsPrime] (N : Submodule R M) (hN : N.FG)
    (h : ∀ m : M, ∃ s ∉ P, s • m ∈ N ⊔ P • ⊤) :
    Module.Finite P.ResidueField (P.ResidueField ⊗[R] M) := by
  classical
  obtain ⟨S, rfl⟩ := hN
  let ι : M →ₗ[R] P.ResidueField ⊗[R] M := TensorProduct.mk R P.ResidueField M 1
  have hP (x : M) (hx : x ∈ P • (⊤ : Submodule R M)) : ι x = 0 := by
    refine Submodule.smul_induction_on hx (fun p hp m _ ↦ ?_) fun x y hx hy ↦ ?_
    · rw [map_smul, TensorProduct.mk_apply, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
        (Ideal.algebraMap_residueField_eq_zero).mpr hp, TensorProduct.zero_tmul]
    · rw [map_add, hx, hy, add_zero]
  have key (m : M) : ι m ∈ Submodule.span P.ResidueField (ι '' S) := by
    obtain ⟨s, hs, hsm⟩ := h m
    obtain ⟨n, hn, x, hx, hnx⟩ := Submodule.mem_sup.mp hsm
    have h1 : algebraMap R P.ResidueField s • ι m ∈ Submodule.span P.ResidueField (ι '' S) := by
      rw [algebraMap_smul, ← map_smul, ← hnx, map_add, hP x hx, add_zero]
      refine Submodule.span_le_restrictScalars R P.ResidueField _ ?_
      rw [← Submodule.map_span]
      exact Submodule.mem_map_of_mem hn
    have hs' : algebraMap R P.ResidueField s ≠ 0 := by
      rwa [ne_eq, Ideal.algebraMap_residueField_eq_zero]
    have := Submodule.smul_mem _ (algebraMap R P.ResidueField s)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hs', one_smul] at this
  refine ⟨⟨S.image ι, ?_⟩⟩
  rw [Finset.coe_image, eq_top_iff]
  rintro x -
  induction x with
  | tmul c m =>
    have : c ⊗ₜ[R] m = c • ι m := by simp [ι, TensorProduct.smul_tmul']
    rw [this]
    exact Submodule.smul_mem _ c (key m)
  | add x y hx hy => exact add_mem hx hy

/-- **Quasi-finiteness from an embedding** (Krull–Akizuki). Let `R` be a Noetherian domain of
dimension at most one with fraction field `K`, and let `A` be an `R`-algebra with an injective
`R`-linear map into a finite-dimensional `K`-vector space. Then `A` is quasi-finite over `R`: every
fibre `κ(P) ⊗[R] A` is finite over `κ(P)`.

At a nonzero prime `P ∋ a`, the Krull–Akizuki length bound `TauCeti.isFiniteLength_quotient_lsmul`
(H. Matsumura, *Commutative Ring Theory*, proof of Theorem 11.7) shows that `A ⧸ aA` has finite
length. At the zero prime, clear the denominators of finitely many spanning vectors. -/
theorem quasiFinite_of_injective_linearMap {R K A V : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing A] [Algebra R A] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    [Module.Finite K V] (ψ : A →ₗ[R] V) (hψ : Function.Injective ψ) :
    Algebra.QuasiFinite R A := by
  classical
  refine ⟨fun P _ ↦ ?_⟩
  by_cases hP : P = ⊥
  · subst hP
    have hfg : (Submodule.span K (Set.range ψ)).FG := IsNoetherian.noetherian _
    obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
    let S : Finset A := s.preimage ψ hψ.injOn
    have hsS : (s : Set V) = ψ '' S := by
      rw [Finset.coe_preimage, Set.image_preimage_eq_of_subset hs]
    refine finite_fiber_of_exists_smul_mem ⊥ (Submodule.span R S)
      (Submodule.fg_span S.finite_toSet) fun m ↦ ?_
    have hm : ψ m ∈ Submodule.span K (s : Set V) := hspan ▸ Submodule.subset_span ⟨m, rfl⟩
    obtain ⟨y, hy, z, hz⟩ := (IsLocalization.mem_span_iff (nonZeroDivisors R)).mp hm
    refine ⟨z, by simp, Submodule.mem_sup_left ?_⟩
    rw [hsS, ← Submodule.map_span] at hy
    obtain ⟨n, hn, hny⟩ := hy
    have : ψ ((z : R) • m) = ψ n := by
      rw [map_smul, hz, ← smul_assoc, Algebra.smul_def, IsLocalization.mk'_spec', map_one,
        one_smul, hny]
    rwa [hψ this]
  · obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    let L : Submodule R A := LinearMap.range (LinearMap.lsmul R A a)
    have hlen : IsFiniteLength R (A ⧸ L) := by
      rw [← Module.length_ne_top_iff,
        TauCeti.length_quotient_lsmul_congr (LinearEquiv.ofInjective ψ hψ) a,
        Module.length_ne_top_iff]
      exact TauCeti.isFiniteLength_quotient_lsmul (K := K) (LinearMap.range ψ) a ha0
    have : IsNoetherian R (A ⧸ L) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hlen).1
    obtain ⟨n, t, ht⟩ := Module.Finite.exists_fin (R := R) (M := A ⧸ L)
    choose t' ht' using fun i ↦ Submodule.Quotient.mk_surjective L (t i)
    refine finite_fiber_of_exists_smul_mem P (Submodule.span R (Set.range t'))
      (Submodule.fg_span (Set.finite_range t')) fun m ↦ ⟨1, ?_, ?_⟩
    · exact (Ideal.ne_top_iff_one P).mp ‹P.IsPrime›.ne_top
    rw [one_smul]
    have htop : L ⊔ Submodule.span R (Set.range t') = ⊤ := by
      rw [← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp,
        show ⇑L.mkQ ∘ t' = t from funext ht', ht]
    have hLP : L ≤ P • ⊤ := by
      rintro _ ⟨y, rfl⟩
      exact Submodule.smul_mem_smul haP Submodule.mem_top
    have hm : m ∈ L ⊔ Submodule.span R (Set.range t') := htop ▸ Submodule.mem_top
    rw [sup_comm] at hm
    exact sup_le_sup_left hLP _ hm

/-- Ring-map form of `quasiFinite_of_injective_linearMap`. Let `R` be a Noetherian domain of
dimension at most one with fraction field `K`. If `f : R →+* A` followed by an injective
`g : A →+* B` equals `R → K → B` for a finite `h : K →+* B`, then `f` is quasi-finite. -/
theorem ringHom_quasiFinite_of_injective_comp {R K A B : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing A] [CommRing B] (f : R →+* A) (g : A →+* B) (hg : Function.Injective g)
    (h : K →+* B) (hh : h.Finite) (hgf : g.comp f = h.comp (algebraMap R K)) : f.QuasiFinite := by
  let := f.toAlgebra
  let := h.toAlgebra
  let : Algebra R B := (h.comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite K B := hh
  let ψ : A →ₗ[R] B :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r a ↦ by
        rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def]
        exact congrArg (· * g a) (RingHom.congr_fun hgf r) }
  exact quasiFinite_of_injective_linearMap (K := K) ψ hg

/-- Let `R` be a Dedekind domain with fraction field `K`. If `f : R →+* A` followed by an injective
`g : A →+* B` factors through `K`, then `f` is flat: `A` is torsion-free over `R`, and torsion-free
modules over a Dedekind domain are flat. -/
theorem ringHom_flat_of_injective_comp {R K A B : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A] [CommRing B] (f : R →+* A)
    (g : A →+* B) (hg : Function.Injective g) (h : K →+* B)
    (hgf : g.comp f = h.comp (algebraMap R K)) : f.Flat := by
  algebraize [f]
  have : Module.IsTorsionFree R A := by
    refine ⟨fun r hr a₁ a₂ e ↦ hg ?_⟩
    have hr0 : algebraMap R K r ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]
      rintro rfl
      exact not_isRegular_zero hr
    have hu : IsUnit (g (f r)) := by
      rw [← RingHom.comp_apply, hgf, RingHom.comp_apply]
      exact (isUnit_iff_ne_zero.mpr hr0).map h
    have e' : f r * a₁ = f r * a₂ := e
    have e'' := congr_arg g e'
    rw [map_mul, map_mul] at e''
    exact hu.mul_left_cancel e''
  show Module.Flat R A
  infer_instance

/-! ### Kernels and scheme-theoretic images -/

/-- Precomposing with a scheme-theoretically dominant morphism does not change the kernel. -/
lemma ker_comp_of_isSchemeTheoreticallyDominant {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    [IsSchemeTheoreticallyDominant f] (g : Y ⟶ Z) : (f ≫ g).ker = g.ker := by
  rw [Scheme.Hom.ker_comp, f.ker_eq_bot, Scheme.IdealSheafData.map_bot]

/-- The kernel of `g` is contained in the kernel of `f ≫ g`. -/
lemma ker_le_ker_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : g.ker ≤ (f ≫ g).ker := by
  rw [Scheme.Hom.ker_comp, ← Scheme.IdealSheafData.map_bot]
  exact Scheme.IdealSheafData.map_mono g bot_le

/-- The inclusion of the scheme-theoretic image is a closed immersion. -/
instance isClosedImmersion_imageι {X Y : Scheme.{u}} (f : X ⟶ Y) : IsClosedImmersion f.imageι :=
  inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.subschemeι _))

/-- A quasi-compact morphism is scheme-theoretically dominant onto its scheme-theoretic image. -/
instance isSchemeTheoreticallyDominant_toImage {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  rw [isSchemeTheoreticallyDominant_iff]
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens ↦ ⟨f.imageι ⁻¹ᵁ U, U.2.preimage _⟩) ?_ fun U ↦ ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)

section Over

open MonoidalCategory

/-- The unit object of `Over S` is flat over `S`. -/
instance flat_tensorUnit_hom {S : Scheme.{u}} : Flat (𝟙_ (Over S)).hom :=
  inferInstanceAs (Flat (𝟙 S))

/-- The product in `Over S` of two flat `S`-schemes is flat over `S`. -/
instance flat_tensorObj_hom {S : Scheme.{u}} (Y₁ Y₂ : Over S) [Flat Y₁.hom] [Flat Y₂.hom] :
    Flat (Y₁ ⊗ Y₂).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

end Over

/-- The first component of the base change of a morphism of `S`-schemes along `f : S' ⟶ S`. -/
@[reassoc]
lemma over_pullback_map_left_fst {S S' : Scheme.{u}} (f : S' ⟶ S) {Y₁ Y₂ : Over S}
    (g : Y₁ ⟶ Y₂) :
    ((Over.pullback f).map g).left ≫ pullback.fst Y₂.hom f = pullback.fst Y₁.hom f ≫ g.left :=
  pullback.lift_fst _ _ _

/-- The second component of the base change of a morphism of `S`-schemes along `f : S' ⟶ S`. -/
@[reassoc]
lemma over_pullback_map_left_snd {S S' : Scheme.{u}} (f : S' ⟶ S) {Y₁ Y₂ : Over S}
    (g : Y₁ ⟶ Y₂) :
    ((Over.pullback f).map g).left ≫ pullback.snd Y₂.hom f = pullback.snd Y₁.hom f :=
  pullback.lift_snd _ _ _

/-! ### The generic point of a domain -/

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]

local notation "ιK" => Spec.map (CommRingCat.ofHom (algebraMap R K))

/-- `Spec K ⟶ Spec R` is flat for the fraction field `K` of `R`. -/
instance flat_specMap_algebraMap [IsFractionRing R K] : Flat ιK := by
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors R))

/-- `Spec K ⟶ Spec R` is a preimmersion for the fraction field `K` of `R`. -/
instance isPreimmersion_specMap_algebraMap [IsFractionRing R K] : IsPreimmersion ιK :=
  IsPreimmersion.of_isLocalization (nonZeroDivisors R)

/-- `Spec K ⟶ Spec R` is dominant for the fraction field `K` of `R`. -/
instance isDominant_specMap_algebraMap [IsFractionRing R K] : IsDominant ιK := by
  rw [isDominant_iff]
  exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (f := algebraMap R K)).mpr
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)]; exact bot_le)

/-- `Spec K ⟶ Spec R` is scheme-theoretically dominant for the fraction field `K` of a domain
`R`. -/
instance isSchemeTheoreticallyDominant_specMap_algebraMap [IsDomain R] [IsFractionRing R K] :
    IsSchemeTheoreticallyDominant ιK :=
  IsSchemeTheoreticallyDominant.of_isDominant _

/-! ### The schematic closure -/

variable {X : Over (Spec (.of R))} {Z : Over (Spec (.of K))}

/-- The schematic closure in `X` of a `K`-scheme `Z` mapping to the generic fibre `X_K`: the
scheme-theoretic image of `Z ⟶ X_K ⟶ X`, as a scheme over `R`. -/
def schematicClosure (j : Z ⟶ (Over.pullback ιK).obj X) : Over (Spec (.of R)) :=
  Over.mk ((j.left ≫ pullback.fst X.hom ιK).imageι ≫ X.hom)

/-- The inclusion of the schematic closure into `X`. -/
def schematicClosureι (j : Z ⟶ (Over.pullback ιK).obj X) : schematicClosure j ⟶ X :=
  Over.homMk (j.left ≫ pullback.fst X.hom ιK).imageι

/-- The morphism from `Z` onto its schematic closure. -/
def toSchematicClosure (j : Z ⟶ (Over.pullback ιK).obj X) :
    Z.left ⟶ (schematicClosure j).left :=
  (j.left ≫ pullback.fst X.hom ιK).toImage

/-- The inclusion of the schematic closure is a closed immersion. -/
instance isClosedImmersion_schematicClosureι (j : Z ⟶ (Over.pullback ιK).obj X) :
    IsClosedImmersion (schematicClosureι j).left :=
  inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.subschemeι _))

/-- The inclusion of the schematic closure is a monomorphism. -/
instance mono_schematicClosureι (j : Z ⟶ (Over.pullback ιK).obj X) : Mono (schematicClosureι j) :=
  Over.mono_of_mono_left _

/-- The ideal sheaf of the schematic closure is the kernel of `Z ⟶ X_K ⟶ X`. -/
lemma ker_schematicClosureι (j : Z ⟶ (Over.pullback ιK).obj X) :
    (schematicClosureι j).left.ker = (j.left ≫ pullback.fst X.hom ιK).ker :=
  Scheme.IdealSheafData.ker_subschemeι _

/-- `Z ⟶ X_K ⟶ X` factors through the schematic closure. -/
@[reassoc (attr := simp)]
lemma toSchematicClosure_comp (j : Z ⟶ (Over.pullback ιK).obj X) :
    toSchematicClosure j ≫ (schematicClosureι j).left = j.left ≫ pullback.fst X.hom ιK :=
  Scheme.Hom.toImage_imageι _

/-- The morphism from `Z` onto its schematic closure lies over `Spec K ⟶ Spec R`. -/
@[reassoc (attr := simp)]
lemma toSchematicClosure_comp_hom (j : Z ⟶ (Over.pullback ιK).obj X) :
    toSchematicClosure j ≫ (schematicClosure j).hom = Z.hom ≫ ιK := by
  rw [← Over.w (schematicClosureι j), toSchematicClosure_comp_assoc, pullback.condition,
    ← Category.assoc]
  congr 1
  simpa using Over.w j

/-- The morphism from `Z` onto its schematic closure is quasi-compact if `j` is. -/
instance quasiCompact_toSchematicClosure (j : Z ⟶ (Over.pullback ιK).obj X)
    [QuasiCompact j.left] : QuasiCompact (toSchematicClosure j) :=
  inferInstanceAs (QuasiCompact (j.left ≫ pullback.fst X.hom ιK).toImage)

/-- `Z` is scheme-theoretically dense in its schematic closure if `j` is quasi-compact. -/
instance isSchemeTheoreticallyDominant_toSchematicClosure (j : Z ⟶ (Over.pullback ιK).obj X)
    [QuasiCompact j.left] : IsSchemeTheoreticallyDominant (toSchematicClosure j) :=
  inferInstanceAs (IsSchemeTheoreticallyDominant (j.left ≫ pullback.fst X.hom ιK).toImage)

/-- The morphism from `Z` onto its schematic closure is affine if `j` is a closed immersion. -/
instance isAffineHom_toSchematicClosure (j : Z ⟶ (Over.pullback ιK).obj X)
    [IsClosedImmersion j.left] : IsAffineHom (toSchematicClosure j) := by
  have : IsAffineHom (pullback.fst X.hom ιK) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.hom ιK).flip inferInstance
  have : IsAffineHom (toSchematicClosure j ≫ (schematicClosureι j).left) := by
    rw [toSchematicClosure_comp]
    infer_instance
  exact IsAffineHom.of_comp _ (schematicClosureι j).left

/-- The schematic closure in a proper `R`-scheme is proper over `R`. -/
instance isProper_schematicClosure_hom (j : Z ⟶ (Over.pullback ιK).obj X) [IsProper X.hom] :
    IsProper (schematicClosure j).hom := by
  rw [← Over.w (schematicClosureι j)]
  infer_instance

/-! ### The universal property for flat schemes -/

/-- If `a : T ⟶ X` is a morphism from a flat `R`-scheme whose generic fibre factors through `j`,
the ideal sheaf of the schematic closure is contained in the kernel of `a`. -/
theorem ker_schematicClosureι_le (j : Z ⟶ (Over.pullback ιK).obj X)
    [IsSchemeTheoreticallyDominant ιK] {T : Over (Spec (.of R))} [Flat T.hom] (a : T ⟶ X)
    (b : (Over.pullback ιK).obj T ⟶ Z) (hb : b ≫ j = (Over.pullback ιK).map a) :
    (schematicClosureι j).left.ker ≤ a.left.ker := by
  have h : pullback.fst T.hom ιK ≫ a.left = b.left ≫ j.left ≫ pullback.fst X.hom ιK := by
    have := congr_arg (fun f ↦ f.left ≫ pullback.fst X.hom ιK) hb
    simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst] at this
    exact this.symm
  rw [ker_schematicClosureι, ← ker_comp_of_isSchemeTheoreticallyDominant (pullback.fst T.hom ιK),
    h]
  exact ker_le_ker_comp _ _

/-- A morphism `a : T ⟶ X` from a flat `R`-scheme whose generic fibre factors through `j` factors
through the schematic closure. -/
def schematicClosureLift (j : Z ⟶ (Over.pullback ιK).obj X) [IsSchemeTheoreticallyDominant ιK]
    {T : Over (Spec (.of R))} [Flat T.hom] (a : T ⟶ X)
    (b : (Over.pullback ιK).obj T ⟶ Z) (hb : b ≫ j = (Over.pullback ιK).map a) :
    T ⟶ schematicClosure j :=
  Over.homMk (IsClosedImmersion.lift _ a.left (ker_schematicClosureι_le j a b hb)) (by
    rw [← Over.w (schematicClosureι j), IsClosedImmersion.lift_fac_assoc, Over.w a])

/-- `schematicClosureLift` lifts `a`. -/
@[reassoc (attr := simp)]
lemma schematicClosureLift_comp (j : Z ⟶ (Over.pullback ιK).obj X)
    [IsSchemeTheoreticallyDominant ιK] {T : Over (Spec (.of R))} [Flat T.hom] (a : T ⟶ X)
    (b : (Over.pullback ιK).obj T ⟶ Z) (hb : b ≫ j = (Over.pullback ιK).map a) :
    schematicClosureLift j a b hb ≫ schematicClosureι j = a := by
  ext1
  exact IsClosedImmersion.lift_fac _ _ _

/-! ### The generic fibre -/

/-- The morphism from `Z` to the generic fibre of its schematic closure. -/
def toGenericFibreSchematicClosure (j : Z ⟶ (Over.pullback ιK).obj X) :
    Z ⟶ (Over.pullback ιK).obj (schematicClosure j) :=
  Over.homMk (pullback.lift (toSchematicClosure j) Z.hom (toSchematicClosure_comp_hom j))
    (pullback.lift_snd _ _ _)

/-- The first component of `toGenericFibreSchematicClosure`. -/
@[reassoc]
lemma toGenericFibreSchematicClosure_left_fst (j : Z ⟶ (Over.pullback ιK).obj X) :
    (toGenericFibreSchematicClosure j).left ≫ pullback.fst (schematicClosure j).hom ιK =
      toSchematicClosure j :=
  pullback.lift_fst _ _ _

/-- The second component of `toGenericFibreSchematicClosure`. -/
@[reassoc]
lemma toGenericFibreSchematicClosure_left_snd (j : Z ⟶ (Over.pullback ιK).obj X) :
    (toGenericFibreSchematicClosure j).left ≫ pullback.snd (schematicClosure j).hom ιK = Z.hom :=
  pullback.lift_snd _ _ _

/-- `j` factors through the generic fibre of the schematic closure. -/
@[reassoc (attr := simp)]
lemma toGenericFibreSchematicClosure_comp (j : Z ⟶ (Over.pullback ιK).obj X) :
    toGenericFibreSchematicClosure j ≫ (Over.pullback ιK).map (schematicClosureι j) = j := by
  ext1
  apply pullback.hom_ext
  · rw [Over.comp_left, Category.assoc, over_pullback_map_left_fst,
      toGenericFibreSchematicClosure_left_fst_assoc, toSchematicClosure_comp]
  · rw [Over.comp_left, Category.assoc, over_pullback_map_left_snd,
      toGenericFibreSchematicClosure_left_snd]
    exact (Over.w j).symm

/-- If `j` is a closed immersion and `Spec K ⟶ Spec R` is a flat monomorphism, the generic fibre of
the schematic closure is `Z`: base change along a flat morphism preserves scheme-theoretic images,
and two closed subschemes with the same ideal sheaf agree. -/
instance isIso_toGenericFibreSchematicClosure (j : Z ⟶ (Over.pullback ιK).obj X)
    [IsClosedImmersion j.left] [Flat ιK] [Mono ιK] : IsIso (toGenericFibreSchematicClosure j) := by
  have h1 : IsPullback (pullback.fst (schematicClosure j).hom ιK)
      ((Over.pullback ιK).map (schematicClosureι j)).left (schematicClosureι j).left
      (pullback.fst X.hom ιK) := by
    refine IsPullback.of_bot ?_ (over_pullback_map_left_fst _ _).symm
      (IsPullback.of_hasPullback X.hom ιK)
    rw [over_pullback_map_left_snd, Over.w (schematicClosureι j)]
    exact IsPullback.of_hasPullback _ _
  have : IsClosedImmersion ((Over.pullback ιK).map (schematicClosureι j)).left :=
    MorphismProperty.of_isPullback h1 inferInstance
  have h2 : IsPullback (𝟙 Z.left) (toGenericFibreSchematicClosure j).left (toSchematicClosure j)
      (pullback.fst (schematicClosure j).hom ιK) := by
    refine IsPullback.of_bot ?_
      (by rw [toGenericFibreSchematicClosure_left_fst, Category.id_comp])
      (IsPullback.of_hasPullback (schematicClosure j).hom ιK)
    rw [toGenericFibreSchematicClosure_left_snd, toSchematicClosure_comp_hom]
    exact IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  have : IsSchemeTheoreticallyDominant (toGenericFibreSchematicClosure j).left :=
    IsSchemeTheoreticallyDominant.of_isPullback h2
  have hcomp : (toGenericFibreSchematicClosure j).left ≫
      ((Over.pullback ιK).map (schematicClosureι j)).left = j.left :=
    congr_arg CommaMorphism.left (toGenericFibreSchematicClosure_comp j)
  have hker : j.left.ker = ((Over.pullback ιK).map (schematicClosureι j)).left.ker := by
    rw [← hcomp, ker_comp_of_isSchemeTheoreticallyDominant]
  have : IsIso ((Over.forget _).map (toGenericFibreSchematicClosure j)) :=
    IsClosedImmersion.isIso_of_ker_eq _ _ _ hcomp hker
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- The generic fibre of the inclusion of the schematic closure is `j`, up to the identification
of `Z` with the generic fibre of the closure. -/
lemma inv_toGenericFibreSchematicClosure_comp [IsFractionRing R K]
    (j : Z ⟶ (Over.pullback ιK).obj X) [IsClosedImmersion j.left] :
    inv (toGenericFibreSchematicClosure j) ≫ j = (Over.pullback ιK).map (schematicClosureι j) := by
  rw [IsIso.inv_comp_eq, toGenericFibreSchematicClosure_comp]

/-! ### Flatness and finiteness -/

/-- The ring map `R → Γ(V)` to the sections of the schematic closure over an open `V`, followed
by the restriction to `Z`, factors through `K`. -/
lemma appLE_comp_app_toSchematicClosure (j : Z ⟶ (Over.pullback ιK).obj X)
    (V : (schematicClosure j).left.Opens) :
    (Scheme.ΓSpecIso (.of R)).inv ≫ (schematicClosure j).hom.appLE ⊤ V le_top ≫
      (toSchematicClosure j).app V = CommRingCat.ofHom (algebraMap R K) ≫
      (Scheme.ΓSpecIso (.of K)).inv ≫ Z.hom.appLE ⊤ (toSchematicClosure j ⁻¹ᵁ V) le_top := by
  set W := toSchematicClosure j ⁻¹ᵁ V
  have e1 : (schematicClosure j).hom.appLE ⊤ V le_top ≫ (toSchematicClosure j).app V =
      (toSchematicClosure j ≫ (schematicClosure j).hom).appLE ⊤ W le_top := by
    rw [Scheme.Hom.app_eq_appLE]
    exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have e2 : (toSchematicClosure j ≫ (schematicClosure j).hom).appLE ⊤ W le_top =
      (Z.hom ≫ ιK).appLE ⊤ W le_top :=
    congrArg (fun g : Z.left ⟶ Spec (.of R) ↦ g.appLE ⊤ W le_top) (toSchematicClosure_comp_hom j)
  have e3 : (Z.hom ≫ ιK).appLE ⊤ W le_top = Scheme.Hom.appTop ιK ≫ Z.hom.appLE ⊤ W le_top :=
    Scheme.Hom.comp_appLE _ _ _ _ _
  rw [e1, e2, e3, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

/-- The schematic closure is flat over the Dedekind domain `R`: its sections inject into sections
of `Z`, which are `K`-vector spaces, so they are torsion-free. -/
instance flat_schematicClosure_hom [IsDedekindDomain R] [IsFractionRing R K]
    (j : Z ⟶ (Over.pullback ιK).obj X) [QuasiCompact j.left] :
    Flat (schematicClosure j).hom := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat)
    (fun V : (schematicClosure j).left.affineOpens ↦ V) (iSup_affineOpens_eq_top _) fun V ↦ ?_
  rw [← RingHom.Flat.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of R)).inv]
  exact ringHom_flat_of_injective_comp (K := K) _ ((toSchematicClosure j).app V).hom
    ((toSchematicClosure j).app_injective V) _
    (congr_arg CommRingCat.Hom.hom (appLE_comp_app_toSchematicClosure j V))

/-- If `Z` is locally quasi-finite over `K` and `j` is a closed immersion, the schematic closure is
locally quasi-finite over `R`: over an affine open, its sections embed into the sections of an
affine open of `Z`, a finite-dimensional `K`-vector space, so `quasiFinite_of_injective_linearMap`
applies. -/
theorem locallyQuasiFinite_schematicClosure_hom [IsDedekindDomain R] [IsFractionRing R K]
    (j : Z ⟶ (Over.pullback ιK).obj X) [IsClosedImmersion j.left] [LocallyQuasiFinite Z.hom] :
    LocallyQuasiFinite (schematicClosure j).hom := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @LocallyQuasiFinite)
    (fun V : (schematicClosure j).left.affineOpens ↦ V) (iSup_affineOpens_eq_top _) fun V ↦ ?_
  rw [← RingHom.QuasiFinite.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of R)).inv]
  set W := toSchematicClosure j ⁻¹ᵁ (V : (schematicClosure j).left.Opens)
  have hW : IsAffineOpen W := V.2.preimage (toSchematicClosure j)
  have hq : ((Scheme.ΓSpecIso (.of K)).inv ≫ Z.hom.appLE ⊤ W le_top).hom.QuasiFinite :=
    (HasRingHomProperty.appLE (P := @LocallyQuasiFinite) Z.hom ‹_› ⟨⊤, isAffineOpen_top _⟩
      ⟨W, hW⟩ le_top).comp (.of_finite (.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2))
  have hh : ((Scheme.ΓSpecIso (.of K)).inv ≫ Z.hom.appLE ⊤ W le_top).hom.Finite := by
    algebraize [((Scheme.ΓSpecIso (.of K)).inv ≫ Z.hom.appLE ⊤ W le_top).hom]
    exact Module.Finite.of_quasiFinite
  exact ringHom_quasiFinite_of_injective_comp (K := K) _ ((toSchematicClosure j).app V).hom
    ((toSchematicClosure j).app_injective V) _ hh
    (congr_arg CommRingCat.Hom.hom (appLE_comp_app_toSchematicClosure j V))

/-- If `X` is proper over the Dedekind domain `R`, `Z` is finite over `K` and `j` is a closed
immersion, the schematic closure is finite over `R`: it is proper and locally quasi-finite. -/
theorem isFinite_schematicClosure_hom [IsDedekindDomain R] [IsFractionRing R K]
    (j : Z ⟶ (Over.pullback ιK).obj X) [IsClosedImmersion j.left] [IsProper X.hom]
    [IsFinite Z.hom] : IsFinite (schematicClosure j).hom := by
  have := locallyQuasiFinite_schematicClosure_hom j
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-! ### The group structure -/

section Group

open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj Obj

variable [IsDedekindDomain R] [IsFractionRing R K] [GrpObj X] [GrpObj Z]

/-- The unit section of `X` factors through the schematic closure of a subgroup. -/
def schematicClosureOne (j : Z ⟶ (Over.pullback ιK).obj X) [IsMonHom j]
    [IsClosedImmersion j.left] : 𝟙_ (Over (Spec (.of R))) ⟶ schematicClosure j :=
  schematicClosureLift j 1 1 (by rw [MonObj.one_comp, Functor.map_one])

/-- The multiplication of `X` restricted to the schematic closure of a subgroup. -/
def schematicClosureMul (j : Z ⟶ (Over.pullback ιK).obj X) [IsMonHom j]
    [IsClosedImmersion j.left] :
    schematicClosure j ⊗ schematicClosure j ⟶ schematicClosure j :=
  schematicClosureLift j ((fst _ _ ≫ schematicClosureι j) * (snd _ _ ≫ schematicClosureι j))
    (((Over.pullback ιK).map (fst _ _) ≫ inv (toGenericFibreSchematicClosure j)) *
      ((Over.pullback ιK).map (snd _ _) ≫ inv (toGenericFibreSchematicClosure j))) (by
      rw [MonObj.mul_comp, Category.assoc, Category.assoc, inv_toGenericFibreSchematicClosure_comp,
        ← Functor.map_comp, ← Functor.map_comp, Functor.map_mul])

/-- The inverse of `X` restricted to the schematic closure of a subgroup. -/
def schematicClosureInv (j : Z ⟶ (Over.pullback ιK).obj X) [IsMonHom j]
    [IsClosedImmersion j.left] : schematicClosure j ⟶ schematicClosure j :=
  schematicClosureLift j (schematicClosureι j)⁻¹ (inv (toGenericFibreSchematicClosure j))⁻¹ (by
    rw [GrpObj.inv_comp, inv_toGenericFibreSchematicClosure_comp, Functor.map_inv'])

/-- The schematic closure of a closed subgroup `Z` of the generic fibre of a group scheme `X` over
a Dedekind domain is a group scheme. -/
instance grpObjSchematicClosure (j : Z ⟶ (Over.pullback ιK).obj X) [IsMonHom j]
    [IsClosedImmersion j.left] : GrpObj (schematicClosure j) :=
  OAI.AlgebraicGeometry.Albanese.Construction.GroupLifts.groupOfMono (schematicClosureι j)
    (schematicClosureOne j) (schematicClosureMul j) (schematicClosureInv j)
    (schematicClosureLift_comp ..) (schematicClosureLift_comp ..) (schematicClosureLift_comp ..)

/-- The inclusion of the schematic closure of a subgroup is a homomorphism of group schemes. -/
instance isMonHom_schematicClosureι (j : Z ⟶ (Over.pullback ιK).obj X) [IsMonHom j]
    [IsClosedImmersion j.left] : IsMonHom (schematicClosureι j) :=
  OAI.AlgebraicGeometry.Albanese.Construction.GroupLifts.groupOfMono_isMonHom _ _ _ _
    (schematicClosureLift_comp ..) (schematicClosureLift_comp ..) (schematicClosureLift_comp ..)

end Group

end SectionConjecture.Standard
