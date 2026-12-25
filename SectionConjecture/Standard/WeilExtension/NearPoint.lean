import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.RingTheory.Ideal.UFD
import OAI.AlgebraicGeometry.Divisors.LineBundles.StalkLocalization
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import SectionConjecture.Standard.WeilExtension.Hartogs
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Extending a map at a regular point

Bosch–Lütkebohmert–Raynaud, *Néron Models*, §4.4, Lemma 2, in the regular local case.
It suffices for the map to land in the chosen affine chart at the generalizations
of codimension at most one. After extending on the local scheme we spread the map
to a neighbourhood and check agreement by separatedness.
-/

noncomputable section

namespace SectionConjecture.WeilExtension

universe u

open AlgebraicGeometry CategoryTheory

/-- A morphism over the base from a stalk spectrum spreads to an open neighbourhood
on which the stalk spectrum has dense image. -/
theorem exists_spread_dominant {X Y S : Scheme.{u}} [IsLocallyNoetherian X]
    (s : X ⟶ S) (r : Y ⟶ S) [LocallyOfFiniteType r] (x : X)
    (φ : Spec (X.presheaf.stalk x) ⟶ Y) (e : φ ≫ r = X.fromSpecStalk x ≫ s) :
    ∃ (V : X.Opens) (hx : x ∈ V) (f : V.toScheme ⟶ Y),
      IsDominant (V.fromSpecStalkOfMem x hx) ∧
      φ = V.fromSpecStalkOfMem x hx ≫ f ∧ f ≫ r = V.ι ≫ s := by
  obtain ⟨U, hxU, g, hg, hgOver⟩ := spread_out_of_isGermInjective' s r φ e
  obtain ⟨V, hxV, hV, hVU, hGerm⟩ := X.exists_le_and_germ_injective x U hxU
  have : IsIso V.toSpecΓ := by
    rw [← hV.isoSpec_hom]
    infer_instance
  have : IsDominant (V.fromSpecStalkOfMem x hxV ≫ V.toSpecΓ) := by
    rw [V.fromSpecStalkOfMem_toSpecΓ, isDominant_iff]
    change DenseRange (PrimeSpectrum.comap (X.presheaf.germ V x hxV).hom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp hGerm]
    exact bot_le
  have hRes : V.fromSpecStalkOfMem x hxV ≫ X.homOfLE hVU = U.fromSpecStalkOfMem x hxU := by
    rw [← cancel_mono U.ι]
    simp
  refine ⟨V, hxV, X.homOfLE hVU ≫ g,
    IsDominant.of_comp_of_isOpenImmersion _ V.toSpecΓ, ?_, ?_⟩
  · rw [← Category.assoc, hRes, hg]
  · rw [Category.assoc, hgOver, X.homOfLE_ι_assoc]

open OAI.AlgebraicGeometry.Divisors.LineBundles.StalkLocalization.BundleCycles

/-- Along a morphism with locally Noetherian source, a point specializing to the image
and of codimension at most one in a regular local target lifts to a point of codimension
at most one whose image is a specialization of the given point. -/
theorem exists_specialization_along {X Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (i : Z ⟶ X) (z : Z) [IsRegularLocalRing (X.presheaf.stalk (i z))]
    {y : X} (hy : y ⤳ i z) (hc : Order.coheight y ≤ 1) :
    ∃ t : Z, t ⤳ z ∧ Order.coheight t ≤ 1 ∧ y ⤳ i t := by
  have hy' : y ∈ Set.range (X.fromSpecStalk (i z)) := by
    rwa [Scheme.range_fromSpecStalk]
  obtain ⟨P, rfl⟩ := hy'
  have : IsDomain (X.presheaf.stalk (i z)) := IsRegularLocalRing.isDomain _
  have : UniqueFactorizationMonoid (X.presheaf.stalk (i z)) :=
    IsRegularLocalRing.uniqueFactorizationMonoid _
  have : P.asIdeal.IsPrime := P.isPrime
  have hPheight : P.asIdeal.height ≤ 1 :=
    (fromSpecStalk_height_eq_coheight X (i z) P).trans_le hc
  have hP : P.asIdeal.IsPrincipal := by
    by_cases h : P.asIdeal = ⊥
    · rw [h]
      infer_instance
    · have hpos : 1 ≤ P.asIdeal.height := Order.one_le_iff_ne_zero.mpr
        fun hzero => h (Ideal.height_eq_zero_iff_eq_bot.mp hzero)
      exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (le_antisymm hPheight hpos)
  let f := (i.stalkMap z).hom
  have : IsLocalHom f := inferInstanceAs (IsLocalHom (i.stalkMap z).hom)
  let I := P.asIdeal.map f
  have hI : I ≤ IsLocalRing.maximalIdeal (Z.presheaf.stalk z) := by
    change P.asIdeal.map f ≤ _
    rw [Ideal.map_le_iff_le_comap, IsLocalRing.maximalIdeal_comap f]
    exact IsLocalRing.le_maximalIdeal P.isPrime.ne_top
  have : I.IsPrincipal := hP.map_ringHom f
  obtain ⟨Q, hQ, _⟩ := Ideal.exists_minimalPrimes_le hI
  let q : Spec (Z.presheaf.stalk z) := ⟨Q, hQ.isPrime⟩
  have hQheight : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I Q hQ
  have hle : P.asIdeal ≤ (PrimeSpectrum.comap f q).asIdeal := by
    change P.asIdeal ≤ Q.comap f
    exact Ideal.map_le_iff_le_comap.mp hQ.le
  have himage : X.fromSpecStalk (i z) (PrimeSpectrum.comap f q) = i (Z.fromSpecStalk z q) :=
    congrArg (fun g : Spec (Z.presheaf.stalk z) ⟶ X => g q)
      (Scheme.SpecMap_stalkMap_fromSpecStalk (f := i) (x := z))
  refine ⟨Z.fromSpecStalk z q, (Scheme.range_fromSpecStalk (X := Z) (x := z)).subset
    ⟨q, rfl⟩, (fromSpecStalk_height_eq_coheight Z z q).symm.trans_le hQheight, ?_⟩
  rw [← himage]
  exact ((PrimeSpectrum.le_iff_specializes ⟨P.asIdeal, P.isPrime⟩
    (PrimeSpectrum.comap f q)).mp hle).map (X.fromSpecStalk (i z)).continuous

/-- Every stalk of a smooth scheme over a discrete valuation ring is regular. -/
theorem regular_stalk_dvr {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) [Smooth p] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  have : IsRegularRing (CommRingCat.of R) := inferInstanceAs (IsRegularRing R)
  exact TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth p x

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- An open containing all height-one primes and the generic point has the same
functions as the whole spectrum of a Noetherian factorial domain. -/
theorem restriction_bijective (R : CommRingCat.{u}) [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] (U : (Spec R).Opens)
    (hU : ∀ p : Spec R, p.asIdeal.height ≤ 1 → p ∈ U) :
    Function.Bijective (restriction R U).hom := by
  have : Nonempty U := ⟨⟨⟨⊥, inferInstance⟩, hU _ (by
    change (⊥ : Ideal R).height ≤ 1
    rw [Ideal.height_bot]
    exact zero_le_one)⟩⟩
  have hi := restriction_injective R U inferInstance
  refine ⟨hi, fun s => mem_range_of_regular_in_codimension_one _ hi s ?_⟩
  intro p hp h
  exact sections_basic_fraction R U ⟨p, hp⟩ (hU _ h) s

/-- Extension into a separated target near a regular point where all generalizations
of codimension at most one already map to one affine open. -/
theorem exists_extension_in_chart {S X Y G : Scheme.{u}} [S.IsSeparated]
    [IsLocallyNoetherian X] [IsReduced X] (p : X ⟶ S) (r : G ⟶ S)
    [LocallyOfFiniteType r] [IsSeparated r] (i : Y ⟶ X) [IsOpenImmersion i]
    (v : Y ⟶ G) (hv : v ≫ r = i ≫ p) (x : X)
    [IsRegularLocalRing (X.presheaf.stalk x)] (H : G.Opens) (hH : IsAffineOpen H)
    (h : ∀ y : X, y ⤳ x → Order.coheight y ≤ 1 → ∃ t : Y, i t = y ∧ v t ∈ H) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ f : V.toScheme ⟶ G, f ≫ r = V.ι ≫ p ∧
      pullback.fst V.ι i ≫ f = pullback.snd V.ι i ≫ v := by
  let A := X.presheaf.stalk x
  have : IsDomain A := IsRegularLocalRing.isDomain _
  have : UniqueFactorizationMonoid A := IsRegularLocalRing.uniqueFactorizationMonoid _
  let j := X.fromSpecStalk x
  let W := v ⁻¹ᵁ H
  let U := j ⁻¹ᵁ (W.ι ≫ i).opensRange
  have hU (P : Spec A) (hP : P.asIdeal.height ≤ 1) : P ∈ U := by
    have hs : j P ⤳ x := by
      change j P ∈ {y : X | y ⤳ x}
      rw [← Scheme.range_fromSpecStalk]
      exact ⟨P, rfl⟩
    obtain ⟨t, ht, htH⟩ := h (j P) hs ((fromSpecStalk_height_eq_coheight X x P) ▸ hP)
    exact ⟨⟨t, htH⟩, ht⟩
  let a := IsOpenImmersion.lift (W.ι ≫ i) (U.ι ≫ j) (by
    rintro _ ⟨u, rfl⟩
    exact u.property)
  let b := IsOpenImmersion.lift H.ι (W.ι ≫ v) (by
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨_, w.property⟩, rfl⟩)
  let t := a ≫ W.ι
  have ht : t ≫ i = U.ι ≫ j := by
    rw [show t = a ≫ W.ι from rfl, Category.assoc]
    exact IsOpenImmersion.lift_fac _ _ _
  have : IsAffine H.toScheme := hH
  obtain ⟨g, hg⟩ := affine_extension_of_bijective A U (restriction_bijective A U hU) (a ≫ b)
  have he : U.ι ≫ g ≫ H.ι = t ≫ v := by
    rw [← Category.assoc, hg, Category.assoc, show b ≫ H.ι = W.ι ≫ v from
      IsOpenImmersion.lift_fac _ _ _, ← Category.assoc]
  have hu : (U : Set (Spec A)).Nonempty :=
    ⟨⟨⊥, inferInstance⟩, hU _ (by change (⊥ : Ideal A).height ≤ 1; simp)⟩
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense hu)
  have hb : (g ≫ H.ι) ≫ r = X.fromSpecStalk x ≫ p := by
    apply ext_of_isDominant U.ι
    rw [← Category.assoc, he, Category.assoc, hv, ← Category.assoc, ht, Category.assoc]
  obtain ⟨V, hx, f, hd, hf, hfr⟩ := exists_spread_dominant p r x (g ≫ H.ι) hb
  refine ⟨V, hx, f, hfr, ?_⟩
  let w := pullback.lift (U.ι ≫ V.fromSpecStalkOfMem x hx) t
    (show (U.ι ≫ V.fromSpecStalkOfMem x hx) ≫ V.ι = t ≫ i by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, ht])
  have : IsDominant (w ≫ pullback.fst V.ι i) := by
    dsimp only [w]
    rw [pullback.lift_fst]
    infer_instance
  have : IsDominant w := IsDominant.of_comp_of_isOpenImmersion w (pullback.fst V.ι i)
  have : IsReduced (pullback V.ι i) := isReduced_of_isOpenImmersion (pullback.fst V.ι i)
  refine ext_of_isDominant_of_isSeparated r ?_ w ?_
  · rw [Category.assoc, Category.assoc, hfr, hv, pullback.condition_assoc]
  · dsimp only [w]
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc, ← hf]
    exact he

end SectionConjecture.WeilExtension
