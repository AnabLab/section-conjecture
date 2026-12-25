import OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Reconstruct
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
import OAI.NumberTheory.Transcendence.Geo.Smooth.RegularSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.DedekindDomain.PID

/-!
# Line bundles on a smooth scheme over a discrete valuation ring

Let `f : Z → Spec R` be smooth with connected geometric fibres over a discrete valuation ring `R`.

* `isIntegral_of_smooth_dvr`, `isRegularLocalRing_stalk`: `Z` is integral, with regular stalks.
* `exists_specialPoint`: the special fibre has a generic point.
* `eq_of_coheight`: it is the only point of codimension one in the special fibre.
* `exists_pow_isomorphic_one`: a line bundle on `Z` that is trivial on the generic fibre is
  torsion. (It is even trivial, but this is all that is needed.)
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open IsLocalRing (closedPoint)

namespace SectionConjecture.Standard.GoodReductionDescent

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {Z : Scheme.{0}} (f : Z ⟶ Spec (.of R)) [Smooth f]

include f in
/-- A smooth scheme over a discrete valuation ring is regular. -/
theorem isRegularLocalRing_stalk (x : Z) : IsRegularLocalRing (Z.Os x) := by
  have hp : (f x).asIdeal.IsPrime := (f x).isPrime
  have : IsRegularLocalRing ((Spec (.of R)).Os (f x)) := by
    have : IsRegularLocalRing (Localization.AtPrime (f x).asIdeal) := by
      have : IsDomain (Localization.AtPrime (f x).asIdeal) :=
        IsLocalization.isDomain_localization (f x).asIdeal.primeCompl_le_nonZeroDivisors
      have : IsDedekindDomain (Localization.AtPrime (f x).asIdeal) :=
        IsLocalization.isDedekindDomain R (f x).asIdeal.primeCompl_le_nonZeroDivisors _
      have : IsPrincipalIdealRing (Localization.AtPrime (f x).asIdeal) :=
        IsPrincipalIdealRing.of_finite_maximals (by
          refine (Set.finite_singleton (IsLocalRing.maximalIdeal _)).subset fun I hI ↦ ?_
          exact IsLocalRing.eq_maximalIdeal hI)
      infer_instance
    exact IsRegularLocalRing.of_ringEquiv (Sp.osEquiv (f x)).symm
  exact (f.smoothAt x).regular

include f in
/-- A connected smooth scheme over a discrete valuation ring is integral. -/
theorem isIntegral_of_smooth_dvr [ConnectedSpace Z] : IsIntegral Z := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact Scheme.isIntegral_of_domain fun x ↦
    have := isRegularLocalRing_stalk f x
    IsRegularLocalRing.isDomain _

/-- The generic point of the special fibre. -/
theorem exists_specialPoint [GeometricallyConnected f] :
    ∃ η : Z, f η = closedPoint R ∧ ∀ x, f x = closedPoint R → η ⤳ x := by
  let i := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have hir (x) : i x = closedPoint R := by
    have : x = closedPoint (IsLocalRing.ResidueField R) := Subsingleton.elim _ _
    rw [this]
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
  have : ConnectedSpace ↥(pullback f i) := inferInstance
  have : IsIntegral (pullback f i) := Scheme.Hom.isIntegral_of_smooth (pullback.snd f i)
  refine ⟨pullback.fst f i (genericPoint _), ?_, fun x hx ↦ ?_⟩
  · rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact hir _
  · obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f i) x
      (closedPoint _) (hx.trans (hir _).symm)
    rw [← hy]
    exact (genericPoint_specializes y).map (pullback.fst f i).continuous

/-- The generic point does not lie in the special fibre. -/
theorem apply_genericPoint_ne [IsIntegral Z] : f (genericPoint Z) ≠ closedPoint R := by
  intro hη
  obtain ⟨z, hz, hz'⟩ := Flat.generalizingMap f (a := genericPoint Z) (b := (⊥ : PrimeSpectrum R))
    (by
      change (⊥ : PrimeSpectrum R) ⤳ f (genericPoint Z)
      exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le)
  have h4 : z = genericPoint Z := (Specializes.antisymm hz (genericPoint_specializes z)).eq
  have h3 : IsLocalRing.closedPoint R = (⊥ : PrimeSpectrum R) := hη.symm.trans (h4 ▸ hz')
  exact IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal h3)

variable {f} in
/-- The generic point of the special fibre is its only point of codimension one in `Z`. -/
theorem eq_of_coheight [IsIntegral Z] {η : Z} (hη : f η = closedPoint R)
    (h : ∀ x, f x = closedPoint R → η ⤳ x) {x : Z} (hx : f x = closedPoint R)
    (hc : Order.coheight x = 1) : x = η := by
  by_contra hne
  have lt : x < η := lt_of_le_not_ge (h x hx) fun w ↦ hne ((h x hx).antisymm w).eq.symm
  have h1 := Order.coheight_add_one_le lt
  rw [hc] at h1
  have h0 : Order.coheight η = 0 := by
    by_contra h0
    have := (Order.one_le_iff_ne_zero (α := ℕ∞)).mpr h0
    exact absurd ((add_le_add_left this 1).trans h1) (by decide)
  have h2 : η = genericPoint Z := ((genericPoint_specializes η).antisymm
    (Order.coheight_eq_zero.mp h0 (genericPoint_specializes η))).eq.symm
  exact apply_genericPoint_ne f (h2 ▸ hη)

omit [Smooth f] in
/-- The pullback of a nonzero element of the maximal ideal is a unit exactly on the generic
fibre. -/
theorem isUnit_spCoord_iff {ϖ : R} (hϖ0 : ϖ ≠ 0) (hϖ : ¬IsUnit ϖ) (x : Z) :
    IsUnit (f.spCoord ϖ x) ↔ f x ≠ closedPoint R := by
  rw [Scheme.Hom.spCoord_def, Scheme.Hom.isUnit_rawMap, Sp.raw_unit_iff, not_iff_not]
  constructor
  · intro h
    have h0 : (f x).asIdeal ≠ ⊥ := fun h0 ↦ hϖ0 (by rwa [h0] at h)
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal ((f x).isPrime.isMaximal h0))
  · intro h
    rw [h]
    exact (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ

open LineBundle Scheme in
/-- **A line bundle that is trivial on the generic fibre is torsion.** The generic fibre is given
as an open immersion `j` whose image is the complement of the special fibre. -/
theorem exists_pow_isomorphic_one [GeometricallyConnected f] [IsIntegral Z] [CompactSpace Z]
    [QuasiSeparatedSpace Z] {Y : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j]
    (hj : ∀ x, x ∈ Set.range j ↔ f x ≠ closedPoint R) {P : Z.Line}
    (hP : (j.lineMap P).Isomorphic 1) : ∃ d : ℕ, 0 < d ∧ (P ^ d).Isomorphic 1 := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : AlgebraicGeometry.IsNoetherian Z := {}
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨η, hη, hηg⟩ := exists_specialPoint f
  have hreg := isRegularLocalRing_stalk f
  let r : Z.Raw := f.spCoord ϖ
  have hr : (1 : Z.Line).Reg r := fun x ↦ (f.regAt_spCoord ϖ x).line
  have hru (x) : IsUnit (r x) ↔ f x ≠ closedPoint R :=
    isUnit_spCoord_iff f hϖ.ne_zero hϖ.not_isUnit x
  -- a section of `P` which is a unit exactly on the generic fibre
  obtain ⟨u, hu⟩ := isomorphic_iff.mp hP.symm
  rw [mul_one] at hu
  obtain ⟨t, ht, htu⟩ := exists_of_reg_pull j (hu ▸ Y.reg_principalLine u)
  have hrange : (Set.range j) = Z.unitOpen r := by
    ext x
    rw [hj, ← hru]
    exact hr.mem_unitOpen.symm
  rw [hrange] at ht
  obtain ⟨n, s, hs, -, hsu⟩ := (hr.eventually_extend ht).exists
  rw [one_pow, one_mul] at hs
  have hsunit (x) (hx : f x ≠ closedPoint R) : IsUnit (s x) := by
    have h1 : x ∈ Z.unitOpen r := hr.mem_unitOpen.mpr ((hru x).mpr hx)
    refine hs.mem_unitOpen.mp ?_
    rw [hsu]
    refine ⟨h1, (ht h1).mem_unitOpen.mpr ?_⟩
    obtain ⟨y, rfl⟩ := (hj x).mpr hx
    rw [← j.isUnit_rawMap, htu]
    exact Pi.isUnit_iff.mp u.isUnit y
  have hgen := apply_genericPoint_ne f
  have hr0 : Z.genericValue r ≠ 0 := ((hru _).mpr hgen).ne_zero
  have hs0 : Z.genericValue s ≠ 0 := (hsunit _ hgen).ne_zero
  have hrne : r ≠ 0 := fun h ↦ hr0 (by rw [h, map_zero])
  have hsne : s ≠ 0 := fun h ↦ hs0 (by rw [h, map_zero])
  -- the divisors of `r` and `s` are multiples of the special fibre
  have hdiv {L : Z.Line} {v : Z.Raw} (hv : L.Reg v) (hv0 : v ≠ 0)
      (hvu : ∀ x, f x ≠ closedPoint R → IsUnit (v x)) (p : Z.PrimeDiv) (hp : (p : Z) ≠ η) :
      L.divisor (Z.genericValue v) p = 0 := by
    have hpu := hvu p fun h ↦ hp (eq_of_coheight hη hηg h p.2)
    rw [hv.divisor_apply hv0, Ring.ord_of_isUnit hpu]
    rfl
  have hnor (x : Z) : IsIntegrallyClosed (Z.Os x) := by
    have := hreg x
    have := IsRegularLocalRing.uniqueFactorizationMonoid (Z.Os x)
    infer_instance
  by_cases hc : Order.coheight η = 1
  · let p : Z.PrimeDiv := ⟨η, hc⟩
    let d := (Ring.ord (Z.Os η) (r η)).toNat
    let e := (Ring.ord (Z.Os η) (s η)).toNat
    have hdr : (1 : Z.Line).divisor (Z.genericValue r) = Finsupp.single p (d : ℤ) := by
      ext q
      by_cases hq : q = p
      · subst hq
        rw [hr.divisor_apply hrne, Finsupp.single_eq_same]
      · rw [hdiv hr hrne (fun x hx ↦ (hru x).mpr hx) q fun h ↦ hq (Subtype.ext h),
          Finsupp.single_eq_of_ne hq]
    have hds : P.divisor (Z.genericValue s) = Finsupp.single p (e : ℤ) := by
      ext q
      by_cases hq : q = p
      · subst hq
        rw [hs.divisor_apply hsne, Finsupp.single_eq_same]
      · rw [hdiv hs hsne hsunit q fun h ↦ hq (Subtype.ext h), Finsupp.single_eq_of_ne hq]
    have hd : 0 < d := by
      refine Nat.pos_of_ne_zero fun h ↦ ?_
      have hd1 : Ring.KrullDimLE 1 (Z.presheaf.stalk η) := krullDimLE_of_coheight_le hc.le
      have : IsNoetherianRing (Z.presheaf.stalk η) := inferInstance
      have hr1 : r η ≠ 0 := (hr.genericValue_ne_zero_iff η).mp hr0
      let a : Z.presheaf.stalk η := r η
      have ha : a ∈ nonZeroDivisors (Z.presheaf.stalk η) := mem_nonZeroDivisors_of_ne_zero hr1
      have h1 : Ring.ord (Z.presheaf.stalk η) a ≠ ⊤ := (Ring.ord_lt_top ha).ne
      have h2 : Module.length (Z.Os η) (Z.Os η ⧸ Ideal.span {r η}) = 0 :=
        (ENat.toNat_eq_zero.mp h).resolve_right h1
      rw [Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff,
        Ideal.span_singleton_eq_top] at h2
      exact (hru η).mp h2 hη
    have hpow {L : Z.Line} {m : Z.functionField} (hm : m ≠ 0) (n : ℕ) :
        (L ^ n).divisor (m ^ n) = n • L.divisor m := by
      induction n with
      | zero => simpa using divisor_one (X := Z)
      | succ n ih => rw [pow_succ, pow_succ, divisor_mul (pow_ne_zero _ hm) hm, ih, succ_nsmul]
    refine ⟨d, hd, isomorphic_of_divisor hnor (pow_ne_zero d hs0) (pow_ne_zero e hr0) ?_⟩
    have h1 := hpow (L := 1) hr0 e
    rw [one_pow] at h1
    rw [h1, hpow hs0, hdr, hds, Finsupp.smul_single, Finsupp.smul_single]
    congr 1
    simp [mul_comm]
  · refine ⟨1, one_pos, isomorphic_of_divisor hnor (m := Z.genericValue s ^ 1)
      (pow_ne_zero _ hs0) one_ne_zero ?_⟩
    rw [pow_one, pow_one, divisor_one]
    ext q
    exact hdiv hs hsne hsunit q fun h ↦ hc (h ▸ q.2)

end SectionConjecture.Standard.GoodReductionDescent
