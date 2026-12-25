import SectionConjecture.Standard.AlgTrivialDegree
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import TauCeti.RingTheory.KrullDimension.Fiber

/-!
# The dimension of the fibres of a proper scheme over a discrete valuation ring (#2306)

Let `X` be proper over a discrete valuation ring `R`, with special fibre of dimension at most one.
Then every fibre of `X`, over a field `K` with a homomorphism `R → K`, has dimension at most one
(`krullDim_fibre_le_one`). This is the semicontinuity of the fibre dimension (A. Grothendieck,
J. Dieudonné, EGA IV₃, 13.1.5) in the case that is needed for line bundles on families of curves:
a chain of three points in the generic fibre, each a specialization of the previous one, ends in a
point that specializes to a point `y` of the special fibre, as `X` is proper; so `y` has height at
least `3` in `X`, but this height is at most `dim R + dim X_s ≤ 2`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence IsLocalRing

namespace SectionConjecture.GenericFibreDimension

variable {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Sp R) [LocallyOfFiniteType f]

/-- The dimension of the fibre over a field does not change under extension of the field. -/
theorem krullDim_fibre_comp {k K : Type} [Field k] [Field K] (φ : R →+* k) (ψ : k →+* K) :
    Order.krullDim ↥(pullback f (Sp.map (ψ.comp φ))) =
      Order.krullDim ↥(pullback f (Sp.map φ)) := by
  have e : Sp.map (ψ.comp φ) = Sp.map ψ ≫ Sp.map φ := Spec.map_comp _ _
  have sq := IsPullback.of_hasPullback f (Sp.map φ)
  let u : pullback f (Sp.map (ψ.comp φ)) ⟶ pullback f (Sp.map φ) :=
    sq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Sp.map ψ)
      (by rw [pullback.condition, e, Category.assoc])
  refine AlgTrivialDegree.krullDim_eq_of_isPullback (f := pullback.snd f (Sp.map φ)) (q := u)
    (r := pullback.snd _ _) (σ := ψ) (IsPullback.of_right ?_ (sq.lift_snd ..) sq)
  rw [sq.lift_fst, ← e]
  exact IsPullback.of_hasPullback ..

/-- The fibres of `X` over extensions of the residue field have the dimension of the special
fibre. -/
theorem krullDim_fibre_of_ker_eq [IsLocalRing R] {K : Type} [Field K] (φ : R →+* K)
    (hφ : RingHom.ker φ = maximalIdeal R) :
    Order.krullDim ↥(pullback f (Sp.map φ)) =
      Order.krullDim ↥(pullback f (Sp.map (residue R))) := by
  have : IsLocalHom φ := ⟨fun a ha ↦ by
    by_contra h0
    have h1 : a ∈ maximalIdeal R := h0
    rw [← hφ] at h1
    exact ha.ne_zero h1⟩
  rw [← krullDim_fibre_comp f (residue R) (ResidueField.lift φ), ResidueField.lift_comp_residue]

omit [LocallyOfFiniteType f] in
/-- An affine chart of a fibre has at most the dimension of the fibre. -/
theorem ringKrullDim_tensor_le {S K : Type} [CommRing S] [Field K] [Algebra R S] [Algebra R K]
    (i : Sp S ⟶ X) [IsOpenImmersion i] (hi : i ≫ f = Sp.map (algebraMap R S)) :
    ringKrullDim (TensorProduct R K S) ≤
      Order.krullDim ↥(pullback f (Sp.map (algebraMap R K))) := by
  have sq := IsPullback.of_hasPullback f (Sp.map (algebraMap R K))
  have sq' := IsPullback.of_hasPullback (i ≫ f) (Sp.map (algebraMap R K))
  let u : pullback (i ≫ f) (Sp.map (algebraMap R K)) ⟶ pullback f (Sp.map (algebraMap R K)) :=
    sq.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hu : IsPullback u (pullback.fst _ _) (pullback.fst _ _) i :=
    IsPullback.of_right (by rw [sq.lift_snd]; exact sq'.flip) (sq.lift_fst ..) sq.flip
  have : IsOpenImmersion u := MorphismProperty.of_isPullback hu.flip inferInstance
  refine le_trans (le_of_eq ?_) (Order.krullDim_le_of_strictMono u u.strictMono_of_isPreimmersion)
  rw [← Scheme.topologicalKrullDim_eq, hi]
  have e := (pullbackSpecIso R S K).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  refine Eq.symm (Eq.trans e ?_)
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm R S K).toRingEquiv)

/-- **The dimension of the generic fibre is at most one** if `X` is proper over the discrete
valuation ring `R` and the special fibre has dimension at most one. -/
theorem krullDim_genericFibre_le_one {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{0}} (f : X ⟶ Sp R) [IsProper f]
    (hd : Order.krullDim ↥(pullback f (Sp.map (residue R))) ≤ 1) :
    Order.krullDim ↥(pullback f (Sp.map (algebraMap R (FractionRing R)))) ≤ 1 := by
  by_contra hcon
  let j := pullback.fst f (Sp.map (algebraMap R (FractionRing R)))
  have : IsPreimmersion (Sp.map (algebraMap R (FractionRing R))) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  have : IsPreimmersion j := inferInstance
  obtain ⟨l, hl⟩ : ∃ l : LTSeries ↥(pullback f (Sp.map (algebraMap R (FractionRing R)))),
      l.length = 2 := by
    rw [← Order.le_krullDim_iff]
    exact (ENat.WithBot.add_one_le_iff (n := 1)).mpr (by exact_mod_cast not_le.mp hcon)
  let x (m : ℕ) (hm : m < 3) : X := j (l ⟨m, by omega⟩)
  have hx (m n : ℕ) (hm : m < 3) (hn : n < 3) (h : m < n) : x m hm < x n hn :=
    j.strictMono_of_isPreimmersion (l.strictMono h)
  have hfx : f (x 0 (by omega)) ⤳ closedPoint R := IsLocalRing.specializes_closedPoint _
  obtain ⟨y, hy, hfy⟩ := (Scheme.Hom.isClosedMap f).specializingMap hfx
  have hy0 : y < x 0 (by omega) := by
    refine lt_of_le_not_ge hy fun h ↦ ?_
    have h₁ : f (x 0 (by omega)) = closedPoint R := by
      refine (Specializes.antisymm hfx ?_).eq
      rw [← hfy]
      exact Specializes.map h f.continuous
    have h₂ : f (x 0 (by omega)) = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) := by
      let z := l ⟨0, by omega⟩
      have h₃ : f (j z) = Sp.map (algebraMap R (FractionRing R)) (pullback.snd f _ z) := by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      refine h₃.trans (PrimeSpectrum.ext ?_)
      have h₄ : (pullback.snd f (Sp.map (algebraMap R (FractionRing R))) z) =
          (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (FractionRing R)) :=
        Subsingleton.elim (α := PrimeSpectrum (FractionRing R)) _ _
      rw [h₄]
      exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R (FractionRing R))
    exact IsDiscreteValuationRing.not_a_field R
      (congrArg PrimeSpectrum.asIdeal (h₁.symm.trans h₂))
  obtain ⟨S, i, hi, P, rfl⟩ : ∃ (S : CommRingCat.{0}) (i : Sp S ⟶ X), IsOpenImmersion i ∧
      y ∈ Set.range i := by
    obtain ⟨a, z, rfl⟩ := X.affineCover.exists_eq y
    exact ⟨_, X.affineCover.f a, inferInstanceAs (IsOpenImmersion (X.affineCover.f a)), z, rfl⟩
  let φ : R →+* S := (Spec.preimage (i ≫ f)).hom
  let := φ.toAlgebra
  have hif : i ≫ f = Sp.map (algebraMap R S) := (Spec.map_preimage (i ≫ f)).symm
  have : Algebra.FiniteType R S := RingHom.finiteType_algebraMap.mp <|
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap R S))).mp (show LocallyOfFiniteType (Sp.map _) from
        hif ▸ inferInstance)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have hlift (m : ℕ) (hm : m < 3) : ∃ Q, i Q = x m hm := by
    refine Specializes.mem_open (y := i P) ?_ i.isOpenEmbedding.isOpen_range ⟨P, rfl⟩
    obtain rfl | h := Nat.eq_zero_or_pos m
    · exact hy
    · exact (hx 0 m (by omega) hm h).le.trans' hy
  choose Q hQ using hlift
  let q (m : ℕ) (hm : m < 3) : PrimeSpectrum S := Q m hm
  let P' : PrimeSpectrum S := P
  have hlt {A B : Sp S} (h : i A < i B) : (show PrimeSpectrum S from B) < A :=
    (specOrderIsoPrimeSpectrum S).lt_iff_lt.mpr
      (lt_iff_lt_of_le_iff_le' i.le_iff_of_isPreimmersion i.le_iff_of_isPreimmersion |>.mp h)
  have h₀ : q 0 (by omega) < P' := hlt (by rw [hQ]; exact hy0)
  have h₁ : q 1 (by omega) < q 0 (by omega) :=
    hlt (by rw [hQ, hQ]; exact hx 0 1 (by omega) (by omega) (by omega))
  have h₂ : q 2 (by omega) < q 1 (by omega) :=
    hlt (by rw [hQ, hQ]; exact hx 1 2 (by omega) (by omega) (by omega))
  have hht : (3 : ℕ∞) ≤ P'.asIdeal.height := by
    rw [PrimeSpectrum.height_eq_orderHeight]
    calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
      _ ≤ Order.height (q 2 (by omega)) + 1 + 1 + 1 := by gcongr; exact zero_le
      _ ≤ Order.height (q 1 (by omega)) + 1 + 1 := by gcongr; exact Order.height_add_one_le h₂
      _ ≤ Order.height (q 0 (by omega)) + 1 := by gcongr; exact Order.height_add_one_le h₁
      _ ≤ _ := Order.height_add_one_le h₀
  have hP : P'.asIdeal.comap (algebraMap R S) = maximalIdeal R := by
    have h : Sp.map (algebraMap R S) P = closedPoint R := by
      rw [← hif, Scheme.Hom.comp_apply]
      exact hfy
    exact congrArg PrimeSpectrum.asIdeal h
  have : P'.asIdeal.LiesOver (maximalIdeal R) := ⟨hP.symm⟩
  have h3 := Ideal.height_le_height_add_ringKrullDim_fiber (maximalIdeal R) P'.asIdeal
  have h4 : ringKrullDim ((maximalIdeal R).Fiber S) ≤ 1 :=
    (ringKrullDim_tensor_le f (K := (maximalIdeal R).ResidueField) i hif).trans
      ((krullDim_fibre_of_ker_eq f _ (Ideal.ker_algebraMap_residueField _)).trans_le hd)
  have h6 : ((maximalIdeal R).height : WithBot ℕ∞) ≤ 1 := by
    rw [← IsDiscreteValuationRing.ringKrullDim_eq_one R]
    exact Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top inferInstance)
  have h7 : (3 : WithBot ℕ∞) ≤ 1 + 1 :=
    (WithBot.coe_le_coe.mpr hht).trans (h3.trans (add_le_add h6 h4))
  exact absurd h7 (by decide)

/-- **The dimension of every fibre is at most one** if `X` is proper over the discrete valuation
ring `R` and the special fibre has dimension at most one. -/
theorem krullDim_fibre_le_one {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{0}} (f : X ⟶ Sp R) [IsProper f]
    (hd : Order.krullDim ↥(pullback f (Sp.map (residue R))) ≤ 1) {K : Type} [Field K]
    (φ : R →+* K) : Order.krullDim ↥(pullback f (Sp.map φ)) ≤ 1 := by
  by_cases h : RingHom.ker φ = ⊥
  · have hφ : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot φ).mpr h
    have e : φ = (IsFractionRing.lift (K := FractionRing R) hφ).comp (algebraMap R _) :=
      RingHom.ext fun a ↦ (IsFractionRing.lift_algebraMap hφ a).symm
    rw [e, krullDim_fibre_comp]
    exact krullDim_genericFibre_le_one f hd
  · have hm := IsLocalRing.eq_maximalIdeal
      ((RingHom.ker_isPrime φ).isMaximal h)
    exact (krullDim_fibre_of_ker_eq f φ hm).trans_le hd

end SectionConjecture.GenericFibreDimension
