import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Standard.BrauerObstruction

/-!
# The degree of a Galois invariant divisor

Let `X` be a smooth projective curve over a field `k` of characteristic zero with function field
`F`, and `L` the function field of `X_{K̄}`. A place `Q` of `L` lies over a place `v` of `F`, and
evaluation at `Q` embeds the residue field `κ(v)` in `K̄`. An element of `Gal(K̄/k)` that fixes `Q`
fixes the image of `κ(v)`, so `[κ(v) : k]` divides the length of the orbit of `Q`
(`degree_placeUnder_dvd`). Hence an integer that divides the degree of every divisor
on `X` divides the degree of every Galois invariant divisor on `X_{K̄}` (`dvd_degree_of_invariant`).
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open scoped TensorProduct

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L]

variable (F) in
/-- `σ ∈ Gal(K̄/k)` on the places of `X_{K̄}`. -/
def placeAct (σ : Gal(Kb/k)) : TauCeti.Place Kb L ≃ TauCeti.Place Kb L :=
  TauCeti.Place.equivOfRingEquiv σ.toRingEquiv (extendConstants (E := F) (L := L) σ)
    (extendConstants_algebraMap_const σ)

variable (F) in
/-- `Gal(K̄/k)` acts on the places of `X_{K̄}`. -/
@[instance_reducible] def geomPlaceAction : MulAction Gal(Kb/k) (TauCeti.Place Kb L) where
  smul σ Q := placeAct F σ Q
  mul_smul σ τ Q := equivOfRingEquiv_extendConstants_mul σ τ Q
  one_smul Q := by
    have h := equivOfRingEquiv_extendConstants_mul (E := F) (L := L) (1 : Gal(Kb/k)) 1 Q
    rw [mul_one] at h
    exact ((placeAct F (1 : Gal(Kb/k))).injective h).symm

omit [IsFractionRing (Kb ⊗[k] F) L] in
theorem inc_algebraMap (c : k) : inc (K := k) Kb L (algebraMap k F c) =
    algebraMap Kb L (algebraMap k Kb c) := by
  change algebraMap (Kb ⊗[k] F) L (Algebra.TensorProduct.includeRight (algebraMap k F c)) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k Kb (Kb ⊗[k] F),
    ← IsScalarTower.algebraMap_apply Kb (Kb ⊗[k] F) L]

variable [IsAlgClosure k Kb]

/-- Every element of `L` is algebraic over `F`. -/
theorem mem_of_forall_inc_mem (O : ValuationSubring L) (h : ∀ x : F, inc (K := k) Kb L x ∈ O)
    (z : L) : z ∈ O := by
  have : Algebra.IsAlgebraic k Kb := IsAlgClosure.isAlgebraic
  let j : F →+* L := inc (K := k) Kb L
  let := j.toAlgebra
  have hint : ∀ y : Kb ⊗[k] F, IsIntegral F (algebraMap (Kb ⊗[k] F) L y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a x =>
      have h1 : algebraMap (Kb ⊗[k] F) L (a ⊗ₜ[k] x) = algebraMap Kb L a * j x := by
        change _ = algebraMap Kb L a * algebraMap (Kb ⊗[k] F) L ((1 : Kb) ⊗ₜ[k] x)
        rw [IsScalarTower.algebraMap_apply Kb (Kb ⊗[k] F) L, ← map_mul]
        congr 1
        change _ = (a ⊗ₜ[k] (1 : F)) * _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h1]
      refine IsIntegral.mul ?_ (isIntegral_algebraMap (R := F) (A := L))
      have h2 : IsIntegral k a := Algebra.IsIntegral.isIntegral a
      obtain ⟨P, hP, hPa⟩ := h2
      refine ⟨P.map (algebraMap k F), hP.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have h3 : (algebraMap F L).comp (algebraMap k F) = (algebraMap Kb L).comp (algebraMap k Kb) :=
        RingHom.ext fun c ↦ inc_algebraMap c
      rw [h3, ← Polynomial.hom_eval₂, hPa, map_zero]
    | add y z hy hz =>
      rw [map_add]
      exact hy.add hz
  have hz : IsIntegral F z := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Kb ⊗[k] F) z
    rw [div_eq_mul_inv]
    exact (hint a).mul (hint b).inv
  have : IsIntegrallyClosedIn O.toSubring L := inferInstanceAs (IsIntegrallyClosedIn O L)
  have hle : (integralClosure F L).toSubring ≤ O.toSubring := by
    rw [Subring.integralClosure_le_iff]
    exact fun x ↦ h x
  exact hle hz

/-- The place of `F` under a place `Q` of `L`. -/
def placeUnder (Q : TauCeti.Place Kb L) : WeilCurves.FunctionField.Place k F :=
  ⟨Q.integers.comap (inc (K := k) Kb L), by
    intro htop
    have h1 (x : F) : inc (K := k) Kb L x ∈ Q.integers := by
      have : x ∈ Q.integers.comap (inc (K := k) Kb L) := htop ▸ trivial
      exact ValuationSubring.mem_comap.mp this
    obtain ⟨x, hx, hord⟩ := Q.exists_ne_zero_ord_eq (-1)
    have h2 := (Q.mem_integers_iff_ord_nonneg).mp (mem_of_forall_inc_mem Q.integers h1 x)
    omega,
  fun c ↦ ValuationSubring.mem_comap.mpr (by
    rw [inc_algebraMap]
    exact Q.algebraMap_mem_integers _)⟩

theorem mem_placeUnder {Q : TauCeti.Place Kb L} {x : F} :
    x ∈ (placeUnder (k := k) (F := F) Q).1 ↔ inc (K := k) Kb L x ∈ Q.integers :=
  ValuationSubring.mem_comap

/-- Evaluation at `Q` embeds the residue field of the place under `Q` in `K̄`: there is
`φ : κ(v) → K̄` with `φ(x mod v) - x` in the maximal ideal of `Q`. -/
theorem exists_residue_embedding (hL : TauCeti.IsFunctionField Kb L) (Q : TauCeti.Place Kb L) :
    ∃ φ : (placeUnder (k := k) (F := F) Q).ResidueField →ₐ[k] Kb,
      ∀ x : (placeUnder (k := k) (F := F) Q).1,
        Q.valuation (inc (K := k) Kb L (x : F) -
          algebraMap Kb L (φ ((placeUnder (k := k) (F := F) Q).residue x))) < 1 := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  let v := placeUnder (k := k) (F := F) Q
  have hQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hL
  let i : v.1 →+* Q.integers :=
    ((inc (K := k) Kb L).comp v.1.subtype).codRestrict Q.integers fun x ↦ mem_placeUnder.mp x.2
  let e := Q.residueFieldEquivOfDegreeEqOne hQ
  let f : v.1 →+* Kb := (e.symm : Q.ResidueField →+* Kb).comp
    ((IsLocalRing.residue Q.integers).comp i)
  have hf (x : v.1) : algebraMap Kb Q.ResidueField (f x) = IsLocalRing.residue Q.integers (i x) :=
    e.apply_symm_apply _
  have hval (x : v.1) : Q.valuation (inc (K := k) Kb L (x : F) - algebraMap Kb L (f x)) < 1 := by
    have h1 : IsLocalRing.residue Q.integers (i x - algebraMap Kb Q.integers (f x)) = 0 := by
      rw [map_sub, ← hf, sub_eq_zero]
      rfl
    exact Q.residue_eq_zero_iff_valuation_lt_one.mp h1
  have hloc : IsLocalHom f := ⟨fun x hx ↦ by
    by_contra hxu
    have hx0 : f x ≠ 0 := hx.ne_zero
    refine hx0 ?_
    have h2 : i x ∈ IsLocalRing.maximalIdeal Q.integers := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
      have hy' : inc (K := k) Kb L (x : F) * (y : L) = 1 := congrArg Subtype.val hy
      have hinv : (x : F)⁻¹ ∈ v.1 := mem_placeUnder.mpr (by
        rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hy']
        exact y.2)
      have hxne : (x : F) ≠ 0 := by
        intro h
        rw [h, map_zero, zero_mul] at hy'
        exact zero_ne_one hy'
      exact hxu (isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hxne)⟩)
    change e.symm (IsLocalRing.residue Q.integers (i x)) = 0
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr h2, map_zero]⟩
  let φ : IsLocalRing.ResidueField v.1 →+* Kb := IsLocalRing.ResidueField.lift f
  refine ⟨{ (φ : v.ResidueField →+* Kb) with
    commutes' := fun c ↦ ?_ }, fun x ↦ hval x⟩
  change f (v.baseHom c) = algebraMap k Kb c
  apply (algebraMap Kb Q.ResidueField).injective
  rw [hf]
  change IsLocalRing.residue Q.integers _ =
    IsLocalRing.residue Q.integers (algebraMap Kb Q.integers (algebraMap k Kb c))
  congr 1
  exact Subtype.ext (inc_algebraMap c)

/-- The degree of the place of `F` under `Q` divides the length of the orbit of `Q`. -/
theorem degree_placeUnder_dvd [CharZero k] (hF : IsCurveFunctionField k F)
    (hL : TauCeti.IsFunctionField Kb L) (Q : TauCeti.Place Kb L) :
    letI := geomPlaceAction (k := k) (Kb := Kb) (L := L) F
    haveI := hF.isFunctionField
    (Place.ofWC (placeUnder (k := k) (F := F) Q)).degree ∣ (MulAction.orbit Gal(Kb/k) Q).ncard := by
  let := geomPlaceAction (k := k) (Kb := Kb) (L := L) F
  have := hF.isFunctionField
  have : IsGalois k Kb := IsAlgClosure.isGalois k Kb
  obtain ⟨φ, hφ⟩ := exists_residue_embedding (k := k) (F := F) hL Q
  rw [Place.degree_eq_deg_toWC, Place.toWC_ofWC, ← MulAction.index_stabilizer]
  have h1 : (placeUnder (k := k) (F := F) Q).deg = φ.fieldRange.fixingSubgroup.index := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finrank_eq
  rw [h1]
  refine Subgroup.index_dvd_of_le fun σ hσ ↦ ?_
  rw [IntermediateField.mem_fixingSubgroup_iff]
  rintro _ ⟨r, rfl⟩
  obtain ⟨x, rfl⟩ := (placeUnder (k := k) (F := F) Q).residue_surjective r
  set c := φ ((placeUnder (k := k) (F := F) Q).residue x) with hc
  have h2 : Q.valuation (inc (K := k) Kb L (x : F) - algebraMap Kb L c) < 1 := hφ x
  have h3 : placeAct F σ Q = Q := hσ
  have h4 : Q.valuation (inc (K := k) Kb L (x : F) - algebraMap Kb L (σ c)) < 1 := by
    have h (z : L) :
        Q.valuation z = Q.valuation ((extendConstants (E := F) (L := L) σ).symm z) := by
      conv_lhs => rw [← h3]
      rfl
    rwa [h, ← extendConstants_algebraMap_const (E := F) (L := L) σ c,
      ← extendConstants_inc (L := L) σ (x : F), ← map_sub, RingEquiv.symm_apply_apply]
  have h5 : Q.valuation (algebraMap Kb L (σ c - c)) < 1 := by
    have h6 : algebraMap Kb L (σ c - c) = (inc (K := k) Kb L (x : F) - algebraMap Kb L c) -
        (inc (K := k) Kb L (x : F) - algebraMap Kb L (σ c)) := by
      rw [map_sub]
      ring
    rw [h6]
    exact (Q.valuation.map_sub _ _).trans_lt (max_lt h2 h4)
  by_contra hne
  exact h5.ne (Q.isTrivialOn.eq_one _ (sub_ne_zero.mpr hne))

/-- **The degree of an invariant divisor.** An integer that divides the degree of every divisor on
`X` divides the degree of every Galois invariant divisor on `X_{K̄}`. -/
theorem dvd_degree_of_invariant [CharZero k] (hF : IsCurveFunctionField k F)
    (hL : TauCeti.IsFunctionField Kb L) {i : ℤ} (hi : ∀ A : Divisor k F, i ∣ A.deg)
    {D : TauCeti.Divisor Kb L} (hD : ∀ σ : Gal(Kb/k), divAct F σ D = D) :
    i ∣ TauCeti.Divisor.degree D := by
  classical
  let := geomPlaceAction (k := k) (Kb := Kb) (L := L) F
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  have := hF.isFunctionField
  have hdeg (Q : TauCeti.Place Kb L) : Q.degree = 1 :=
    Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hL
  have hcoeff (σ : Gal(Kb/k)) (Q : TauCeti.Place Kb L) : D.coeff (σ • Q) = D.coeff Q := by
    conv_lhs => rw [← hD σ]
    exact coeff_transport_equiv _ _ _ D Q
  rw [TauCeti.Divisor.degree_apply, Finsupp.sum,
    ← Finset.sum_fiberwise_of_maps_to (t := D.support.image
      (Quotient.mk (MulAction.orbitRel Gal(Kb/k) (TauCeti.Place Kb L))))
      fun Q hQ ↦ Finset.mem_image_of_mem _ hQ]
  refine Finset.dvd_sum fun q hq ↦ ?_
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
  have hfib : ((D.support.filter fun R ↦
      Quotient.mk (MulAction.orbitRel Gal(Kb/k) (TauCeti.Place Kb L)) R = Quotient.mk _ Q :
      Finset (TauCeti.Place Kb L)) : Set (TauCeti.Place Kb L)) = MulAction.orbit Gal(Kb/k) Q := by
    ext R
    rw [Finset.mem_coe, Finset.mem_filter, Quotient.eq, MulAction.orbitRel_apply,
      and_iff_right_iff_imp]
    rintro ⟨σ, rfl⟩
    rw [WeilDivisor.mem_support_iff] at hQ ⊢
    exact (hcoeff σ Q).trans_ne hQ
  rw [Finset.sum_congr rfl (g := fun _ ↦ D.coeff Q) fun R hR ↦ ?_, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_coe_finset, hfib]
  · refine Dvd.dvd.mul_right ((?_ : i ∣ _).trans
      (Int.natCast_dvd_natCast.mpr (degree_placeUnder_dvd hF hL Q))) _
    have h := hi (Finsupp.single (Place.ofWC (placeUnder (k := k) (F := F) Q)) 1)
    rwa [Divisor.deg, Finsupp.sum_single_index (zero_mul _), one_mul] at h
  · have hR' : R ∈ MulAction.orbit Gal(Kb/k) Q := by
      rw [← hfib]
      exact hR
    obtain ⟨σ, rfl⟩ := hR'
    rw [hdeg, Nat.cast_one, mul_one]
    exact hcoeff σ Q

/-- **Descent of degrees.** If the obstruction of the class of `D` is a coboundary, then an integer
that divides the degree of every divisor on `X` divides the degree of `D`. -/
theorem IsObstruction.dvd_degree [CharZero k] (hF : IsCurveFunctionField k F)
    {hL : TauCeti.IsFunctionField Kb L} {i : ℤ} (hi : ∀ A : Divisor k F, i ∣ A.deg)
    {D : TauCeti.Divisor Kb L} {g : Gal(Kb/k) → Lˣ} {c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ}
    (h : IsObstruction F hL D g c) (hc : IsUnitCoboundary c) :
    i ∣ TauCeti.Divisor.degree D := by
  obtain ⟨f, hf⟩ := h.exists_invariant hc
  have h1 := dvd_degree_of_invariant hF hL hi hf
  rwa [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_principal, add_zero] at h1

end SectionConjecture.Standard
