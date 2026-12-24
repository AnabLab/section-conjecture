import SectionConjecture.Standard.WeilPairing
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Genus and `Pic⁰` under Frobenius twists

Let `K` be a function field in one variable over a perfect field `k` of characteristic exponent
`p`, and let `K' = K^{1/p^m}`: an extension `K' / K` such that `y ↦ y^{p^m}` maps `K'` onto `K`.
Then `K'` has the genus of `K`, and over an algebraically closed `k` the groups `Pic⁰` of `K'`
and `K` are isomorphic, so their `p`-ranks agree. This is item D3.3 of the split of step D3 of
the proof of Proposition 3.1 (`prop:metrored`) on #869: draft §3, `metrodisks.tex` l.88–95 (the
residue field at the good reduction point is the full `p^n`-th root extension, "a Frobenius twist
of the special fibre of `Y`, with genus `g_Y` and the same `p`-rank") and l.181–183 (the residue
curves at the Artin–Schreier points are Frobenius twists of the Artin–Schreier curve).

The map `y ↦ y^{p^m}` is a ring isomorphism `K' ≃+* K` (`frobeniusTwistEquiv`), which acts on the
constants by the automorphism `c ↦ c^{p^m}` of the perfect field `k`. So everything follows from
the case of a ring isomorphism `e : K' ≃+* K` that is semilinear over an automorphism `σ` of `k`:

* `e` transports the places of `K' / k` to those of `K / k`, preserving their degrees, because
  the residue fields correspond by a `σ`-semilinear bijection (TauCeti's
  `TauCeti.Place.equivOfRingEquiv` and `TauCeti.Place.degree_equivOfRingEquiv`);
* hence it transports divisors (`divisorEquiv`), preserving degrees (`degree_divisorEquiv`) and
  principal divisors (`divisorEquiv_principal`), and it carries `L(D)` onto `L(e_* D)`
  (`mem_riemannRochSpace_divisorEquiv_iff`); the two have the same `k`-dimension because `e` is
  `σ`-semilinear (`dim_divisorEquiv`);
* so `deg D + 1 - ℓ(D)` is preserved and the genera agree (`genus_eq_of_ringEquiv`), and the
  divisor class groups are isomorphic compatibly with the degree (`classGroupEquiv`,
  `degreeZeroClassEquiv`), whence `Pic⁰(K') ≃ Pic⁰(K)` (`nonempty_pic0_addEquiv`).

## Main results

* `genus_eq_of_ringEquiv` and `nonempty_pic0_addEquiv`: a `σ`-semilinear ring isomorphism
  preserves the genus and `Pic⁰`.
* `frobeniusTwistEquiv`: the Frobenius isomorphism `K' ≃+* K`, `y ↦ y^{p^m}`.
* `genus_eq_of_isFrobeniusTwist` and `nonempty_pic0_addEquiv_of_isFrobeniusTwist`: item D3.3.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections I.1 and I.4 (places, divisors, Riemann–Roch spaces and the genus).
-/

namespace SectionConjecture.Curves

open TauCeti.AlgebraicGeometry

variable {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']

/-! ### Transport along a semilinear ring isomorphism -/

section Transport

variable (σ : k ≃+* k) (e : K' ≃+* K)
  (he : ∀ c : k, e (algebraMap k K' c) = algebraMap k K (σ c))

/-- **Transport of divisors** along a ring isomorphism `e : K' ≃+* K` that is semilinear over an
automorphism `σ` of the constants: a place `P` of `K' / k` goes to the place `v_P ∘ e⁻¹` of
`K / k`. -/
noncomputable def divisorEquiv : TauCeti.Divisor k K' ≃+ TauCeti.Divisor k K :=
  Finsupp.domCongr (TauCeti.Place.equivOfRingEquiv σ e he)

/-- The coefficient of a transported divisor is read at the inverse image place. -/
theorem coeff_divisorEquiv (D : TauCeti.Divisor k K') (Q : TauCeti.Place k K) :
    (divisorEquiv σ e he D).coeff Q = D.coeff ((TauCeti.Place.equivOfRingEquiv σ e he).symm Q) :=
  rfl

/-- Transport keeps the coefficient at corresponding places. -/
theorem coeff_divisorEquiv_equivOfRingEquiv (D : TauCeti.Divisor k K') (P : TauCeti.Place k K') :
    (divisorEquiv σ e he D).coeff (TauCeti.Place.equivOfRingEquiv σ e he P) = D.coeff P := by
  rw [coeff_divisorEquiv, Equiv.symm_apply_apply]

/-- Transport sends a single place to its image, with the same multiplicity. -/
theorem divisorEquiv_single (P : TauCeti.Place k K') (n : ℤ) :
    divisorEquiv σ e he (Finsupp.single P n) =
      Finsupp.single (TauCeti.Place.equivOfRingEquiv σ e he P) n :=
  Finsupp.equivMapDomain_single (TauCeti.Place.equivOfRingEquiv σ e he) P n

/-- **Transport preserves degrees**, because it preserves the degrees of places. -/
theorem degree_divisorEquiv (D : TauCeti.Divisor k K') :
    TauCeti.Divisor.degree (divisorEquiv σ e he D) = TauCeti.Divisor.degree D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE =>
    rw [map_add, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_add, hD, hE]
  | single P n =>
    rw [divisorEquiv_single, TauCeti.Divisor.degree_single, TauCeti.Divisor.degree_single,
      TauCeti.Place.degree_equivOfRingEquiv]

/-- **`e` carries `L(D)` onto `L(e_* D)`**: the valuation of `e f` at the place `e_* P` is the
valuation of `f` at `P`. -/
theorem mem_riemannRochSpace_divisorEquiv_iff {D : TauCeti.Divisor k K'} {f : K'} :
    e f ∈ TauCeti.riemannRochSpace (divisorEquiv σ e he D) ↔
      f ∈ TauCeti.riemannRochSpace D := by
  simp only [TauCeti.mem_riemannRochSpace_iff]
  refine ((TauCeti.Place.equivOfRingEquiv σ e he).forall_congr fun P ↦ ?_).symm
  rw [TauCeti.Place.valuation_equivOfRingEquiv, e.symm_apply_apply,
    coeff_divisorEquiv_equivOfRingEquiv]

/-- The restriction of `e` to an additive isomorphism `L(D) ≃+ L(e_* D)`. It is semilinear over
`σ`, see `dim_divisorEquiv`. -/
noncomputable def riemannRochSpaceEquiv (D : TauCeti.Divisor k K') :
    TauCeti.riemannRochSpace D ≃+ TauCeti.riemannRochSpace (divisorEquiv σ e he D) where
  toFun f := ⟨e f, (mem_riemannRochSpace_divisorEquiv_iff σ e he).mpr f.2⟩
  invFun g := ⟨e.symm g, (mem_riemannRochSpace_divisorEquiv_iff σ e he).mp (by
    rw [e.apply_symm_apply]
    exact g.2)⟩
  left_inv f := Subtype.ext (e.symm_apply_apply f)
  right_inv g := Subtype.ext (e.apply_symm_apply g)
  map_add' f g := Subtype.ext (map_add e (f : K') g)

/-- **Transport preserves `ℓ(D)`**: `L(D)` and `L(e_* D)` correspond by the `σ`-semilinear
bijection `e`, so they have the same dimension over `k`. -/
theorem dim_divisorEquiv (D : TauCeti.Divisor k K') :
    TauCeti.Divisor.dim (divisorEquiv σ e he D) = TauCeti.Divisor.dim D := by
  rw [TauCeti.Divisor.dim_def, TauCeti.Divisor.dim_def]
  refine (congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ (riemannRochSpaceEquiv σ e he D)
    σ.bijective fun c f ↦ Subtype.ext ?_)).symm
  change e (c • (f : K')) = σ c • e f
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, he]

end Transport

/-- **A semilinear ring isomorphism preserves the genus.** If `e : K' ≃+* K` carries the
constants along an automorphism `σ` of `k`, then `K' / k` and `K / k` have the same genus:
transport of divisors preserves `deg D + 1 - ℓ(D)`. No hypothesis on the fields is needed. -/
theorem genus_eq_of_ringEquiv (σ : k ≃+* k) (e : K' ≃+* K)
    (he : ∀ c : k, e (algebraMap k K' c) = algebraMap k K (σ c)) :
    TauCeti.genus k K' = TauCeti.genus k K := by
  rw [TauCeti.genus, TauCeti.genus]
  congr 1
  refine Set.ext fun n ↦ ⟨?_, ?_⟩
  · rintro ⟨D, rfl⟩
    exact ⟨divisorEquiv σ e he D, by simp only [degree_divisorEquiv, dim_divisorEquiv]⟩
  · rintro ⟨D, rfl⟩
    obtain ⟨D, rfl⟩ := (divisorEquiv σ e he).surjective D
    exact ⟨D, by simp only [degree_divisorEquiv, dim_divisorEquiv]⟩

/-! ### Transport of divisor classes -/

section ClassGroup

variable (σ : k ≃+* k) (e : K' ≃+* K)
  (he : ∀ c : k, e (algebraMap k K' c) = algebraMap k K (σ c))
  (hK : TauCeti.IsFunctionField k K) (hK' : TauCeti.IsFunctionField k K')

/-- **Transport of principal divisors**: `e_* (div z) = div (e z)`. -/
theorem divisorEquiv_principal (z : K'ˣ) :
    divisorEquiv σ e he (TauCeti.Divisor.principal hK' z) =
      TauCeti.Divisor.principal hK (Units.map (e : K' →* K) z) := by
  refine WeilDivisor.ext fun Q ↦ ?_
  obtain ⟨P, rfl⟩ := (TauCeti.Place.equivOfRingEquiv σ e he).surjective Q
  have hz : ((Units.map (e : K' →* K) z : Kˣ) : K) = e z := rfl
  rw [coeff_divisorEquiv_equivOfRingEquiv, TauCeti.Divisor.coeff_principal,
    TauCeti.Divisor.coeff_principal, hz, TauCeti.Place.ord_equivOfRingEquiv, e.symm_apply_apply]

/-- Transport carries the principal divisors of `K'` onto those of `K`. -/
theorem map_principalSubgroup :
    (TauCeti.Place.orderSystem hK').principalSubgroup.map
        (divisorEquiv σ e he : TauCeti.Divisor k K' →+ TauCeti.Divisor k K) =
      (TauCeti.Place.orderSystem hK).principalSubgroup := by
  ext D
  rw [AddSubgroup.mem_map, TauCeti.Divisor.mem_principalSubgroup_iff hK]
  constructor
  · rintro ⟨D', hD', rfl⟩
    obtain ⟨z, rfl⟩ := (TauCeti.Divisor.mem_principalSubgroup_iff hK').mp hD'
    exact ⟨Units.map (e : K' →* K) z, (divisorEquiv_principal σ e he hK hK' z).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨TauCeti.Divisor.principal hK' (Units.map (e.symm : K →* K') w),
      (TauCeti.Divisor.mem_principalSubgroup_iff hK').mpr ⟨_, rfl⟩, ?_⟩
    have hw : Units.map (e : K' →* K) (Units.map (e.symm : K →* K') w) = w :=
      Units.ext (e.apply_symm_apply (w : K))
    have h := divisorEquiv_principal σ e he hK hK' (Units.map (e.symm : K →* K') w)
    rw [hw] at h
    exact h

/-- **Transport of divisor classes**: the isomorphism of divisor class groups induced by `e`. -/
noncomputable def classGroupEquiv :
    (TauCeti.Place.orderSystem hK').ClassGroup ≃+ (TauCeti.Place.orderSystem hK).ClassGroup :=
  QuotientAddGroup.congr _ _ (divisorEquiv σ e he) (map_principalSubgroup σ e he hK hK')

/-- The class of `D` goes to the class of `e_* D`. -/
theorem classGroupEquiv_divisorClass (D : TauCeti.Divisor k K') :
    classGroupEquiv σ e he hK hK' ((TauCeti.Place.orderSystem hK').divisorClass D) =
      (TauCeti.Place.orderSystem hK).divisorClass (divisorEquiv σ e he D) := by
  rw [WeilDivisor.OrderSystem.divisorClass_eq_mk', WeilDivisor.OrderSystem.divisorClass_eq_mk']
  rfl

/-- Transport of divisor classes preserves the degree. -/
theorem degreeClass_classGroupEquiv (c : (TauCeti.Place.orderSystem hK').ClassGroup) :
    TauCeti.Divisor.degreeClass hK (classGroupEquiv σ e he hK hK' c) =
      TauCeti.Divisor.degreeClass hK' c := by
  obtain ⟨D, rfl⟩ := (TauCeti.Place.orderSystem hK').divisorClass_surjective c
  rw [classGroupEquiv_divisorClass, TauCeti.Divisor.degreeClass_divisorClass,
    TauCeti.Divisor.degreeClass_divisorClass, degree_divisorEquiv]

/-- **Transport of degree-zero divisor classes**: the isomorphism `Cl⁰(K') ≃+ Cl⁰(K)` induced
by `e`. -/
noncomputable def degreeZeroClassEquiv :
    (TauCeti.Divisor.degreeClass hK').ker ≃+ (TauCeti.Divisor.degreeClass hK).ker where
  toFun c := ⟨classGroupEquiv σ e he hK hK' c, by
    rw [AddMonoidHom.mem_ker, degreeClass_classGroupEquiv]
    exact AddMonoidHom.mem_ker.mp c.2⟩
  invFun c := ⟨(classGroupEquiv σ e he hK hK').symm c, by
    rw [AddMonoidHom.mem_ker, ← degreeClass_classGroupEquiv σ e he hK hK',
      AddEquiv.apply_symm_apply]
    exact AddMonoidHom.mem_ker.mp c.2⟩
  left_inv c := Subtype.ext ((classGroupEquiv σ e he hK hK').symm_apply_apply c)
  right_inv c := Subtype.ext ((classGroupEquiv σ e he hK hK').apply_symm_apply c)
  map_add' c d := Subtype.ext
    (map_add (classGroupEquiv σ e he hK hK') (c : (TauCeti.Place.orderSystem hK').ClassGroup) d)

end ClassGroup

/-- **A semilinear ring isomorphism preserves `Pic⁰`.** If `e : K' ≃+* K` carries the constants
along an automorphism `σ` of `k`, then `Pic⁰(K') ≃+ Pic⁰(K)`; in particular the `p`-ranks of the
two function fields agree. -/
theorem nonempty_pic0_addEquiv [IsAlgClosed k] (hK : TauCeti.IsFunctionField k K)
    (hK' : TauCeti.IsFunctionField k K') (σ : k ≃+* k) (e : K' ≃+* K)
    (he : ∀ c : k, e (algebraMap k K' c) = algebraMap k K (σ c)) :
    Nonempty (WeilPairing.Pic0 hK' ≃+ WeilPairing.Pic0 hK) :=
  ⟨degreeZeroClassEquiv σ e he hK hK'⟩

/-! ### Frobenius twists -/

section Frobenius

/-- **The Frobenius isomorphism of a Frobenius twist.** If `y ↦ y^{p^m}` maps `K'` onto the
image of `K` (so `K' = K^{1/p^m}`), then it is a ring isomorphism `K' ≃+* K`, characterized by
`algebraMap K K' (frobeniusTwistEquiv m h₁ h₂ y) = y ^ p ^ m`
(`algebraMap_frobeniusTwistEquiv`). -/
noncomputable def frobeniusTwistEquiv [Algebra K K'] {p : ℕ} [ExpChar K' p] (m : ℕ)
    (h₁ : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ p ^ m)
    (h₂ : ∀ x : K, ∃ y : K', y ^ p ^ m = algebraMap K K' x) : K' ≃+* K :=
  let φ : K' →+* K :=
    { toFun y := (h₁ y).choose
      map_one' := (algebraMap K K').injective (by
        rw [(h₁ 1).choose_spec, map_one, one_pow])
      map_mul' a b := (algebraMap K K').injective (by
        rw [(h₁ _).choose_spec, map_mul, (h₁ a).choose_spec, (h₁ b).choose_spec, mul_pow])
      map_zero' := (algebraMap K K').injective (by
        rw [(h₁ 0).choose_spec, map_zero, zero_pow (expChar_pow_pos K' p m).ne'])
      map_add' a b := (algebraMap K K').injective (by
        rw [(h₁ _).choose_spec, map_add, (h₁ a).choose_spec, (h₁ b).choose_spec,
          add_pow_expChar_pow]) }
  RingEquiv.ofBijective φ ⟨φ.injective, fun x ↦ by
    obtain ⟨y, hy⟩ := h₂ x
    exact ⟨y, (algebraMap K K').injective ((h₁ y).choose_spec.trans hy)⟩⟩

/-- The defining property of the Frobenius isomorphism: `y ↦ y^{p^m}`. -/
theorem algebraMap_frobeniusTwistEquiv [Algebra K K'] {p : ℕ} [ExpChar K' p] (m : ℕ)
    (h₁ : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ p ^ m)
    (h₂ : ∀ x : K, ∃ y : K', y ^ p ^ m = algebraMap K K' x) (y : K') :
    algebraMap K K' (frobeniusTwistEquiv m h₁ h₂ y) = y ^ p ^ m :=
  (h₁ y).choose_spec

/-- On the constants the Frobenius isomorphism is `c ↦ c^{p^m}`. -/
theorem frobeniusTwistEquiv_algebraMap [Algebra K K'] [IsScalarTower k K K'] {p : ℕ}
    [ExpChar K' p] (m : ℕ) (h₁ : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ p ^ m)
    (h₂ : ∀ x : K, ∃ y : K', y ^ p ^ m = algebraMap K K' x) (c : k) :
    frobeniusTwistEquiv m h₁ h₂ (algebraMap k K' c) = algebraMap k K (c ^ p ^ m) :=
  (algebraMap K K').injective (by
    rw [algebraMap_frobeniusTwistEquiv, ← map_pow, IsScalarTower.algebraMap_apply k K K'])

/-- **D3.3: a Frobenius twist has the same genus.** If `K' = K^{1/p^m}` over a perfect field `k`
of characteristic exponent `p`, that is, `y ↦ y^{p^m}` maps `K'` onto `K`, then
`g(K') = g(K)`. The Frobenius isomorphism `K' ≃+* K` is semilinear over the automorphism
`c ↦ c^{p^m}` of `k`. -/
theorem genus_eq_of_isFrobeniusTwist [Algebra K K'] [IsScalarTower k K K'] [PerfectField k]
    {p : ℕ} [ExpChar k p] (m : ℕ)
    (h₁ : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ p ^ m)
    (h₂ : ∀ x : K, ∃ y : K', y ^ p ^ m = algebraMap K K' x) :
    TauCeti.genus k K' = TauCeti.genus k K :=
  have : ExpChar K' p := expChar_of_injective_algebraMap (algebraMap k K').injective p
  genus_eq_of_ringEquiv (iterateFrobeniusEquiv k p m) (frobeniusTwistEquiv m h₁ h₂) fun c ↦ by
    rw [iterateFrobeniusEquiv_def]
    exact frobeniusTwistEquiv_algebraMap m h₁ h₂ c

/-- **D3.3: a Frobenius twist has the same `Pic⁰`**, so the same `p`-rank: over an
algebraically closed `k` of characteristic exponent `p`, if `y ↦ y^{p^m}` maps `K'` onto `K`,
then `Pic⁰(K') ≃+ Pic⁰(K)`. -/
theorem nonempty_pic0_addEquiv_of_isFrobeniusTwist [IsAlgClosed k]
    (hK : TauCeti.IsFunctionField k K) (hK' : TauCeti.IsFunctionField k K') [Algebra K K']
    [IsScalarTower k K K'] {p : ℕ} [ExpChar k p] (m : ℕ)
    (h₁ : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ p ^ m)
    (h₂ : ∀ x : K, ∃ y : K', y ^ p ^ m = algebraMap K K' x) :
    Nonempty (WeilPairing.Pic0 hK' ≃+ WeilPairing.Pic0 hK) :=
  have : ExpChar K' p := expChar_of_injective_algebraMap (algebraMap k K').injective p
  nonempty_pic0_addEquiv hK hK' (iterateFrobeniusEquiv k p m) (frobeniusTwistEquiv m h₁ h₂)
    fun c ↦ by
      rw [iterateFrobeniusEquiv_def]
      exact frobeniusTwistEquiv_algebraMap m h₁ h₂ c

end Frobenius

end SectionConjecture.Curves
