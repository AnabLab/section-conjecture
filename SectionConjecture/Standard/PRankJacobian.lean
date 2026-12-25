import SectionConjecture.AbelianVarieties.SpecialMultiplication
import SectionConjecture.Standard.AbelJacobiTheorem
import SectionConjecture.Standard.GoodReductionValuations

/-!
# The `p`-rank of a function field and the `p`-torsion of its Jacobian

Inputs of `exists_smoothProjCurve_of_ringHom_bijective` (`Standard/ResidueCurves.lean`, #2210).
Let `L` be a function field over an algebraically closed field `k₂`, and `j : k₁ ≅ k₂`. The
`p`-rank `funFieldPRank p hL` is the `ℤ_p`-rank of `T_p Pic⁰(L)`. For a smooth projective curve
`C/k₁` with function field `L` (through `j`) and its Jacobian `J`, it is the `ℤ_p`-rank of
`T_p J`, and `J(k₁)` has no `p`-torsion when it vanishes:

* `nonempty_pic0_addEquiv_of_abelSum`: Abel sums that vanish on principal divisors (Abel) and
  map the degree-zero divisors onto `A` with the principal divisors as kernel (Jacobi) identify
  `Pic⁰(F)` with `A`.
* `divisorTransport`: a ring isomorphism `F ≅ F'` carrying the constants `k` onto `k'` moves
  places, preserving degrees (`degree_divisorTransport`) and principal divisors
  (`divisorTransport_principal`).
* `JacobianData.nonempty_pic0_addEquiv`: for a curve `X` over an algebraically closed field `k`
  with function field `F`, Abel's theorem and Jacobi inversion (`JacobianData.abel_jacobi`)
  identify `Pic⁰(F')` with `J(k)`, for every function field `F' ≅ F` over `k' ≅ k`.
* `SAV.AbVar.card_tateModuleLevel`: over an algebraically closed field, `#A[p^n] = (p^n)^r`
  with `r` the `ℤ_p`-rank of `T_p A`, in every characteristic. So rank `0` means no `p`-torsion
  (`SAV.AbVar.eq_zero_of_nsmul_eq_zero_of_finrank_tateModule_eq_zero`).

`AbelIso.equiv` (`Standard/TatePairing.lean`) also identifies `Pic⁰(F)` with `A` from Abel data.
This file does not import it: `TatePairing` brings in Galois cohomology and local fields, and
with these instances in scope `PartI/UniformTrace.lean`, which imports this file through
`Standard/ResidueCurves.lean`, no longer finds `Algebra.IsSeparable ℚ_[p] E` in time.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.Divisor TauCeti.AlgebraicGeometry
open SectionConjecture.WeilPairing SectionConjecture.AbelKummer
open scoped TensorProduct

/-! ### `Pic⁰` from Abel sums -/

/-- **`Pic⁰(F)` from Abel sums.** Let `α` map the places of `F/k` to an abelian group `A`. If the
sums `∑ n_P α(P)` vanish on principal divisors (Abel's theorem), and on degree-zero divisors have
only principal divisors in their kernel and are onto `A` (Jacobi inversion), then they induce an
isomorphism `Pic⁰(F) ≅ A`. -/
theorem nonempty_pic0_addEquiv_of_abelSum {k F : Type} [Field k] [Field F] [Algebra k F]
    {hF : IsFunctionField k F} {A : Type*} [AddCommGroup A] (α : TauCeti.Place k F → A)
    (h₁ : ∀ f : Fˣ, abelSum α (principal hF f) = 0)
    (h₂ : ∀ D : TauCeti.Divisor k F, degree D = 0 → abelSum α D = 0 →
      ∃ f : Fˣ, principal hF f = D)
    (h₃ : ∀ a : A, ∃ D : TauCeti.Divisor k F, degree D = 0 ∧ abelSum α D = a) :
    Nonempty (Pic0 hF ≃+ A) := by
  let s : (degree (k := k) (F := F)).ker →+ A :=
    (abelSum α).comp (degree (k := k) (F := F)).ker.subtype
  have hker : (degreeZeroClassHom hF).ker ≤ s.ker := fun D hD ↦ by
    obtain ⟨f, hf⟩ := (degreeZeroClassHom_eq_zero_iff hF).1 hD
    change abelSum α D = 0
    rw [← hf, h₁]
  let ψ : Pic0 hF →+ A :=
    (degreeZeroClassHom hF).liftOfSurjective (degreeZeroClassHom_surjective hF) ⟨s, hker⟩
  have hψ (D : (degree (k := k) (F := F)).ker) : ψ (degreeZeroClassHom hF D) = abelSum α D :=
    (degreeZeroClassHom hF).liftOfRightInverse_comp_apply _ _ _ D
  refine ⟨AddEquiv.ofBijective ψ ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun a ↦ ?_⟩⟩
  · obtain ⟨D, rfl⟩ := degreeZeroClassHom_surjective hF x
    rw [hψ] at hx
    exact (degreeZeroClassHom_eq_zero_iff hF).2 (h₂ D D.2 hx)
  · obtain ⟨D, hD, rfl⟩ := h₃ a
    exact ⟨degreeZeroClassHom hF ⟨D, hD⟩, hψ ⟨D, hD⟩⟩

/-! ### Divisors along a change of constants -/

section Transport

variable {k k' F F' : Type} [Field k] [Field k'] [Field F] [Field F'] [Algebra k F]
  [Algebra k' F'] (σ : k ≃+* k') (τ : F ≃+* F')
  (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c))

/-- **Transport of divisors** along a ring isomorphism `τ : F ≃+* F'` that carries the constants
`k` onto `k'` along `σ`: the place `P` of `F/k` goes to the place `v_P ∘ τ⁻¹` of `F'/k'`
(`TauCeti.Place.equivOfRingEquiv`). For `k = k'` this is `AbelKummer.transport`. -/
def divisorTransport : TauCeti.Divisor k F ≃+ TauCeti.Divisor k' F' :=
  Finsupp.domCongr (TauCeti.Place.equivOfRingEquiv σ τ h)

/-- Transport sends a single place to its image, with the same multiplicity. -/
theorem divisorTransport_single (P : TauCeti.Place k F) (n : ℤ) :
    divisorTransport σ τ h (Finsupp.single P n) =
      Finsupp.single (TauCeti.Place.equivOfRingEquiv σ τ h P) n :=
  Finsupp.equivMapDomain_single _ P n

/-- Transport preserves degrees, because it preserves the degrees of places. -/
theorem degree_divisorTransport (D : TauCeti.Divisor k F) :
    degree (divisorTransport σ τ h D) = degree D := by
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero, degree_zero, degree_zero]
  | add D E hD hE => rw [map_add, degree_add, degree_add, hD, hE]
  | single P n =>
    rw [divisorTransport_single, degree_single, degree_single,
      TauCeti.Place.degree_equivOfRingEquiv]

/-- **Transport of principal divisors**: `τ_* (div z) = div (τ z)`. -/
theorem divisorTransport_principal (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (z : Fˣ) :
    divisorTransport σ τ h (principal hF z) = principal hF' (Units.map (τ : F →* F') z) := by
  refine WeilDivisor.ext fun Q ↦ ?_
  obtain ⟨P, rfl⟩ := (TauCeti.Place.equivOfRingEquiv σ τ h).surjective Q
  have hz : ((Units.map (τ : F →* F') z : F'ˣ) : F') = τ z := rfl
  change (principal hF z).coeff ((TauCeti.Place.equivOfRingEquiv σ τ h).symm
    (TauCeti.Place.equivOfRingEquiv σ τ h P)) = _
  rw [Equiv.symm_apply_apply, coeff_principal, coeff_principal, hz,
    TauCeti.Place.ord_equivOfRingEquiv, τ.symm_apply_apply]

/-- The Abel sum of a transported divisor is the Abel sum of the transported Abel map. -/
theorem abelSum_divisorTransport {A : Type*} [AddCommGroup A] (α : TauCeti.Place k' F' → A)
    (D : TauCeti.Divisor k F) :
    abelSum α (divisorTransport σ τ h D) =
      abelSum (fun P ↦ α (TauCeti.Place.equivOfRingEquiv σ τ h P)) D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single P n => rw [divisorTransport_single, abelSum_single, abelSum_single]

end Transport

/-! ### Abel–Jacobi over an algebraically closed field -/

open ConstantExtension in
/-- **`Pic⁰` is the group of points of the Jacobian.** Let `X` be a curve over an algebraically
closed field `k`, with generic point `ξ : Spec F → X` (a flat monomorphism) and a Jacobian `𝒥`.
Let `τ : F ≅ F'` be a ring isomorphism carrying `k` onto the constants `k'` of a function field
`F'` along `σ : k ≅ k'`. Then `Pic⁰(F') ≅ J(k)`.

Abel's theorem and Jacobi inversion (`JacobianData.abel_jacobi`, with `E = L = F`, as in
`PicardDivisible.exists_principal_eq_sub_nsmul`) give Abel sums on the places of `F` that identify
`Pic⁰(F)` with `J(k)` (J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, Springer
1986, Theorem 1.1). Read on the places of `F'` through `τ`, they identify `Pic⁰(F')` with `J(k)`
(`nonempty_pic0_addEquiv_of_abelSum`). -/
theorem _root_.SectionConjecture.JacobianData.nonempty_pic0_addEquiv {k k' F F' : Type}
    [Field k] [IsAlgClosed k] [Field k'] [Field F] [Algebra k F] [Field F'] [Algebra k' F']
    {X : SmoothProjCurve k} (𝒥 : JacobianData k X) (ξ : SAV.spec k F ⟶ X.toOver)
    (hflat : Flat ξ.left) (hmono : Mono ξ.left) (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) :
    Nonempty (Pic0 hF' ≃+ (ofTC 𝒥.J).Point k) := by
  let _ : Algebra (k ⊗[k] F) F := (Algebra.TensorProduct.lid k F).toRingHom.toAlgebra
  have hlid (z : k ⊗[k] F) : algebraMap (k ⊗[k] F) F z = Algebra.TensorProduct.lid k F z := rfl
  have : IsScalarTower k (k ⊗[k] F) F :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := k ⊗[k] F) (A := F) fun c ↦ by
      rw [hlid, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.lid_tmul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_self, RingHom.id_apply]
  have hbij : Function.Bijective (algebraMap (k ⊗[k] F) F) :=
    (Algebra.TensorProduct.lid k F).bijective
  have : IsDomain (k ⊗[k] F) :=
    (Algebra.TensorProduct.lid k F).toMulEquiv.isDomain
  have : IsFractionRing (k ⊗[k] F) F :=
    IsLocalization.of_le_isUnit_of_bijective (fun _ ⟨y, hy, hxy⟩ ↦ by
      rw [← hxy]
      refine (isUnit_iff_ne_zero.mpr ?_)
      rw [Ne, ← map_zero (algebraMap (k ⊗[k] F) F), hbij.injective.eq_iff]
      exact nonZeroDivisors.ne_zero hy) hbij
  obtain ⟨R₀⟩ := TauCeti.Place.nonempty hF
  obtain ⟨h₁, h₂, h₃⟩ := 𝒥.abel_jacobi ξ hflat hmono hF
    (X.rationalPointOfSpec (tensorCentre ξ hF R₀))
  set α := fun R : TauCeti.Place k F ↦ abelValue (ofTC 𝒥.J)
    (𝒥.abelJacobi k (X.rationalPointOfSpec (tensorCentre ξ hF R₀))) (AlgHom.id k k)
    (tensorCentre ξ hF R)
  have hα (D : TauCeti.Divisor k F) :
      abelSum (fun Q ↦ α ((TauCeti.Place.equivOfRingEquiv σ τ h).symm Q))
        (divisorTransport σ τ h D) = abelSum α D := by
    rw [abelSum_divisorTransport]
    simp only [Equiv.symm_apply_apply]
  refine nonempty_pic0_addEquiv_of_abelSum
    (fun Q ↦ α ((TauCeti.Place.equivOfRingEquiv σ τ h).symm Q)) (fun f ↦ ?_)
    (fun D hD h0 ↦ ?_) fun a ↦ ?_
  · have hf : Units.map (τ : F →* F') (Units.map (τ.symm : F' →* F) f) = f :=
      Units.ext (τ.apply_symm_apply (f : F'))
    rw [← hf, ← divisorTransport_principal σ τ h hF hF', hα, h₁]
  · obtain ⟨D₀, rfl⟩ := (divisorTransport σ τ h).surjective D
    rw [degree_divisorTransport] at hD
    rw [hα] at h0
    obtain ⟨f, hf⟩ := h₂ D₀ hD h0
    exact ⟨Units.map (τ : F →* F') f, by rw [← divisorTransport_principal σ τ h hF hF', hf]⟩
  · obtain ⟨D₀, hD, ha⟩ := h₃ a
    exact ⟨divisorTransport σ τ h D₀, by rw [degree_divisorTransport, hD], by rw [hα, ha]⟩

/-! ### The `p`-torsion of an abelian variety over an algebraically closed field -/

section Torsion

variable {k : Type} [Field k] [IsAlgClosed k] (A : SAV.AbVar k) (p : ℕ) [Fact p.Prime]

open scoped MonObj in
/-- **The `p^n`-torsion of an abelian variety over an algebraically closed field `k`** has
`(p^n)^r` points, where `r` is the `ℤ_p`-rank of `T_p A`, in every characteristic. The count
`(p^n)^r` for one `r` is `AV.card_pow_torsion_geometric` (D. Mumford, *Abelian Varieties*, §15,
and §4, Application 2), and `r` is the rank (`TauCeti.TateModule.finrank_eq_of_natCard`). -/
theorem _root_.SAV.AbVar.card_tateModuleLevel (n : ℕ) :
    Nat.card (TateModuleLevel p (A.Point k) n) =
      (p ^ n) ^ Module.finrank ℤ_[p] (TateModule p (A.Point k)) := by
  have : Smooth A.sch.hom :=
    @smooth_of_grpObj k _ _ A.sch.hom inferInstance (inferInstanceAs (GrpObj A.sch))
      inferInstance
  have : GeometricallyConnected A.sch.hom :=
    ⟨fun _ _ y _ fst snd h ↦ by
      have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := A.sch.hom) y fst snd h
      infer_instance⟩
  obtain ⟨r, hr⟩ :=
    AV.card_pow_torsion_geometric A.sch (Spec.map (CommRingCat.ofHom (algebraMap k k))) p
  have hcard (n : ℕ) : Nat.card (TateModuleLevel p (A.Point k) n) = (p ^ n) ^ r :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ AddSubgroup.torsionBy.nsmul_iff)).trans
      (hr n)
  rw [TateModule.finrank_eq_of_natCard hcard, hcard]

/-- **An abelian variety whose Tate module has rank `0` has no `p`-torsion** over an
algebraically closed field: `A[p](k)` has `p^0 = 1` point (`SAV.AbVar.card_tateModuleLevel`). -/
theorem _root_.SAV.AbVar.eq_zero_of_nsmul_eq_zero_of_finrank_tateModule_eq_zero
    (h : Module.finrank ℤ_[p] (TateModule p (A.Point k)) = 0) {x : A.Point k}
    (hx : p • x = 0) : x = 0 := by
  have : Subsingleton (TateModuleLevel p (A.Point k) 1) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [A.card_tateModuleLevel, h, pow_zero])).1
  have hx' : x ∈ AddSubgroup.torsionBy (A.Point k) ((p ^ 1 : ℕ) : ℤ) :=
    AddSubgroup.torsionBy.nsmul_iff.mpr (by rwa [pow_one])
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx'⟩ : TateModuleLevel p (A.Point k) 1) 0)

end Torsion

end SectionConjecture.Standard
