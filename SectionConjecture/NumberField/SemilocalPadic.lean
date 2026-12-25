import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.Ideal.PrimesOver
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# The semi-local decomposition `E ⊗_ℚ ℚ_ℓ ≅ ∏_{u ∣ ℓ} E_u`

Let `L/K` be an extension of number fields and `v` a finite place of `K`. The semi-local map
`K_v ⊗_K L → ∏_{w ∣ v} L_w`, `a ⊗ x ↦ (a x)_w`, is an isomorphism (J. Neukirch, *Algebraic
Number Theory*, Springer, 1999, Chapter II, Proposition (8.3)). It is onto because `L` is dense
in the product (weak approximation) and the image is a finite-dimensional, hence closed,
`K_v`-subspace; it is one-to-one because both sides have dimension `[L : K]` over `K_v`, as
`∑_{w ∣ v} [L_w : K_v] = ∑_{w ∣ v} e_w f_w = [L : K]`.

This is TauCeti's `TauCeti.semilocalEquiv` (`TauCeti/NumberTheory/NumberField/LocalGlobal/
Semilocal/Basic.lean`), with its proofs. That module cannot be imported here: it imports
`TauCeti.NumberTheory.NumberField.LocalGlobal.Completion`, which does not compile with our Mathlib
(`AlgHom.toRingHom_injective` is unknown) and is not covered by `scripts/TauCeti-compat.patch`.
The two instances it takes from that module are `isScalarTower_adicCompletion` and
`continuousSMul_adicCompletion` below.

For `K = ℚ`, `v = ℓ` and `ℚ_ℓ` in place of the completion of `ℚ` at `ℓ`
(`Padic.adicCompletionEquiv`), this gives `padicSemilocalEquiv`: `E ⊗_ℚ ℚ_ℓ ≅ ∏_{u ∣ ℓ} E_u` as
`E`-algebras, with `e ⊗ x ↦ (e x)_u` (`padicSemilocalEquiv_tmul`), where `ℚ_ℓ → E_u` is the
continuous map `padicToCompletion`. It is the identification `B(ℚ_ℓ) = ∏_{v ∣ ℓ} F_b(K_v)` of
draft Theorem 7.5 (layerfinite.tex l.243–244). `liesOver_padicPrime_of_norm_lt_one` says that a
finite place at which `ℓ` has absolute value less than one lies over `ℓ`.
-/

noncomputable section

open IsDedekindDomain NumberField Module
open scoped TensorProduct NumberField AdicCompletionExtension

namespace SectionConjecture.Semilocal

open IsDedekindDomain.HeightOneSpectrum

/-! ### The semi-local decomposition -/

section Semilocal

variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K))

/-- `K → K_v → L_w` is `K → L → L_w`, for the completion map `K_v → L_w` at `w ∣ v`. -/
theorem isScalarTower_adicCompletion (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] :
    IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [algebraMap_adicCompletionExtensionAlgebra]
    exact (v.adicCompletionExtension_coe K L w x).symm

/-- Scalar multiplication by `K_v` on `L_w` is continuous, for `w ∣ v`. -/
theorem continuousSMul_adicCompletion (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] :
    ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) := by
  apply continuousSMul_of_algebraMap
  rw [algebraMap_adicCompletionExtensionAlgebra]
  exact v.continuous_adicCompletionExtension K L w

attribute [local instance] isScalarTower_adicCompletion continuousSMul_adicCompletion

/-- The semi-local map `K_v ⊗_K L → ∏_{w ∣ v} L_w`, `a ⊗ x ↦ (a x)_w`. -/
def semilocalHom :
    v.adicCompletion K ⊗[K] L →ₐ[v.adicCompletion K]
      ((w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) →
        w.1.adicCompletion L) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (AlgHom.pi fun w ↦ IsScalarTower.toAlgHom K L (w.1.adicCompletion L))
    fun _ _ ↦ .all _ _

variable {L v}

/-- The semi-local map on a pure tensor. -/
theorem semilocalHom_tmul (a : v.adicCompletion K) (x : L)
    (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) :
    semilocalHom L v (a ⊗ₜ x) w =
      algebraMap (v.adicCompletion K) (w.1.adicCompletion L) a *
        algebraMap L (w.1.adicCompletion L) x := by
  simp [semilocalHom]

variable (L v)

omit [NumberField K] in
/-- **Weak approximation above `v`**: `L` is dense in `∏_{w ∣ v} L_w`. -/
theorem denseRange_algebraMap_pi_liesOver :
    DenseRange fun (x : L) (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) ↦
      algebraMap L (w.1.adicCompletion L) x := by
  let S := (Set.finite_coe_iff.mp (finite_liesOver (𝓞 L) v)).toFinset
  have hS {w : HeightOneSpectrum (𝓞 L)} : w ∈ S ↔ w.asIdeal.LiesOver v.asIdeal :=
    Set.Finite.mem_toFinset _
  let e : {w : HeightOneSpectrum (𝓞 L) // w ∈ S} ≃
      {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} :=
    Equiv.subtypeEquivRight fun w ↦ hS (w := w)
  -- Weak approximation is stated for the places of a `Finset`, with a (here empty) family of
  -- infinite places; reindex its product along `S ≃ {w ∣ v}`.
  let Φ : (((w : {w // w ∈ S}) → w.1.adicCompletion L) ×
      ((u : {u : InfinitePlace L // u ∈ (∅ : Finset (InfinitePlace L))}) → u.1.Completion)) ≃ₜ
      ((w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) →
        w.1.adicCompletion L) :=
    (Homeomorph.prodUnique _ _).trans
      (Homeomorph.piCongrLeft
        (Y := fun w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} ↦
          w.1.adicCompletion L) e)
  exact Φ.surjective.denseRange.comp
    (TauCeti.GlobalNumberFields.weakApproximation_denseRange S ∅) Φ.continuous

open scoped Valued in
/-- The semi-local map is onto: its image is a finite-dimensional, hence closed, `K_v`-subspace
containing the dense image of `L`. -/
theorem semilocalHom_surjective : Function.Surjective (semilocalHom L v) := by
  let s := LinearMap.range (semilocalHom L v).toLinearMap
  have hs : Set.range (fun (x : L) (w : {w : HeightOneSpectrum (𝓞 L) //
      w.asIdeal.LiesOver v.asIdeal}) ↦ algebraMap L (w.1.adicCompletion L) x) ⊆ s := by
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, funext fun w ↦ by simp [semilocalHom_tmul]⟩
  intro y
  exact s.closed_of_finiteDimensional.closure_subset_iff.mpr hs
    (denseRange_algebraMap_pi_liesOver L v y)

attribute [local instance] Fintype.ofFinite in
/-- **The local degrees above `v` add up to the global degree**:
`∑_{w ∣ v} [L_w : K_v] = ∑_{w ∣ v} e_w f_w = [L : K]`. -/
theorem sum_finrank_adicCompletion_eq_finrank :
    ∑ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
        finrank (v.adicCompletion K) (w.1.adicCompletion L) = finrank K L := by
  let _ : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
    Fintype.ofEquiv _ (liesOverEquivPrimesOver (𝓞 L) v)
  calc ∑ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
          finrank (v.adicCompletion K) (w.1.adicCompletion L)
      = ∑ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
          w.1.asIdeal.ramificationIdx (𝓞 K) * w.1.asIdeal.inertiaDeg (𝓞 K) :=
        Finset.sum_congr rfl fun w _ ↦
          have _ : Finite (𝓞 L ⧸ w.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.1.ne_bot
          finrank_adicCompletion v w.1
    _ = ∑ Q : v.asIdeal.primesOver (𝓞 L),
          (Q : Ideal (𝓞 L)).ramificationIdx (𝓞 K) * (Q : Ideal (𝓞 L)).inertiaDeg (𝓞 K) :=
        Fintype.sum_equiv (liesOverEquivPrimesOver (𝓞 L) v) _ _ fun w ↦ by
          rw [liesOverEquivPrimesOver_apply]
    _ = finrank (𝓞 K) (𝓞 L) := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
    _ = finrank K L := (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm

attribute [local instance] Fintype.ofFinite in
/-- The semi-local map is one-to-one: it is onto, between `K_v`-spaces of dimension `[L : K]`. -/
theorem semilocalHom_injective : Function.Injective (semilocalHom L v) := by
  have hdim : finrank (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) =
      finrank (v.adicCompletion K)
        ((w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) →
          w.1.adicCompletion L) := by
    rw [finrank_pi_fintype, finrank_baseChange, sum_finrank_adicCompletion_eq_finrank]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (semilocalHom L v).toLinearMap)).2 (semilocalHom_surjective L v)

end Semilocal

/-! ### The `ℓ`-adic case -/

section Padic

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The rational prime `ℓ`, as an element of `Nat.Primes`. -/
abbrev natPrime : Nat.Primes :=
  ⟨ℓ, Fact.out⟩

/-- The prime of `𝓞 ℚ` above the rational prime `ℓ`. -/
abbrev padicPrime : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm (natPrime ℓ)

/-- The prime `padicPrime ℓ` of `𝓞 ℚ` is generated by `ℓ`. -/
theorem natGenerator_padicPrime : Rat.HeightOneSpectrum.natGenerator (padicPrime ℓ) = ℓ :=
  congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)

/-- **A finite place at which `ℓ` is small lies over `ℓ`**: if `‖ℓ‖ < 1` in the completion `K_w`
of a number field `K` at a finite place `w`, then `w ∣ ℓ`. -/
theorem liesOver_padicPrime_of_norm_lt_one {K : Type*} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (hw : ‖(ℓ : w.adicCompletion K)‖ < 1) :
    w.asIdeal.LiesOver (padicPrime ℓ).asIdeal := by
  have hmem : (ℓ : 𝓞 K) ∈ w.asIdeal := by
    rw [← FinitePlace.norm_lt_one_iff_mem K w]
    simpa using hw
  refine ⟨Ideal.IsMaximal.eq_of_le (padicPrime ℓ).isMaximal Ideal.IsPrime.ne_top' ?_⟩
  rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (padicPrime ℓ).asIdeal,
    Rat.HeightOneSpectrum.absNorm_asIdeal, natGenerator_padicPrime, Ideal.span_le,
    Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap, map_natCast]
  exact hmem

variable (E : Type*) [Field E] [NumberField E]

/-- The completion map `ℚ_ℓ → E_u` at a place `u ∣ ℓ` of `E`: `ℚ_ℓ ≅ ℚ_{(ℓ)}`
(`Padic.adicCompletionEquiv`) followed by the completion map `ℚ_{(ℓ)} → E_u`. -/
def padicToCompletion
    (u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver (padicPrime ℓ).asIdeal}) :
    ℚ_[ℓ] →+* u.1.adicCompletion E :=
  -- The `ℚ`-algebra structure of the completion is the one of `Padic.adicCompletionEquiv`, not
  -- `DivisionRing.toRatAlgebra`.
  letI : Algebra ℚ ((padicPrime ℓ).adicCompletion ℚ) :=
    @instAlgebraAdicCompletion (𝓞 ℚ) _ _ ℚ ℚ _ _ _ _ (padicPrime ℓ) (Algebra.id ℚ)
  (adicCompletionExtension ℚ E (padicPrime ℓ) u.1).comp
    (Padic.adicCompletionEquiv (𝓞 ℚ) (natPrime ℓ)).toAlgEquiv.toRingEquiv.toRingHom

/-- The completion map `ℚ_ℓ → E_u` is continuous. -/
theorem continuous_padicToCompletion
    (u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver (padicPrime ℓ).asIdeal}) :
    Continuous (padicToCompletion ℓ E u) := by
  let : Algebra ℚ ((padicPrime ℓ).adicCompletion ℚ) :=
    @instAlgebraAdicCompletion (𝓞 ℚ) _ _ ℚ ℚ _ _ _ _ (padicPrime ℓ) (Algebra.id ℚ)
  exact (continuous_adicCompletionExtension ℚ E (padicPrime ℓ) u.1).comp
    (Padic.adicCompletionEquiv (𝓞 ℚ) (natPrime ℓ)).continuous

/-- **The semi-local decomposition at `ℓ`**: `E ⊗_ℚ ℚ_ℓ ≅ ∏_{u ∣ ℓ} E_u` as `E`-algebras, by
`e ⊗ x ↦ (e x)_u` (`padicSemilocalEquiv_tmul`), through `ℚ_ℓ ≅ ℚ_{(ℓ)}`
(`Padic.adicCompletionEquiv`) and `semilocalHom`. -/
def padicSemilocalEquiv :
    E ⊗[ℚ] ℚ_[ℓ] ≃ₐ[E]
      ((u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver (padicPrime ℓ).asIdeal}) →
        u.1.adicCompletion E) :=
  -- The `ℚ`-algebra structure of the completion is the one of `Padic.adicCompletionEquiv` and
  -- `semilocalHom`, not `DivisionRing.toRatAlgebra`.
  letI : Algebra ℚ ((padicPrime ℓ).adicCompletion ℚ) :=
    @instAlgebraAdicCompletion (𝓞 ℚ) _ _ ℚ ℚ _ _ _ _ (padicPrime ℓ) (Algebra.id ℚ)
  AlgEquiv.ofRingEquiv
    (f := ((Algebra.TensorProduct.comm ℚ E ℚ_[ℓ]).trans
      (Algebra.TensorProduct.congr (Padic.adicCompletionEquiv (𝓞 ℚ) (natPrime ℓ)).toAlgEquiv
        AlgEquiv.refl)).toRingEquiv.trans
      (AlgEquiv.ofBijective (semilocalHom E (padicPrime ℓ))
        -- As in TauCeti's `semilocalEquiv`: without `show`, the pair elaborates at the unfolded
        -- conjunction, and `rw` then fails on `AlgEquiv.ofBijective_apply`.
        (show Function.Bijective (semilocalHom E (padicPrime ℓ)) from
          ⟨semilocalHom_injective E _, semilocalHom_surjective E _⟩)).toRingEquiv)
    fun e ↦ funext fun u ↦ by
      simp only [RingEquiv.coe_trans, AlgEquiv.coe_ringEquiv, Function.comp_apply,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        AlgEquiv.trans_apply, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.refl_toAlgHom, AlgHom.id_apply,
        Pi.algebraMap_apply]
      rw [AlgEquiv.ofBijective_apply, semilocalHom_tmul, map_one, one_mul]

/-- `padicSemilocalEquiv` on a pure tensor: `e ⊗ x ↦ (e x)_u`, through the completion map
`ℚ_ℓ → E_u` (`padicToCompletion`). -/
theorem padicSemilocalEquiv_tmul (e : E) (x : ℚ_[ℓ])
    (u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver (padicPrime ℓ).asIdeal}) :
    padicSemilocalEquiv ℓ E (e ⊗ₜ x) u =
      algebraMap E (u.1.adicCompletion E) e * padicToCompletion ℓ E u x := by
  let : Algebra ℚ ((padicPrime ℓ).adicCompletion ℚ) :=
    @instAlgebraAdicCompletion (𝓞 ℚ) _ _ ℚ ℚ _ _ _ _ (padicPrime ℓ) (Algebra.id ℚ)
  simp only [padicSemilocalEquiv, AlgEquiv.ofRingEquiv_apply,
    RingEquiv.coe_trans, AlgEquiv.coe_ringEquiv, Function.comp_apply, AlgEquiv.trans_apply,
    Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply]
  rw [AlgEquiv.ofBijective_apply, semilocalHom_tmul, algebraMap_adicCompletionExtensionAlgebra,
    mul_comm]
  rfl

end Padic

end SectionConjecture.Semilocal
