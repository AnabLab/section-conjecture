import Mathlib
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates

/-!
# Decomposition groups at odd places

The density step of draft Lemma 8.1 (`lem:avoid`) in the form needed in
Lemma 9.3 (`lem:fibre`). We transfer the density of geometric Frobenius
elements to an arbitrary algebraic closure of a number field.
-/

set_option autoImplicit false

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Pointwise OAI.NumberTheory.Transcendence.Arith.Local

namespace SectionConjecture

/-- The prime `p` remains a nonunit in the pullback of the `p`-adic valuation ring,
so the residue field has characteristic `p`. -/
private theorem ringChar_comap_integers {L : Type} [Field L] {p : ℕ} [Fact p.Prime]
    (j : L →+* Qpbar p) :
    ringChar (IsLocalRing.ResidueField ((integers (Qpbar p)).comap j)) = p := by
  let V := (integers (Qpbar p)).comap j
  let f : V →+* integers (Qpbar p) :=
    (j.comp V.subtype).codRestrict (integers (Qpbar p)) fun x => x.property
  refine ringChar.eq (IsLocalRing.ResidueField V) p (C := ?_)
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (IsLocalRing.residue V), IsLocalRing.residue_eq_zero_iff]
  change ¬ IsUnit (p : V)
  intro h
  have hu := h.map f
  rw [map_natCast] at hu
  exact p_mem_maximalIdeal p (Qpbar p) hu

/-- A global automorphism induced by a local one stabilizes the pulled-back valuation ring. -/
private theorem mem_decompositionSubgroup_comap_integers {K L : Type} [Field K] [Field L]
    [Algebra K L] {p : ℕ} [Fact p.Prime] (j : L →+* Qpbar p) (σ : Gal(L/K)) (g : GQp p)
    (h : ∀ x, j (σ x) = g (j x)) :
    σ ∈ ValuationSubring.decompositionSubgroup K ((integers (Qpbar p)).comap j) := by
  rw [← inv_mem_iff, MulAction.mem_stabilizer_iff]
  ext x
  rw [ValuationSubring.mem_inv_pointwise_smul_iff, AlgEquiv.smul_def,
    ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_integers, mem_integers,
    h, norm_gqp_apply]

/-- The density of degree-one Frobenius elements in draft Lemma 8.1 (`lem:avoid`),
transported to an arbitrary algebraic closure of a number field. The residue
characteristic may satisfy any cofinite condition. -/
theorem dense_split_decomposition (K L : Type) [Field K] [NumberField K] [Field L]
    [Algebra K L] [IsAlgClosure K L] (P : Nat.Primes → Prop)
    (hp : ∀ᶠ p in Filter.cofinite, P p) :
    Dense {σ : Gal(L/K) | ∃ p : Nat.Primes, P p ∧ ∃ (j : L →+* Qpbar p),
      (∀ a : K, ∃ t : ℚ_[p.val], j (algebraMap K L a) = algebraMap ℚ_[p.val] (Qpbar p) t) ∧
      ringChar (IsLocalRing.ResidueField ((integers (Qpbar p)).comap j)) = p.val ∧
      σ ∈ ValuationSubring.decompositionSubgroup K ((integers (Qpbar p)).comap j)} := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let e := IsAlgClosure.equivOfAlgebraic ℚ K L qbar
  let f := qbar.val.comp (e.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K L))
  let K' := f.fieldRange
  have : NumberField K' := NumberField.of_ringEquiv K K' f.equivFieldRange.toRingEquiv
  -- Transport automorphisms fixing the complex image of K back along e.
  let φ (σ : GK K') : Gal(L/K) :=
    AlgEquiv.ofRingEquiv (f := ((e.trans σ.val).trans e.symm).toRingEquiv) fun x => by
      change e.symm (σ.val (e (algebraMap K L x))) = _
      rw [(mem_GK K').mp σ.property (e (algebraMap K L x)) ⟨x, rfl⟩, e.symm_apply_apply]
  have hφ (σ : GK K') (x : L) : e (φ σ x) = σ.val (e x) := e.apply_symm_apply _
  have hcont : Continuous φ := by
    refine continuous_krull_iff.mpr fun x _ σ => ?_
    have h := eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (e x)) σ.val
    filter_upwards [(continuous_subtype_val.tendsto σ).eventually h] with τ hτ
    exact e.injective ((hφ τ x).trans (hτ.trans (hφ σ x).symm))
  have hsurj : Function.Surjective φ := by
    intro g
    let τ : GQ := (e.symm.trans (g.restrictScalars ℚ)).trans e
    have hτ : τ ∈ GK K' := by
      refine (mem_GK K').mpr fun y hy => ?_
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp hy
      have he : e (algebraMap K L x) = y := Subtype.ext hx
      change e (g (e.symm y)) = y
      rw [← he, e.symm_apply_apply, g.commutes]
    refine ⟨⟨τ, hτ⟩, AlgEquiv.ext fun x => e.injective ?_⟩
    rw [hφ]
    change e (g (e.symm (e x))) = e (g x)
    rw [e.symm_apply_apply]
  refine hsurj.denseRange.dense_of_mapsTo hcont (FrobeniusDensity.assembled.dense K' P hp) ?_
  rintro σ ⟨p, hp', ι, hι, g, _, hg⟩
  let j := ι.comp e.toRingHom
  refine ⟨p, hp', j, ?_, ringChar_comap_integers j,
    mem_decompositionSubgroup_comap_integers j (φ σ) g ?_⟩
  · intro a
    have hmem := emb_mem_localField K' ι (e (algebraMap K L a)) ⟨a, rfl⟩
    rw [hι, IntermediateField.mem_bot] at hmem
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, ht.symm⟩
  · intro x
    change ι (e (φ σ x)) = g (ι (e x))
    rw [hφ, ← hg, resQ_apply]

/-- The union of the decomposition groups at places of odd residue characteristic is dense
in the absolute Galois group of a number field. This is the Chebotarev step of draft
Lemma 8.1 (`lem:avoid`) used in Lemma 9.3 (`lem:fibre`). -/
theorem dense_odd_decomposition (K L : Type) [Field K] [NumberField K] [Field L]
    [Algebra K L] [IsAlgClosure K L] :
    Dense {g : Gal(L/K) | ∃ V : ValuationSubring L,
      Odd (ringChar (IsLocalRing.ResidueField V)) ∧
      g ∈ ValuationSubring.decompositionSubgroup K V} := by
  have hp : ∀ᶠ p : Nat.Primes in Filter.cofinite, (p : ℕ) ≠ 2 :=
    Subtype.val_injective.tendsto_cofinite.eventually (Filter.eventually_cofinite_ne 2)
  refine (dense_split_decomposition K L _ hp).mono ?_
  rintro σ ⟨p, hp', j, -, hchar, hσ⟩
  exact ⟨_, hchar.symm ▸ p.property.odd_of_ne_two hp', hσ⟩

end SectionConjecture
