import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Flat local extensions with a given residue field extension

See [EGA 0_III, Proposition 10.3.1]; here the residue field extension is finite.
-/

open TensorProduct IsLocalRing Polynomial

universe u

namespace SectionConjecture.Standard.ConnectedFibres

/-- A finite field extension of the residue field of a Noetherian local ring `A` embeds into the
residue field of a flat local Noetherian `A`-algebra. -/
theorem exists_flat_local_of_finset {K : Type u} [Field K] (s : Finset K) :
    ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra A K]
      [IsLocalHom (algebraMap A K)] (_ : ∀ x ∈ s, IsIntegral A x)
      (_ : Algebra.adjoin A (s : Set K) = ⊤),
      ∃ (A' : Type u) (_ : CommRing A') (_ : IsLocalRing A') (_ : IsNoetherianRing A')
        (_ : Algebra A A') (_ : Module.Flat A A') (_ : IsLocalHom (algebraMap A A'))
        (φ : K →+* ResidueField A'),
          ∀ a, φ (algebraMap A K a) = residue A' (algebraMap A A' a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro A _ _ _ _ _ _ h
    have hs : Function.Surjective (algebraMap A K) := by
      rw [Finset.coe_empty, Algebra.adjoin_empty] at h
      exact Algebra.surjective_algebraMap_iff.mpr h.symm
    have hker : RingHom.ker (algebraMap A K) = maximalIdeal A :=
      (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hs))
    let e : A ⧸ RingHom.ker (algebraMap A K) ≃+* K := RingHom.quotientKerEquivOfSurjective hs
    refine ⟨A, _, inferInstance, inferInstance, Algebra.id A, inferInstance,
      ⟨fun _ h => h⟩, (Ideal.quotEquivOfEq hker).toRingHom.comp e.symm.toRingHom, fun a => ?_⟩
    have : e.symm (algebraMap A K a) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq]; rfl
    change Ideal.quotEquivOfEq hker (e.symm (algebraMap A K a)) = _
    rw [this]
    rfl
  | insert x s hx ih =>
    intro A _ _ _ _ _ hint h
    have hmK (a : A) (ha : a ∈ maximalIdeal A) : algebraMap A K a = 0 := by
      by_contra h0
      exact ha (isUnit_of_map_unit (algebraMap A K) a (IsUnit.mk0 _ h0))
    -- a monic polynomial whose reduction is the minimal polynomial of `x`
    have hxi : IsIntegral A x := hint x (Finset.mem_insert_self x s)
    let ψ : ResidueField A →+* K := IsLocalRing.ResidueField.lift (algebraMap A K)
    let : Algebra (ResidueField A) K := ψ.toAlgebra
    have : IsScalarTower A (ResidueField A) K := .of_algebraMap_eq fun _ => rfl
    have hxi' : IsIntegral (ResidueField A) x := hxi.tower_top
    obtain ⟨P, hP, -, hPm⟩ := lifts_and_natDegree_eq_and_monic
      (f := residue A) (p := minpoly (ResidueField A) x)
      (map_surjective _ residue_surjective _) (minpoly.monic hxi')
    have hev (g : A[X]) : aeval x g = aeval x (g.map (residue A)) :=
      (aeval_map_algebraMap (ResidueField A) x g).symm
    have hPx : aeval x P = 0 := by rw [hev, hP, minpoly.aeval]
    let A₁ := AdjoinRoot P
    let f : A₁ →ₐ[A] K := AdjoinRoot.liftAlgHom P (Algebra.ofId A K) x hPx
    have hfr : f (AdjoinRoot.root P) = x := AdjoinRoot.liftAlgHom_root ..
    have : Module.Free A A₁ := hPm.free_adjoinRoot
    have : Module.Finite A A₁ := hPm.finite_adjoinRoot
    have hker : RingHom.ker f ≤ (maximalIdeal A).map (algebraMap A A₁) := by
      intro y hy
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
      have h1 : aeval x g = 0 := by
        rw [← hy, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, hfr]
      rw [hev] at h1
      have h2 := minpoly.dvd _ _ h1
      rw [← hP] at h2
      obtain ⟨q, hq⟩ := h2
      obtain ⟨q, rfl⟩ := map_surjective _ residue_surjective q
      have h3 : g - P * q ∈ (maximalIdeal A).map (C : A →+* A[X]) := by
        rw [Ideal.mem_map_C_iff]
        intro n
        have h4 : (g - P * q).map (residue A) = 0 := by
          rw [Polynomial.map_sub, Polynomial.map_mul, hq, sub_self]
        rw [← residue_eq_zero_iff, ← coeff_map, h4, coeff_zero]
      have h5 : AdjoinRoot.mk P g = AdjoinRoot.mk P (g - P * q) := by simp
      rw [h5]
      have := Ideal.mem_map_of_mem (AdjoinRoot.mk P) h3
      rwa [Ideal.map_map] at this
    have hM (M : Ideal A₁) (hM : M.IsMaximal) : M = RingHom.ker f := by
      have h1 : (maximalIdeal A).map (algebraMap A A₁) ≤ M := by
        rw [Ideal.map_le_iff_le_comap]
        exact (IsLocalRing.eq_maximalIdeal
          (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) M)).ge
      have h2 : (RingHom.ker f).IsMaximal := by
        have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
        refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) _ ?_
        convert maximalIdeal.isMaximal A
        refine le_antisymm (le_maximalIdeal (Ideal.IsPrime.ne_top (this.comap _))) fun a ha => ?_
        change f (algebraMap A A₁ a) = 0
        rw [f.commutes, hmK a ha]
      exact (h2.eq_of_le hM.ne_top (hker.trans h1)).symm
    have : Nontrivial A₁ := f.toRingHom.domain_nontrivial
    have : IsLocalRing A₁ := by
      obtain ⟨M, h⟩ := Ideal.exists_maximal A₁
      exact .of_unique_max_ideal ⟨M, h, fun N hN => (hM N hN).trans (hM M h).symm⟩
    have hmax : maximalIdeal A₁ = RingHom.ker f := hM _ inferInstance
    have : IsNoetherianRing A₁ := IsNoetherianRing.of_finite A A₁
    let : Algebra A₁ K := f.toRingHom.toAlgebra
    have t1 : IsScalarTower A A₁ K := .of_algebraMap_eq fun a => (f.commutes a).symm
    have : IsLocalHom (algebraMap A₁ K) := ⟨fun a ha => by
      by_contra h0
      have : a ∈ maximalIdeal A₁ := h0
      rw [hmax] at this
      exact ha.ne_zero this⟩
    obtain ⟨A', _, _, _, _, _, _, φ, hφ⟩ := ih A₁
      (fun y hy => (hint y (Finset.mem_insert_of_mem hy)).tower_top) (by
        rw [eq_top_iff]
        rintro y -
        have hy : y ∈ Algebra.adjoin A ((insert x s : Finset K) : Set K) := h ▸ Algebra.mem_top
        have hle : Algebra.adjoin A ((insert x s : Finset K) : Set K) ≤
            (Algebra.adjoin A₁ (s : Set K)).restrictScalars A := by
          rw [Algebra.adjoin_le_iff, Finset.coe_insert, Set.insert_subset_iff]
          refine ⟨?_, Algebra.subset_adjoin⟩
          have : algebraMap A₁ K (AdjoinRoot.root P) = x := hfr
          rw [← this]
          exact (Algebra.adjoin A₁ (s : Set K)).algebraMap_mem _
        exact hle hy)
    let : Algebra A A' := ((algebraMap A₁ A').comp (algebraMap A A₁)).toAlgebra
    have t2 : IsScalarTower A A₁ A' := .of_algebraMap_eq fun _ => rfl
    have hl : IsLocalHom (algebraMap A A₁) := inferInstance
    refine ⟨A', _, ‹_›, ‹_›, inferInstance, .trans A A₁ A', ?_, φ, fun a => ?_⟩
    · exact RingHom.isLocalHom_comp (algebraMap A₁ A') (algebraMap A A₁)
    · rw [IsScalarTower.algebraMap_apply A A₁ K, hφ, IsScalarTower.algebraMap_apply A A₁ A']

end SectionConjecture.Standard.ConnectedFibres
