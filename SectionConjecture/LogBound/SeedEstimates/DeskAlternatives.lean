import SectionConjecture.LogBound.SeedEstimates.DeskList
import SectionConjecture.LogBound.GeneratingLine.GroundLift

/-!
# Finite desk alternatives on a single marking spread

The alternatives may use different embeddings of the same function field.
Place their coefficient fields in one algebraic closure, then register the
union of the finite presentations and the specified principal opens.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DeskList

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open TorusCharts.GenericData MvPolynomial

variable {Ω : Type} [Field Ω] [CharZero Ω]

open Polynomial in
/-- Use once for each alternative, with its own place of the generic field. -/
theorem lift_place {K : Type} [Field K] [Algebra K Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] (τ : K →+* ℂ) (F : IntermediateField ℚ ℂ)
    (alg : letI := τ.toAlgebra; ∀ z : F, IsAlgebraic K z.val) :
    ∃ (j : Ω →+* ℂ) (σ : F →+* Ω),
      (∀ x : K, j (algebraMap K Ω x) = τ x) ∧ ∀ z, j (σ z) = z.val := by
  letI := τ.toAlgebra
  let j : Ω →ₐ[K] ℂ := IsAlgClosed.lift
  have sub : F ≤ j.toRingHom.toRatAlgHom.fieldRange := by
    intro x hx
    obtain ⟨p, hp, he⟩ := alg ⟨x, hx⟩
    apply (IsAlgClosed.splits (p.map (algebraMap K Ω))).mem_range_of_isRoot
      (i := j.toRingHom) (Polynomial.map_ne_zero hp)
    rw [Polynomial.map_map, show j.toRingHom.comp (algebraMap K Ω) = algebraMap K ℂ from
      RingHom.ext j.commutes, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact he
  let e := j.toRingHom.toRatAlgHom.equivFieldRange
  let σ := e.symm.toAlgHom.comp (IntermediateField.inclusion sub)
  exact ⟨j.toRingHom, σ.toRingHom, j.commutes, fun z =>
    congrArg Subtype.val (e.apply_symm_apply (IntermediateField.inclusion sub z))⟩

private theorem from_generators {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B]
    (q : ℚ →+* B) (a : A →+* Ω) (b : B →+* Ω) (hb : Function.Injective b)
    (G : Finset A) (gen : Algebra.adjoin ℚ (G : Set A) = ⊤)
    (image : ∀ z ∈ G, a z ∈ Set.range b) :
    ∃ ι : A →+* B, ∀ z, b (ι z) = a z := by
  letI := q.toAlgebra
  let p := b.toRatAlgHom
  let u := a.toRatAlgHom
  have inc : Algebra.adjoin ℚ (G : Set A) ≤ p.range.comap u :=
    Algebra.adjoin_le fun z hz => image z hz
  rw [gen] at inc
  have mem (z : A) : u z ∈ p.range := inc (show z ∈ (⊤ : Subalgebra ℚ A) from trivial)
  let e := AlgEquiv.ofInjective p hb
  let f := u.codRestrict p.range mem
  exact ⟨(e.symm.toAlgHom.comp f).toRingHom, fun z =>
    congrArg Subtype.val (e.apply_symm_apply (f z))⟩

variable {I : Type} [Finite I] {F : I → IntermediateField ℚ ℂ}
    (D : ∀ i, Desk (F i)) (σ : ∀ i, F i →+* Ω) (S : ∀ i, Set (D i).A)

set_option maxHeartbeats 400000 in
/-- A single finite list suffices for every desk. The other variables and
tests may still be chosen freely. Apply to the reading of `separated_spread`. -/
theorem simultaneous (fin : ∀ i, (S i).Finite) :
    ∃ s : Set Ω, s.Finite ∧
      ∀ {A K B J : Type} [CommRing A] [Field K] [Algebra K Ω] [CommRing B]
        {ρ : A →+* K} {x : J → Ω} {base : A →+* B} {e : B →+* markingField K x}
        {tests : Set (MvPolynomial J A)} (q : ℚ →+* B)
        (v : TorusCharts.GenericData.Reading ρ x base e tests),
        (∀ z ∈ s, ∃ j, x j = z ∧ X j ∈ tests) →
        ∃ ι : ∀ i, (D i).A →+* B,
          (∀ i a, (e (ι i a) : Ω) = σ i ((D i).val a)) ∧
          ∀ i a, a ∈ S i → a ≠ 0 → IsUnit (ι i a) := by
  have generators (i : I) : ∃ G : Finset (D i).A,
      Algebra.adjoin ℚ (G : Set (D i).A) = ⊤ := by
    letI : Algebra.FiniteType ℚ (D i).A :=
      Algebra.FiniteType.trans (S := (D i).E) inferInstance inferInstance
    exact Algebra.FiniteType.out
  choose G gen using generators
  let a (i : I) := (σ i).comp (D i).val
  let s := ⋃ i, a i '' ((G i : Set (D i).A) ∪ S i)
  have fs : s.Finite := Set.finite_iUnion fun i =>
    (((G i).finite_toSet.union (fin i)).image _)
  refine ⟨s, fs, ?_⟩
  intro A K B J _ _ _ _ ρ x base e tests q v hits
  let b := TorusCharts.GenericData.Reading.ambient e
  have hb : Function.Injective b := v.ambient_injective
  have coord (j) : b (v.coord j) = x j := by
    simpa only [eval₂Hom_X', generic] using! v.ambient_eval (X j)
  have hit (i : I) (z : (D i).A) (hz : z ∈ (G i : Set (D i).A) ∪ S i) :
      ∃ j, x j = a i z ∧ X j ∈ tests :=
    hits _ (Set.mem_iUnion.mpr ⟨i, z, hz, rfl⟩)
  have image (i : I) (z : (D i).A) (hz : z ∈ G i) : a i z ∈ Set.range b := by
    obtain ⟨j, hj, _⟩ := hit i z (.inl hz)
    exact ⟨v.coord j, (coord j).trans hj⟩
  choose ι read using fun i => from_generators q (a i) b hb (G i) (gen i) (image i)
  refine ⟨ι, read, ?_⟩
  intro i z hz hn
  obtain ⟨j, hj, test⟩ := hit i z (.inr hz)
  have eq : ι i z = v.coord j := hb ((read i z).trans ((coord j).trans hj).symm)
  have nz : generic ρ x (X j) ≠ 0 := by
    rw [generic, eval₂Hom_X', hj]
    exact (map_ne_zero_iff _ (σ i).injective).mpr ((map_ne_zero_iff _ (D i).inj).mpr hn)
  have u := v.unit _ test nz
  rw [eval₂Hom_X'] at u
  exact eq.symm ▸ u

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DeskList
