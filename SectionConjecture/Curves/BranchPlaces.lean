import SectionConjecture.Curves.Hurwitz

/-!
# Finiteness of branch places for finite function field extensions

The inertia groups of prolongations fix a finite extension of a curve function
field away from finitely many places of the base curve.
-/

namespace SectionConjecture

open ValuationSubring Filter

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- For the branch set of §3 (`prop:patching`) of *The p-adic section conjecture*,
exclude the poles of the minimal polynomial's coefficients. Then every prolongation
of each remaining place contains the given element. -/
theorem eventually_mem_of_liesOver [CharZero k] (hF : IsCurveFunctionField k F)
    {M : Type} [Field M] [Algebra F M] [Algebra.IsIntegral F M]
    (x : M) : ∀ᶠ P : Place k F in cofinite, ∀ V : ValuationSubring M,
      (∀ a : F, algebraMap F M a ∈ V ↔ (a = 0 ∨ 0 ≤ P.ord a)) → x ∈ V := by
  have := hF.isFunctionField
  let f := minpoly F x
  have hcoeff : ∀ᶠ P : Place k F in cofinite, ∀ i ∈ f.support,
      f.coeff i ∈ P.valuationSubring := by
    refine (eventually_all_finset _).mpr fun i _ ↦ eventually_cofinite.mpr ?_
    exact (WeilCurves.FunctionField.Place.finite_setOf_notMem (k := k) (f.coeff i)).preimage
      (Place.equivWC k F).injective.injOn
  filter_upwards [hcoeff] with P hP V hV
  have hlift : f.map (algebraMap F M) ∈ Polynomial.lifts (algebraMap V.toSubring M) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_map]
    by_cases hi : i ∈ f.support
    · exact ⟨⟨_, (hV _).mpr (hP i hi)⟩, rfl⟩
    · rw [Polynomial.notMem_support_iff.mp hi, map_zero]
      exact ⟨0, map_zero _⟩
  have hf : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  obtain ⟨q, hq, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hf.map _)
  have hx : IsIntegral V.toSubring x := by
    refine ⟨q, hmon, ?_⟩
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F x
  exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring hx

open IsLocalRing in
/-- Away from finitely many base places, inertia fixes `x` because its residue
distinguishes it from every other conjugate. See §3 (`prop:patching`) of
*The p-adic section conjecture*. -/
theorem eventually_inertia_fixes [CharZero k] (hF : IsCurveFunctionField k F)
    {M : Type} [Field M] [Algebra F M] [Algebra.IsIntegral F M]
    (x : M) : ∀ᶠ P : Place k F in cofinite, ∀ V : ValuationSubring M,
      (∀ a : F, algebraMap F M a ∈ V ↔ (a = 0 ∨ 0 ≤ P.ord a)) →
      ∀ τ ∈ inertiaSubgroup F V, (τ : Gal(M / F)) x = x := by
  have hinv : ∀ᶠ P : Place k F in cofinite, ∀ z ∈ (minpoly F x).rootSet M,
      ∀ V : ValuationSubring M,
        (∀ a : F, algebraMap F M a ∈ V ↔ (a = 0 ∨ 0 ≤ P.ord a)) → (z - x)⁻¹ ∈ V :=
    ((minpoly F x).rootSet_finite M).eventually_all.mpr fun z _ ↦
      eventually_mem_of_liesOver hF (z - x)⁻¹
  filter_upwards [eventually_mem_of_liesOver hF x, hinv] with P hx hP V hV τ hτ
  have hz : (τ : Gal(M / F)) x ∈ (minpoly F x).rootSet M :=
    (isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x)).mp
      (isConjRoot_of_algEquiv x τ.val)
  let a : V := ⟨x, hx V hV⟩
  have hr : residue V (τ • a) = residue V a := by
    rw [ResidueField.residue_smul]
    exact congrArg (fun g ↦ g (residue V a)) (MonoidHom.mem_ker.mp hτ)
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← coe_mem_nonunits_iff,
    mem_nonunits_iff_or] at hr
  exact sub_eq_zero.mp (hr.resolve_right fun h ↦ h (hP _ hz V hV))

/-- A finite extension of a curve function field is fixed by inertia away from
finitely many base places, uniformly over their prolongations to an ambient integral
extension. Apply the branch-set argument of §3 (`prop:patching`) of *The p-adic section
conjecture* to a finite basis. -/
theorem exists_finite_set_inertia_fixes {K T E M : Type}
    [Field K] [CharZero K] [Field T] [Field E] [Field M]
    [Algebra K T] [Algebra T E] [Algebra T M] [Algebra E M] [IsScalarTower T E M]
    [FiniteDimensional T E] [Algebra.IsIntegral T M] (hT : IsCurveFunctionField K T) :
    ∃ S : Set (Place K T), S.Finite ∧ ∀ P ∉ S, ∀ W : ValuationSubring M,
      (∀ x : T, algebraMap T M x ∈ W ↔ (x = 0 ∨ 0 ≤ P.ord x)) →
      ∀ τ ∈ inertiaSubgroup T W, ∀ x : E,
        (τ : Gal(M / T)) (algebraMap E M x) = algebraMap E M x := by
  let b := Module.finBasis T E
  have hfix : ∀ᶠ P : Place K T in cofinite, ∀ i, ∀ W : ValuationSubring M,
      (∀ x : T, algebraMap T M x ∈ W ↔ (x = 0 ∨ 0 ≤ P.ord x)) →
      ∀ τ ∈ inertiaSubgroup T W,
        (τ : Gal(M / T)) (algebraMap E M (b i)) = algebraMap E M (b i) :=
    eventually_all.mpr fun i ↦ eventually_inertia_fixes hT (algebraMap E M (b i))
  refine ⟨_, eventually_cofinite.mp hfix, ?_⟩
  intro P hP W hW τ hτ x
  have hb (i : Fin (Module.finrank T E)) := (not_not.mp hP) i W hW τ hτ
  rw [← b.sum_repr x]
  simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply T E M,
    AlgEquiv.commutes, hb]

end SectionConjecture
