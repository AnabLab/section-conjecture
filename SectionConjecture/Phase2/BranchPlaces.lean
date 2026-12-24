import SectionConjecture.Phase2.HorizontalInertia

/-!
# Finiteness of the places below the branch locus

For §3 of *The p-adic section conjecture* we choose parameters at
closed points before extending the constants. Each such parameter
works at all geometric points above its place.
-/

namespace SectionConjecture.Phase2

open _root_.ValuationSubring Filter

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- A base place below the branch locus in §3 (`prop:patching`) of
*The p-adic section conjecture*. Some prolongation has inertia moving an element of `E`. -/
def RamifiesOver (E : IntermediateField K₀ (Ω F)) (P : Place k F) : Prop :=
  ∃ V : ValuationSubring (Ω F), LiesOver k F V P ∧
    ∃ τ ∈ inertiaSubgroup F V, ∃ x ∈ E, (τ : Gal(Ω F / F)) x ≠ x

/-- A parameter of order one, as used in §3 (`lem:local-normal-form`) of
*The p-adic section conjecture*, remains nonconstant over the algebraic constants. -/
theorem algebraMap_notMem_Kbar_of_ord_eq_one (hF : IsCurveFunctionField k F)
    {P : Place k F} {t : F} (ht : P.ord t = 1) : algebraMap F (Ω F) t ∉ Kbar k F := by
  intro h
  obtain ⟨a, rfl⟩ := hF.algClosed t
    ((isAlgebraic_algebraMap_iff (algebraMap F (Ω F)).injective).mp
      (mem_algebraicClosure_iff.mp h))
  rw [P.ord_algebraMap] at ht
  exact zero_ne_one ht

/-- For the branch set of §3 (`prop:patching`) of *The p-adic section conjecture*,
exclude the poles of the minimal polynomial's coefficients. Then every prolongation
of each remaining place contains the given element. -/
private theorem eventually_mem_of_liesOver [CharZero k] (hF : IsCurveFunctionField k F)
    (x : Ω F) : ∀ᶠ P : Place k F in cofinite, ∀ V : ValuationSubring (Ω F),
      LiesOver k F V P → x ∈ V := by
  have := hF.isFunctionField
  let f := minpoly F x
  have hcoeff : ∀ᶠ P : Place k F in cofinite, ∀ i ∈ f.support,
      f.coeff i ∈ P.valuationSubring := by
    refine (eventually_all_finset _).mpr fun i _ ↦ eventually_cofinite.mpr ?_
    exact (WeilCurves.FunctionField.Place.finite_setOf_notMem (k := k) (f.coeff i)).preimage
      (Place.equivWC k F).injective.injOn
  filter_upwards [hcoeff] with P hP V hV
  have hlift : f.map (algebraMap F (Ω F)) ∈ Polynomial.lifts (algebraMap V.toSubring (Ω F)) := by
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
private theorem eventually_inertia_fixes [CharZero k] (hF : IsCurveFunctionField k F)
    (x : Ω F) : ∀ᶠ P : Place k F in cofinite, ∀ V : ValuationSubring (Ω F),
      LiesOver k F V P → ∀ τ ∈ inertiaSubgroup F V, (τ : Gal(Ω F / F)) x = x := by
  have hinv : ∀ᶠ P : Place k F in cofinite, ∀ z ∈ (minpoly F x).rootSet (Ω F),
      ∀ V : ValuationSubring (Ω F), LiesOver k F V P → (z - x)⁻¹ ∈ V :=
    ((minpoly F x).rootSet_finite (Ω F)).eventually_all.mpr fun z _ ↦
      eventually_mem_of_liesOver hF (z - x)⁻¹
  filter_upwards [eventually_mem_of_liesOver hF x, hinv] with P hx hP V hV τ hτ
  have hz : (τ : Gal(Ω F / F)) x ∈ (minpoly F x).rootSet (Ω F) :=
    (isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x)).mp
      (isConjRoot_of_algEquiv x τ.val)
  let a : V := ⟨x, hx V hV⟩
  have hr : residue V (τ • a) = residue V a := by
    rw [ResidueField.residue_smul]
    exact congrArg (fun g ↦ g (residue V a)) (MonoidHom.mem_ker.mp hτ)
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← coe_mem_nonunits_iff,
    mem_nonunits_iff_or] at hr
  exact sub_eq_zero.mp (hr.resolve_right fun h ↦ h (hP _ hz V hV))

/-- Only finitely many base places lie below the branch points used in §3
(`prop:patching`) and §4 (`prop:first-stage`) of *The p-adic section conjecture*.
It suffices to control inertia on a finite set of generators over the geometric base. -/
theorem finite_ramifiesOver [CharZero k] (hF : IsCurveFunctionField k F)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] :
    {P : Place k F | RamifiesOver E P}.Finite := by
  obtain ⟨S, hS⟩ : E.FG := IntermediateField.essFiniteType_iff.mp inferInstance
  have hfix : ∀ᶠ P : Place k F in cofinite, ∀ x ∈ S, ∀ V : ValuationSubring (Ω F),
      LiesOver k F V P → ∀ τ ∈ inertiaSubgroup F V, (τ : Gal(Ω F / F)) x = x :=
    S.eventually_all.mpr fun x _ ↦ eventually_inertia_fixes hF x
  refine (eventually_cofinite.mp hfix).subset ?_
  rintro P ⟨V, hV, τ, hτ, x, hx, hne⟩ hP
  have hr := res_eq_one_of_mem_inertiaSubgroup hV τ hτ
  let D : IntermediateField K₀ (Ω F) :=
    (τ.val.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField
      fun a ↦ apply_eq_of_mem_geometricBase hr a.property
  have hle : E ≤ D := by
    rw [← hS]
    exact IntermediateField.adjoin_le_iff.mpr fun y hy ↦ hP y hy V hV τ hτ
  exact hne (hle hx)

end SectionConjecture.Phase2
