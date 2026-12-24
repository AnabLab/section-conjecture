import SectionConjecture.Standard.GeometricTransport
import SectionConjecture.Standard.GeometricLayer
import SectionConjecture.Standard.GeometricRealize
import SectionConjecture.Standard.GeometricOrder
import SectionConjecture.Standard.GeometricDivisor

/-!
# Degree on invariant geometric Kummer classes

Taking orders modulo `p ^ m` identifies invariant unit classes with divisors
modulo `p ^ m` on the base curve. The image of the invariant units consists
exactly of the classes whose degrees vanish. The quotient is therefore cyclic
of order `p ^ m`, with trivial arithmetic action.
-/

namespace SectionConjecture.Standard.GeometricTower

noncomputable section

open GeometricKummer
open TauCeti.ContCohomology

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
variable (hF : IsCurveFunctionField K F) (p N : ℕ)

local notation "D" => GeomProP K F p
local notation "L" => (cover K F p)
local notation "E" => (base K F)
local notation "Places" => Place (Kbar K F) E

private def chooseAbove (Q : Places) : Above K F Q :=
  (above_nonempty hF Q).some

private def evalOrder (Q : Places) : Classes L N →+ ZMod N :=
  let a := chooseAbove hF Q
  residueOrder hF p N a.V a.P a.hV

/-- All prolongations give the same order modulo `N` on a fixed unit class. -/
theorem residueOrder_eq_of_fixed (Q : Places) (a b : Above K F Q)
    (x : H0 D (Classes L N)) :
    residueOrder hF p N a.V a.P a.hV x.val = residueOrder hF p N b.V b.P b.hV x.val := by
  obtain ⟨g, hg⟩ := exists_project_ord hF p Q a b
  have he := (FixedPoints.mem_addSubgroup D _ x.val).mp x.property g
  conv_rhs => rw [← he]
  generalize x.val = u
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
  exact congrArg (fun t : ℤ ↦ (t : ZMod N)) (hg z)

/-- The orders on the base curve of a fixed Kummer class. -/
def fixedDivisor : H0 D (Classes L N) →+ (Places →₀ ZMod N) where
  toFun x := Finsupp.ofSupportFinite (fun Q ↦ evalOrder hF p N Q x.val) (by
    apply Filter.eventually_cofinite.mp
    filter_upwards [eventually_residueOrder_zero hF p N x.val] with Q hQ
    let a := chooseAbove hF Q
    exact hQ a.V a.P a.hV a.hQ)
  map_zero' := by
    ext Q
    change evalOrder hF p N Q 0 = 0
    exact map_zero _
  map_add' x y := by
    ext Q
    change evalOrder hF p N Q (x.val + y.val) = _ + _
    exact map_add _ _ _

/-- Compute the coefficient of an invariant class using any prolongation. -/
theorem fixedDivisor_apply (x : H0 D (Classes L N)) (Q : Places) (a : Above K F Q) :
    fixedDivisor hF p N x Q = residueOrder hF p N a.V a.P a.hV x.val :=
  residueOrder_eq_of_fixed hF p N Q (chooseAbove hF Q) a x

/-- Orders at all geometric places determine the invariant Kummer class. -/
theorem fixedDivisor_injective [Fact p.Prime] (m : ℕ) :
    Function.Injective (fixedDivisor hF p (p ^ m)) := by
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_residueOrder_eq_zero hF p m
  intro V P hV
  obtain ⟨Q, hQ⟩ := exists_above_of_liesOver hF V P hV
  let a : Above K F Q := ⟨V, P, hV, hQ⟩
  rw [map_sub]
  exact sub_eq_zero.mpr ((fixedDivisor_apply hF p (p ^ m) x Q a).symm.trans
    ((congrArg (fun d ↦ d Q) he).trans (fixedDivisor_apply hF p (p ^ m) y Q a)))

private def degree : H0 D (Classes L N) →+ ZMod N :=
  (Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id _).comp (fixedDivisor hF p N)

private theorem degree_apply (x : H0 D (Classes L N)) :
    degree hF p N x = (fixedDivisor hF p N x).sum (fun _ z ↦ z) :=
  Finsupp.liftAddHom_apply _ _

private def baseUnit (u : Eˣ) : H0 D (UnitsMod L) :=
  ⟨Additive.ofMul (Units.map (algebraMap E L).toMonoidHom u),
    (FixedPoints.mem_addSubgroup D _ _).mpr fun g ↦
      Additive.toMul.injective (Units.ext (smul_base K F p g _))⟩

private theorem fixedDivisor_baseUnit (u : Eˣ) (Q : Places) :
    fixedDivisor hF p N (fixedUnitsToClasses D L N (baseUnit p u)) Q =
      (Q.ord (u : E) : ZMod N) := by
  let a := chooseAbove hF Q
  have he (z : E) : (z : Ω F) ∈ a.V ↔ z = 0 ∨ 0 ≤ Q.ord z := by
    change algebraMap E (Ω F) z ∈ a.V ↔ _
    rw [← ValuationSubring.mem_comap, a.hQ, Q.mem_valuationSubring_iff]
  rw [fixedDivisor_apply hF p N _ Q a, fixedUnitsToClasses_val, residueOrder_mk]
  exact congrArg (fun t : ℤ ↦ (t : ZMod N)) (ord_base_apply (p := p) hF a.V a.P a.hV Q he u)

private theorem baseUnit_surjective :
    Function.Surjective (baseUnit (K := K) (F := F) p) := by
  intro u
  let z : L := u.val.toMul
  have hz : z ≠ 0 := u.val.toMul.ne_zero
  have hfix (g : D) : g • z = z := by
    exact congrArg (fun x : UnitsMod L ↦ (x.toMul : L))
      ((FixedPoints.mem_addSubgroup D _ _).mp u.property g)
  let a : E := ⟨z.val, mem_base_of_fixed K F p z hfix⟩
  have ha : a ≠ 0 := fun h ↦ hz (Subtype.ext (congrArg (fun t : E ↦ (t : Ω F)) h))
  exact ⟨Units.mk0 a ha, Subtype.ext (Additive.toMul.injective (Units.ext rfl))⟩

private theorem degree_baseUnit (u : Eˣ) :
    degree hF p N (fixedUnitsToClasses D L N (baseUnit p u)) = 0 := by
  let : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let hB := isCurveFunctionField_base K F hF
  let d := Divisor.principalOfCurve hB (u : E)
  have he : fixedDivisor hF p N (fixedUnitsToClasses D L N (baseUnit p u)) =
      d.mapRange (fun z : ℤ ↦ (z : ZMod N)) (Int.cast_zero (R := ZMod N)) := by
    ext Q
    rw [fixedDivisor_baseUnit, Finsupp.mapRange_apply]
    simp [d]
  have hz := Divisor.deg_principalOfCurve hB (u : E)
  change (d.sum fun Q z ↦ z * Q.degree : ℤ) = 0 at hz
  have hs : d.sum (fun _ z ↦ z) = 0 := by
    rw [← hz]
    exact Finsupp.sum_congr fun Q _ ↦ by
      rw [degree_eq_one_of_isAlgClosed hB Q, Nat.cast_one, mul_one]
  rw [degree_apply, he, Finsupp.sum_mapRange_index (fun _ ↦ rfl)]
  exact (map_finsuppSum (Int.castAddHom (ZMod N)) d (fun _ z ↦ z)).symm.trans
    (by rw [hs, map_zero])

private theorem degree_ker [Fact p.Prime] (m : ℕ) :
    (degree hF p (p ^ m)).ker = (fixedUnitsToClasses D L (p ^ m)).range := by
  let : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  ext x
  constructor
  · intro hx
    have hz := (degree_apply hF p (p ^ m) x).symm.trans
      (show degree hF p (p ^ m) x = 0 from hx)
    obtain ⟨u, hu⟩ := exists_principalOfCurve_mod_of_sum_eq_zero (isCurveFunctionField_base K F hF)
      (pow_pos (Fact.out : p.Prime).pos m) _ hz
    refine ⟨baseUnit p u, fixedDivisor_injective hF p m ?_⟩
    ext Q
    rw [fixedDivisor_baseUnit]
    simpa only [Divisor.principalOfCurve_apply] using hu Q
  · rintro ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := baseUnit_surjective p u
    exact degree_baseUnit hF p (p ^ m) v

private theorem degree_map (σ : Gal(Ω F/F)) (x : H0 D (Classes L N)) :
    degree hF p N (mapFixedClasses
      (ContinuousMonoidHom.toContinuousMonoidHom
        (conjAut K F p (QuotientGroup.mk' (inertiaKernel K F) σ))⁻¹).toMonoidHom
      (act K F p σ) (act_inv_smul K F p σ) N x) = degree hF p N x := by
  let y := mapFixedClasses (ContinuousMonoidHom.toContinuousMonoidHom
    (conjAut K F p (QuotientGroup.mk' (inertiaKernel K F) σ))⁻¹).toMonoidHom
    (act K F p σ) (act_inv_smul K F p σ) N x
  obtain ⟨e, he⟩ := exists_act_ord hF p σ
  have heq (Q : Places) : fixedDivisor hF p N x Q = fixedDivisor hF p N y (e Q) := by
    let a := chooseAbove hF Q
    obtain ⟨b, hb⟩ := he Q a
    rw [fixedDivisor_apply hF p N x Q a, fixedDivisor_apply hF p N y (e Q) b]
    change _ = residueOrder hF p N b.V b.P b.hV
      (classesMap N (act K F p σ).toRingHom x.val)
    generalize x.val = u
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    exact congrArg (fun t : ℤ ↦ (t : ZMod N)) (hb z)
  rw [degree_apply, degree_apply]
  symm
  apply Finset.sum_bij' (fun Q _ ↦ e Q) (fun Q _ ↦ e.symm Q)
  · intro Q hQ
    exact Finsupp.mem_support_iff.mpr ((heq Q) ▸ (Finsupp.mem_support_iff.mp hQ))
  · intro Q hQ
    apply Finsupp.mem_support_iff.mpr
    rw [heq, e.apply_symm_apply]
    exact Finsupp.mem_support_iff.mp hQ
  · exact fun _ _ ↦ e.symm_apply_apply _
  · exact fun _ _ ↦ e.apply_symm_apply _
  · exact fun _ _ ↦ heq _

include hF in
private theorem base_value (Q : Places) (V : ValuationSubring (Ω F))
    (hQ : V.comap (algebraMap E (Ω F)) = Q.valuationSubring) (u : Lˣ) :
    ∃ x : Eˣ, V.valuation ((u : L) : Ω F) = V.valuation ((x : E) : Ω F) := by
  obtain ⟨P, hV⟩ := exists_liesOver_of_above hF Q V hQ
  obtain ⟨v, hv⟩ := exists_unit_valuation_eq hF V P hV (u : L) u.ne_zero
  exact ⟨Units.map (algebraMap F E).toMonoidHom v, hv⟩

private theorem residue_eq_of_realized (u : Lˣ) (Q : Places) (a : Above K F Q)
    (r : ZMod N) (hr : ∀ x : Eˣ,
      a.V.valuation ((u : L) : Ω F) = a.V.valuation ((x : E) : Ω F) →
        (Q.ord (x : E) : ZMod N) = r) :
    (ord hF a.V a.P a.hV (Additive.ofMul u) : ZMod N) = r := by
  obtain ⟨v, hv⟩ := exists_unit_valuation_eq hF a.V a.P a.hV (u : L) u.ne_zero
  let x := Units.map (algebraMap F E).toMonoidHom v
  have he (z : E) : (z : Ω F) ∈ a.V ↔ z = 0 ∨ 0 ≤ Q.ord z := by
    change algebraMap E (Ω F) z ∈ a.V ↔ _
    rw [← ValuationSubring.mem_comap, a.hQ, Q.mem_valuationSubring_iff]
  rw [← hr x hv, ← ord_base_apply (p := p) hF a.V a.P a.hV Q he x]
  congr 1
  exact ((ord_eq_of_valuation_eq_iff hF a.V a.P a.hV _ v).mpr hv).trans
    ((ord_eq_of_valuation_eq_iff hF a.V a.P a.hV _ v).mpr rfl).symm

private theorem fixedDivisor_surjective [Fact p.Prime] (hg : 1 ≤ genus K F) (m : ℕ) :
    Function.Surjective (fixedDivisor hF p (p ^ m)) := by
  let n := p ^ m
  intro d
  obtain ⟨M, hM, hd⟩ := exists_layer_dvd_finrank hF hg p m
  obtain ⟨u, hu⟩ := exists_unit_ord_eq_mod_of_dvd_finrank hF p
    (pow_pos (Fact.out : p.Prime).pos m) M hd (base_value hF p) d
  let c : Classes L n := QuotientAddGroup.mk' _ (Additive.ofMul u)
  have hc (Q : Places) (a : Above K F Q) :
      residueOrder hF p n a.V a.P a.hV c = d Q :=
    residue_eq_of_realized hF p n u Q a _ (hu Q a.V a.hQ)
  have hfix (g : D) : g • c = c := by
    refine sub_eq_zero.mp (eq_zero_of_residueOrder_eq_zero hF p m _ ?_)
    intro V P hV
    obtain ⟨Q, hQ⟩ := exists_above_of_liesOver hF V P hV
    let a : Above K F Q := ⟨V, P, hV, hQ⟩
    obtain ⟨b, hb⟩ := exists_smul_ord hF p Q a g
    rw [map_sub]
    apply sub_eq_zero.mpr
    exact (congrArg (fun z : ℤ ↦ (z : ZMod n)) (hb (Additive.ofMul u))).trans
      ((hc Q b).trans (hc Q a).symm)
  let x : H0 D (Classes L n) := ⟨c, (FixedPoints.mem_addSubgroup D _ c).mpr hfix⟩
  refine ⟨x, ?_⟩
  ext Q
  exact (fixedDivisor_apply hF p n x Q (chooseAbove hF Q)).trans (hc Q _)

/-- The degree of fixed Kummer classes modulo `p ^ m` is surjective, has the fixed
units as its kernel, and is invariant under the arithmetic action. -/
theorem exists_degree (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∃ degree : H0 (GeomProP K F p) (Classes (cover K F p) (p ^ m)) →+ ZMod (p ^ m),
      Function.Surjective degree ∧
        degree.ker = (fixedUnitsToClasses (GeomProP K F p) (cover K F p) (p ^ m)).range ∧
        ∀ (σ : Gal(Ω F/F)) (x : H0 (GeomProP K F p) (Classes (cover K F p) (p ^ m))),
          degree (mapFixedClasses
            (ContinuousMonoidHom.toContinuousMonoidHom
              (conjAut K F p (QuotientGroup.mk' (inertiaKernel K F) σ))⁻¹).toMonoidHom
            (act K F p σ) (act_inv_smul K F p σ) (p ^ m) x) = degree x := by
  refine ⟨degree hF p (p ^ m), ?_, degree_ker hF p m, degree_map hF p (p ^ m)⟩
  let : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨Q, _⟩ := exists_rational_place_of_isAlgClosed (isCurveFunctionField_base K F hF)
  intro z
  obtain ⟨x, hx⟩ := fixedDivisor_surjective hF p hg m (Finsupp.single Q z)
  refine ⟨x, ?_⟩
  rw [degree_apply, hx, Finsupp.sum_single_index (by rfl)]

end

end SectionConjecture.Standard.GeometricTower
