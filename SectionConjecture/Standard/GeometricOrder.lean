import SectionConjecture.Standard.GeometricAction
import SectionConjecture.Standard.GeometricBase
import SectionConjecture.Standard.GeometricRoot
import SectionConjecture.Standard.GeometricTrace
import SectionConjecture.Standard.GeometricValues
import SectionConjecture.Curves.BranchPlaces

/-!
# Orders modulo powers on the geometric tower

Reduction of the local orders modulo `N` descends to unit classes. For
`N = p ^ m`, the orders on all prolongations together separate such classes.
-/

namespace SectionConjecture.Standard.GeometricTower

noncomputable section

open GeometricKummer

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
variable (hF : IsCurveFunctionField K F) (p N : ℕ)
variable (V : ValuationSubring (Ω F)) (P : Place K F) (hV : LiesOver K F V P)

/-- Reduction of a local order on the tower modulo `N`. -/
def residueOrder : Classes (cover K F p) N →+ ZMod N :=
  QuotientAddGroup.lift (Powers (cover K F p) N)
    ((Int.castAddHom (ZMod N)).comp (ord (p := p) hF V P hV)) (by
      rintro _ ⟨x, rfl⟩
      change ((ord hF V P hV (power _ N x) : ℤ) : ZMod N) = 0
      rw [power_apply, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul])

/-- Compute a residue order from a unit representative. -/
theorem residueOrder_mk (x : UnitsMod (cover K F p)) :
    residueOrder hF p N V P hV (QuotientAddGroup.mk' _ x) =
      (ord hF V P hV x : ZMod N) := rfl

private def localOrder : Additive Fˣ →+ ℤ where
  toFun x := P.ord (x.toMul : F)
  map_zero' := by
    have h := P.ord_mul (one_ne_zero : (1 : F) ≠ 0) one_ne_zero
    rw [one_mul] at h
    change P.ord 1 = 0
    omega
  map_add' x y := P.ord_mul x.toMul.ne_zero y.toMul.ne_zero

private theorem unit_pow_of_dvd (x : UnitsMod (cover K F p))
    (h : (N : ℤ) ∣ ord hF V P hV x) :
    ∃ u : Fˣ, V.valuation (((x.toMul : cover K F p) : Ω F) /
      (algebraMap F (Ω F) (u : F)) ^ N) = 1 := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨t, ht, h₁⟩ := P.exists_ord_one_ne_zero
  let a := Additive.ofMul (Units.mk0 t ht)
  let u := (z • a).toMul
  have he : ord hF V P hV x = P.ord ((u ^ N : Fˣ) : F) := by
    change ord hF V P hV x = localOrder P (N • z • a)
    rw [map_nsmul, map_zsmul, show localOrder P a = 1 from h₁, nsmul_eq_mul, zsmul_eq_mul,
      mul_one, hz, Int.cast_id]
  have hv := (ord_eq_of_valuation_eq_iff hF V P hV x (u ^ N)).mp he
  rw [Units.val_pow_eq_pow_val, map_pow] at hv
  refine ⟨u, ?_⟩
  rw [map_div₀, hv, div_self]
  exact (map_ne_zero _).mpr (pow_ne_zero _ ((map_ne_zero _).mpr u.ne_zero))

/-- An element with zero residue order at every place is a power in the tower. -/
theorem eq_zero_of_residueOrder_eq_zero [Fact p.Prime] (m : ℕ)
    (x : Classes (cover K F p) (p ^ m))
    (hx : ∀ (V : ValuationSubring (Ω F)) (P : Place K F) (hV : LiesOver K F V P),
      residueOrder hF p (p ^ m) V P hV x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨z, hz⟩ := exists_pow_eq_of_valuation_units p m (x.toMul : cover K F p)
    x.toMul.ne_zero (fun V P hV ↦ unit_pow_of_dvd hF p (p ^ m) V P hV x
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hx V P hV)))
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at hz
    exact x.toMul.ne_zero hz.symm
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨Additive.ofMul (Units.mk0 z hz₀), Additive.toMul.injective (Units.ext hz)⟩
/-- A unit of the valuation ring has order zero. -/
theorem ord_eq_zero_of_mem (x : UnitsMod (cover K F p))
    (h : ((x.toMul : cover K F p) : Ω F) ∈ V)
    (hi : ((x.toMul : cover K F p) : Ω F)⁻¹ ∈ V) :
    ord hF V P hV x = 0 := by
  have hh : V.valuation ((x.toMul : cover K F p) : Ω F) = 1 := by
    refine le_antisymm ((V.valuation_le_one_iff _).mpr h) ?_
    have h' := (V.valuation_le_one_iff _).mpr hi
    have hx : ((x.toMul : cover K F p) : Ω F) ≠ 0 :=
      (map_ne_zero (algebraMap (cover K F p) (Ω F))).mpr x.toMul.ne_zero
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr hx)] at h'
  have he := (ord_eq_of_valuation_eq_iff hF V P hV x 1).mpr
    (by rw [Units.val_one, map_one, map_one, hh])
  exact he.trans ((localOrder P).map_zero)

open Filter in
/-- A class has nonzero orders above only finitely many places of the geometric base. -/
theorem eventually_residueOrder_zero (x : Classes (cover K F p) N) :
    ∀ᶠ Q : Place (Kbar K F) (base K F) in cofinite,
      ∀ (V : ValuationSubring (Ω F)) (P : Place K F) (hV : LiesOver K F V P),
        V.comap (algebraMap (base K F) (Ω F)) = Q.valuationSubring →
        residueOrder hF p N V P hV x = 0 := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  let z : Ω F := (u.toMul : cover K F p)
  have hB := isCurveFunctionField_base K F hF
  filter_upwards [eventually_mem_of_liesOver hB z, eventually_mem_of_liesOver hB z⁻¹]
    with Q hz hi V P hV hQ
  have he (a : base K F) : algebraMap (base K F) (Ω F) a ∈ V ↔ (a = 0 ∨ 0 ≤ Q.ord a) := by
    rw [← ValuationSubring.mem_comap, hQ, Q.mem_valuationSubring_iff]
  rw [residueOrder_mk, ord_eq_zero_of_mem hF p V P hV u (hz V he) (hi V he), Int.cast_zero]

end

end SectionConjecture.Standard.GeometricTower
