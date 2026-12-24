import SectionConjecture.Standard.GeometricTower
import SectionConjecture.Standard.InertiaRamification

/-!
# Normalized valuations on the unramified geometric tower

The geometric Kummer calculation in draft §5 (`splitglobal.tex`, equation
`eq:metrogeo`) uses the orders of functions at horizontal places. The tower
has the same value group as the underlying curve at every such place.
-/

namespace SectionConjecture.Standard.GeometricTower

open IntermediateField
open scoped SectionConjecture.Standard.GeometricTower

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ}

variable [CharZero F]

/-- Every nonzero element of the unramified tower has the value of a unit of
the original function field at a horizontal prolongation. -/
theorem exists_unit_valuation_eq (hF : IsCurveFunctionField K F)
    (V : ValuationSubring (Ω F)) (P : Place K F) (hV : LiesOver K F V P)
    (x : cover K F p) (hx : x ≠ 0) :
    ∃ u : Fˣ, V.valuation (x : Ω F) = V.valuation (algebraMap F (Ω F) (u : F)) := by
  let : CharZero K := ⟨fun a b hab => Nat.cast_injective (R := F) (by
    simpa only [map_natCast] using congrArg (algebraMap K F) hab)⟩
  let K₀ := adjoin F (Kbar K F : Set (Ω F))
  have hle : K₀ ≤ cover K F p :=
    (adjoin_le_iff.mpr fun c hc => constants_mem K F ⟨c, hc⟩).trans (base_le K F p)
  let E := extendScalars hle
  have hfix : ∀ σ ∈ inertiaSet K F, ∀ z ∈ E, σ z = z := by
    intro σ hσ z hz
    exact (mem_fixedField_iff (towerKernel K F p) z).mp hz σ
      (inertia_le_towerKernel p (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hσ)))
  have hxE : (x : Ω F) ∈ (⊥ : IntermediateField K₀ (Ω F)) ⊔ E :=
    le_sup_right (a := (⊥ : IntermediateField K₀ (Ω F))) (b := E)
      (show (x : Ω F) ∈ E from x.property)
  obtain ⟨y, hy, hv⟩ := Phase2.exists_same_value_of_inertia_trivial hF hfix
    (⊥ : IntermediateField K₀ (Ω F)) P V hV (x : Ω F) hxE
  obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp hy
  obtain ⟨u, hu⟩ := exists_valuation_eq_of_mem_geometricBase hF hV z.property
  have hvu := hv.trans hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hvu
    exact hx (Subtype.ext hvu)
  exact ⟨Units.mk0 u hu0, hvu⟩

private theorem le_valuation_iff_le_ord {k E M : Type}
    [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]
    (V : ValuationSubring M) (P : Place k E)
    (hV : ∀ x : E, algebraMap E M x ∈ V ↔ (x = 0 ∨ 0 ≤ P.ord x))
    (a b : Eˣ) :
    V.valuation (algebraMap E M (a : E)) ≤ V.valuation (algebraMap E M (b : E)) ↔
      P.ord (b : E) ≤ P.ord (a : E) := by
  have hdiv : algebraMap E M ((a : E) / b) ∈ V ↔
      V.valuation (algebraMap E M (a : E)) ≤ V.valuation (algebraMap E M (b : E)) := by
    rw [← V.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ ((Valuation.pos_iff _).mpr ((map_ne_zero _).mpr b.ne_zero))]
  rw [← hdiv, hV, or_iff_right (div_ne_zero a.ne_zero b.ne_zero), div_eq_mul_inv,
    P.ord_mul a.ne_zero (inv_ne_zero b.ne_zero), P.ord_inv b.ne_zero, ← sub_eq_add_neg, sub_nonneg]

private theorem eq_valuation_iff_eq_ord {k E M : Type}
    [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]
    (V : ValuationSubring M) (P : Place k E)
    (hV : ∀ x : E, algebraMap E M x ∈ V ↔ (x = 0 ∨ 0 ≤ P.ord x))
    (a b : Eˣ) :
    V.valuation (algebraMap E M (a : E)) = V.valuation (algebraMap E M (b : E)) ↔
      P.ord (a : E) = P.ord (b : E) := by
  rw [le_antisymm_iff, le_valuation_iff_le_ord V P hV, le_valuation_iff_le_ord V P hV,
    and_comm, ← le_antisymm_iff]

variable (hF : IsCurveFunctionField K F)
  (V : ValuationSubring (Ω F)) (P : Place K F) (hV : LiesOver K F V P)

private noncomputable def unitOfValue (x : (cover K F p)ˣ) : Fˣ :=
  Classical.choose (exists_unit_valuation_eq hF V P hV (x : cover K F p) x.ne_zero)

private theorem valuation_unitOfValue (x : (cover K F p)ˣ) :
    V.valuation ((x : cover K F p) : Ω F) =
      V.valuation (algebraMap F (Ω F) (unitOfValue hF V P hV x : F)) :=
  Classical.choose_spec (exists_unit_valuation_eq hF V P hV (x : cover K F p) x.ne_zero)

/-- The normalized order of units of the geometric tower at a horizontal
prolongation, agreeing with the place order on the original function field. -/
noncomputable def ord : Additive (cover K F p)ˣ →+ ℤ where
  toFun x := P.ord (unitOfValue hF V P hV x.toMul : F)
  map_zero' := by
    change P.ord (unitOfValue hF V P hV (1 : (cover K F p)ˣ) : F) = 0
    rw [← P.ord_one]
    apply (eq_valuation_iff_eq_ord V P hV _ 1).mp
    rw [← valuation_unitOfValue hF V P hV]
    simp
  map_add' x y := by
    change P.ord (unitOfValue hF V P hV (x.toMul * y.toMul) : F) =
      P.ord (unitOfValue hF V P hV x.toMul : F) + P.ord (unitOfValue hF V P hV y.toMul : F)
    rw [← P.ord_mul (unitOfValue hF V P hV x.toMul).ne_zero
      (unitOfValue hF V P hV y.toMul).ne_zero]
    apply (eq_valuation_iff_eq_ord V P hV _ (unitOfValue hF V P hV x.toMul *
      unitOfValue hF V P hV y.toMul)).mp
    rw [← valuation_unitOfValue hF V P hV]
    simp only [Units.val_mul, IntermediateField.coe_mul, map_mul, valuation_unitOfValue hF V P hV]

/-- Comparison with an element of the original field is precisely comparison
of their values at the chosen horizontal prolongation. -/
theorem ord_eq_of_valuation_eq_iff (x : Additive (cover K F p)ˣ) (u : Fˣ) :
    ord hF V P hV x = P.ord (u : F) ↔
      V.valuation ((x.toMul : cover K F p) : Ω F) = V.valuation (algebraMap F (Ω F) (u : F)) := by
  change P.ord (unitOfValue hF V P hV x.toMul : F) = P.ord (u : F) ↔ _
  rw [← eq_valuation_iff_eq_ord V P hV (unitOfValue hF V P hV x.toMul) u,
    valuation_unitOfValue hF V P hV]

/-- The order on the geometric tower restricts to the normalized order of the
place induced on the base of the tower by the same prolongation. -/
theorem ord_base_apply (Q : Place (Kbar K F) (base K F))
    (hQ : ∀ z : base K F, (z : Ω F) ∈ V ↔ (z = 0 ∨ 0 ≤ Q.ord z))
    (z : (base K F)ˣ) :
    ord hF V P hV (Additive.ofMul (Units.map
      (algebraMap (base K F) (cover K F p)).toMonoidHom z)) = Q.ord (z : base K F) := by
  let i := algebraMap F (base K F)
  let j := algebraMap (base K F) (cover K F p)
  have heq (a : (base K F)ˣ) (u : Fˣ) :
      V.valuation ((a : base K F) : Ω F) = V.valuation (algebraMap F (Ω F) (u : F)) →
        Q.ord (a : base K F) = Q.ord (i (u : F)) :=
    (eq_valuation_iff_eq_ord V Q hQ a (Units.map i.toMonoidHom u)).mp
  obtain ⟨s, hs0, hs⟩ := Q.exists_ord_one_ne_zero
  obtain ⟨u, hu⟩ := exists_unit_valuation_eq hF V P hV (j s) ((map_ne_zero _).mpr hs0)
  have huQ : Q.ord (i (u : F)) = 1 := (heq (Units.mk0 s hs0) u hu).symm.trans hs
  obtain ⟨v, hv₀, hv⟩ := P.exists_ord_one_ne_zero
  have hnorm (a : F) (ha : a ≠ 0) : Q.ord (i a) = P.ord a := by
    refine ord_eq_of_nonneg_iff (f := fun x => Q.ord (i x)) (fun hx hy => ?_) P.ord_mul u.ne_zero huQ hv₀ hv
      (fun x hx => ?_) ha
    · rw [map_mul, Q.ord_mul ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy)]
    · have h₁ := hQ (i x)
      rw [or_iff_right ((map_ne_zero _).mpr hx)] at h₁
      have h₂ := hV x
      rw [or_iff_right hx] at h₂
      exact h₁.symm.trans h₂
  let x := Additive.ofMul (Units.map j.toMonoidHom z)
  have hh := valuation_unitOfValue hF V P hV x.toMul
  change ord hF V P hV x = _
  rw [(ord_eq_of_valuation_eq_iff hF V P hV x _).mpr hh,
    ← hnorm _ (unitOfValue hF V P hV x.toMul).ne_zero]
  exact (heq z _ hh).symm

end SectionConjecture.Standard.GeometricTower
