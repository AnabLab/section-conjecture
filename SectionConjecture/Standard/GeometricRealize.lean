import SectionConjecture.Standard.FiniteCurveField
import SectionConjecture.Standard.GeometricBase
import SectionConjecture.Standard.GeometricAction
import SectionConjecture.Standard.GeometricPullback

/-!
# Realizing divisor residues in the geometric tower

A finite layer of degree divisible by `N` supplies a function whose valuation residues
realize prescribed coefficients on the base, when the tower does not enlarge the
horizontal value groups (draft §5, eq:metrogeo).
-/

namespace SectionConjecture.Standard.GeometricTower

noncomputable section

open scoped IntermediateField SectionConjecture.Standard.GeometricTower

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]

private theorem ord_eq_of_same_value {k E L : Type} [Field k] [Field E] [Field L]
    [Algebra k E] (Q : Place k E) (V : ValuationSubring L) (i : E →+* L)
    (hQ : V.comap i = Q.valuationSubring) (a b : Eˣ)
    (hab : V.valuation (i (a : E)) = V.valuation (i (b : E))) :
    Q.ord (a : E) = Q.ord (b : E) := by
  have hle (s t : Eˣ) (hst : V.valuation (i (s : E)) ≤ V.valuation (i (t : E))) :
      Q.ord (t : E) ≤ Q.ord (s : E) := by
    have hmem : (s : E) / (t : E) ∈ Q.valuationSubring := by
      rw [← hQ, ValuationSubring.mem_comap, ← V.valuation_le_one_iff, map_div₀, map_div₀,
        div_le_one₀ ((Valuation.pos_iff _).mpr ((map_ne_zero _).mpr t.ne_zero))]
      exact hst
    rw [Place.mem_valuationSubring_iff, or_iff_right (div_ne_zero s.ne_zero t.ne_zero),
      div_eq_mul_inv, Q.ord_mul s.ne_zero (inv_ne_zero t.ne_zero), Q.ord_inv t.ne_zero,
      ← sub_eq_add_neg, sub_nonneg] at hmem
    exact hmem
  exact le_antisymm (hle b a hab.ge) (hle a b hab.le)

private theorem realize_divisor_residues {k B M T : Type}
    [Field k] [IsAlgClosed k] [CharZero k] [Field B] [Field M] [Field T]
    [Algebra k B] [Algebra k M] [Algebra B M] [IsScalarTower k B M] [FiniteDimensional B M]
    (hB : IsCurveFunctionField k B) (hM : IsCurveFunctionField k M) (i : M →+* T)
    {N : ℕ} (hN : 0 < N) (hdeg : N ∣ Module.finrank B M)
    (hunram : ∀ (Q : Place k B) (V : ValuationSubring T),
      V.comap (i.comp (algebraMap B M)) = Q.valuationSubring →
      ∀ u : Mˣ, ∃ x : Bˣ,
        V.valuation (i (u : M)) = V.valuation (i (algebraMap B M (x : B))))
    (d : Place k B →₀ ZMod N) :
    ∃ u : Mˣ, ∀ (Q : Place k B) (V : ValuationSubring T),
      V.comap (i.comp (algebraMap B M)) = Q.valuationSubring →
      ∀ x : Bˣ,
        V.valuation (i (u : M)) = V.valuation (i (algebraMap B M (x : B))) →
        (Q.ord (x : B) : ZMod N) = d Q := by
  let j := algebraMap B M
  let : WeilCurves.FunctionField.IsFunctionField k B := hB.isFunctionField
  let : WeilCurves.FunctionField.IsFunctionField k M := hM.isFunctionField
  obtain ⟨f, hf⟩ := exists_ord_eq_conorm_mod_of_dvd_finrank hB hM hN hdeg d
  refine ⟨f, fun Q V hV x hx ↦ ?_⟩
  let W := V.comap i
  have hW : W.comap j = Q.valuationSubring := hV
  have hproper : W ≠ ⊤ := by
    intro ht
    apply Q.toWC.ne_top
    rw [Q.toWC_val, ← hW, ht]
    rfl
  have hconstant (c : k) : algebraMap k M c ∈ W := by
    have hc : algebraMap k B c ∈ W.comap j := by
      rw [hW, Place.mem_valuationSubring_iff, Q.ord_algebraMap]
      exact Or.inr le_rfl
    rw [IsScalarTower.algebraMap_apply k B M]
    exact hc
  let S : WeilCurves.FunctionField.Place k M := ⟨W, hproper, hconstant⟩
  let R := Place.ofWC S
  have hR : R.valuationSubring = W := by rw [← Place.toWC_val, Place.toWC_ofWC]
  have hRQ : R.valuationSubring.comap (algebraMap B M) = Q.valuationSubring := by
    rw [hR]
    exact hW
  have hS : S.restrict (K := B) = Q.toWC := WeilCurves.FunctionField.Place.ext hW
  let e := WeilCurves.FunctionField.ramIndex B S
  have hord (z : B) : R.ord (j z) = e * Q.ord z := by
    change S.ord (algebraMap B M z) = _
    rw [WeilCurves.FunctionField.ord_algebraMap_eq_ramIndex_mul, hS, Place.ord_toWC]
  obtain ⟨z, hz0, hz⟩ := R.exists_ord_one_ne_zero
  let zu : Mˣ := Units.mk0 z hz0
  obtain ⟨w, hw⟩ := hunram Q V hV zu
  have heq : R.ord z = R.ord (j (w : B)) :=
    ord_eq_of_same_value R V i hR.symm zu (Units.map j.toMonoidHom w) hw
  rw [hz, hord] at heq
  have he : e = 1 :=
    Int.eq_one_of_mul_eq_one_right (WeilCurves.FunctionField.ramIndex_pos (K := B) S).le heq.symm
  have hsame : R.ord (f : M) = R.ord (j (x : B)) :=
    ord_eq_of_same_value R V i hR.symm f (Units.map j.toMonoidHom x) hx
  obtain ⟨v, hv⟩ := Q.exists_ord_one
  have hval := hf Q R hRQ v hv
  change (R.ord (f : M) : ZMod N) = (R.ord (j v) : ZMod N) * d Q at hval
  simpa only [hsame, hord, he, one_mul, hv, Int.cast_one] using hval

/-- Every divisor modulo `N` on the base is realized by a unit of a tower layer of
degree divisible by `N`. Orders are read by comparing its value with the value of a
base unit at each horizontal prolongation. -/
theorem exists_unit_ord_eq_mod_of_dvd_finrank
    (hF : IsCurveFunctionField K F) (p : ℕ) {N : ℕ} (hN : 0 < N)
    (M : IntermediateField (base K F) (cover K F p)) [FiniteDimensional (base K F) M]
    (hdeg : N ∣ Module.finrank (base K F) M)
    (hunram : ∀ (Q : Place (Kbar K F) (base K F)) (V : ValuationSubring (Ω F)),
      V.comap (algebraMap (base K F) (Ω F)) = Q.valuationSubring →
      ∀ u : (cover K F p)ˣ, ∃ x : (base K F)ˣ,
        V.valuation ((u : cover K F p) : Ω F) = V.valuation ((x : base K F) : Ω F))
    (d : Place (Kbar K F) (base K F) →₀ ZMod N) :
    ∃ u : (cover K F p)ˣ, ∀ (Q : Place (Kbar K F) (base K F)) (V : ValuationSubring (Ω F)),
      V.comap (algebraMap (base K F) (Ω F)) = Q.valuationSubring →
      ∀ x : (base K F)ˣ,
        V.valuation ((u : cover K F p) : Ω F) = V.valuation ((x : base K F) : Ω F) →
        (Q.ord (x : base K F) : ZMod N) = d Q := by
  let : Algebra (base K F) M := inferInstance
  let i : M →+* Ω F := (algebraMap (cover K F p) (Ω F)).comp M.val.toRingHom
  have hB := isCurveFunctionField_base K F hF
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have hM : IsCurveFunctionField (Kbar K F) M :=
    curve_of_finite_extension_of_isAlgClosed (E := base K F) hB
  have hhunram (Q : Place (Kbar K F) (base K F)) (V : ValuationSubring (Ω F))
      (hV : V.comap (i.comp (algebraMap (base K F) M)) = Q.valuationSubring) (u : Mˣ) :
      ∃ x : (base K F)ˣ, V.valuation (i (u : M)) =
        V.valuation (i (algebraMap (base K F) M (x : base K F))) :=
    hunram Q V hV (Units.map M.val.toMonoidHom u)
  obtain ⟨f, hf⟩ := realize_divisor_residues (B := base K F) (M := M)
    hB hM i hN hdeg hhunram d
  exact ⟨Units.map M.val.toMonoidHom f, fun Q V hV x hx ↦ hf Q V hV x hx⟩

end

end SectionConjecture.Standard.GeometricTower
