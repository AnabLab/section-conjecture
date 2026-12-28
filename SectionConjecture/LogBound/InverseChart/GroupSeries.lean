import SectionConjecture.LogBound.InverseChart.GroupFunctions

/-!
# Group series over the chosen number field

Trperiod 779–815. Start with the actual generators and the given
torus presentation. Fix the parameter indices and the inverse over
the original ground field. Descend its scaled coordinate series to
each compatible larger number field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open SAV AV TorusCharts MvPowerSeries

variable {k : Type} [Field k] [CharZero k]

/-- Restrict the coefficient field, preserving integrality in positive degree. -/
theorem descend {J : Type} (F : IntermediateField ℚ k) (f : MvPowerSeries J k)
    (h : ∀ d, coeff d f ∈ F ∧ (d ≠ 0 → IsIntegral ℤ (coeff d f))) :
    ∃ g : MvPowerSeries J F, MvPowerSeries.map F.val.toRingHom g = f ∧
      ∀ d, d ≠ 0 → IsIntegral ℤ (coeff d g) := by
  let g : MvPowerSeries J F := fun d => ⟨coeff d f, (h d).1⟩
  refine ⟨g, ?_, fun d hd => ?_⟩
  · ext d; rw [coeff_map]; rfl
  · apply (isIntegral_algHom_iff F.val.toRingHom.toIntAlgHom F.val.injective).mp
    exact (h d).2 hd

variable {σ τ : Type} [Fintype σ] [Finite τ] {G : AbVar k} {O : OriginChart G}
  {u : σ → O.R} {V : Values O τ} (P : V.Presentation u)

/-- For an inverse fixed in advance, fix a coefficient budget before the
number field is enlarged to accommodate the prescribed local tuple. -/
theorem group_series_at [Algebra.IsAlgebraic ℚ k] (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (b : Parameters O.origin u) (f : O.R →ₐ[k] b.Series) (hf : b.IsInverse f) :
    ∃ D : ArithmeticChart b (groupFunctions P),
      ∀ (F : IntermediateField ℚ k), D.ground.field ≤ F →
      ∀ m : ℕ, 0 < m → D.ground.den ∣ m →
      ∃ g : σ ⊕ τ → MvPowerSeries b.J F, ∀ i,
        MvPowerSeries.map F.val.toRingHom (g i) =
          groupValues u V ((scale b.J (m ^ 2 : k)).comp f) (regular_scale hf V _) i ∧
        ∀ d, d ≠ 0 → IsIntegral ℤ (coeff d (g i)) := by
  obtain ⟨D⟩ := ArithmeticChart.exists_for b (groupFunctions P) hu
  refine ⟨D, fun F hF m hm hd => ?_⟩
  exact Classical.axiomOfChoice fun i => descend F _ (group_coefficients P hf D hF hm hd i)

/-- Fix a single inverse and coefficient budget before the number field
is enlarged to accommodate the prescribed local tuple. -/
theorem group_series [Algebra.IsAlgebraic ℚ k] (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ (b : Parameters O.origin u) (f : O.R →ₐ[k] b.Series) (hf : b.IsInverse f)
      (D : ArithmeticChart b (groupFunctions P)),
      ∀ (F : IntermediateField ℚ k), D.ground.field ≤ F →
      ∀ m : ℕ, 0 < m → D.ground.den ∣ m →
      ∃ g : σ ⊕ τ → MvPowerSeries b.J F, ∀ i,
        MvPowerSeries.map F.val.toRingHom (g i) =
          groupValues u V ((scale b.J (m ^ 2 : k)).comp f) (regular_scale hf V _) i ∧
        ∀ d, d ≠ 0 → IsIntegral ℤ (coeff d (g i)) := by
  obtain ⟨b, f, hf, _⟩ := at_origin O u hu
  obtain ⟨D, hD⟩ := group_series_at P hu b f hf
  exact ⟨b, f, hf, D, hD⟩

end
end SectionConjecture.LogBound.InverseChart
