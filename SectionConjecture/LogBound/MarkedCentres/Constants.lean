import SectionConjecture.LogBound.MarkedCentres.Field

/-!
# A common ground field for all offsets

Sections 12 and 17. Choose the equation field once. All
receivers are then compatible with that field independently
of the branches they use.
-/

namespace SectionConjecture.LogBound.MarkedCentres

noncomputable section

open IntermediateField OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts

variable {k L M : Type} [Field k] [Field L] [Field M] [CharZero k] [CharZero L]
  [CharZero M] [Algebra.IsAlgebraic ℚ L] [Algebra k M]
  {τ : L →+* M} {F : IntermediateField ℚ M}

/-- The equation field can be imposed once before choosing
any sample. An arbitrary previously required field is retained. -/
theorem include_field [FiniteDimensional ℚ F]
    (K : IntermediateField ℚ k) [FiniteDimensional ℚ K] (E : IntermediateField F M)
    [FiniteDimensional F E] :
    ∃ E₀ : IntermediateField F M, FiniteDimensional F E₀ ∧ E ≤ E₀ ∧
      ∀ a ∈ K, algebraMap k M a ∈ E₀ := by
  let i := IsScalarTower.toAlgHom ℚ k M
  have : FiniteDimensional ℚ (K.map i) := (K.equivMap i).toLinearEquiv.finiteDimensional
  let D := extendScalars (show F ≤ F ⊔ K.map i from le_sup_left)
  have : FiniteDimensional ℚ D :=
    inferInstanceAs (FiniteDimensional ℚ (F ⊔ K.map i : IntermediateField ℚ M))
  have : FiniteDimensional F D := Module.Finite.right ℚ F D
  refine ⟨E ⊔ D, finiteDimensional_sup _ _, le_sup_left, fun a ha => ?_⟩
  apply (show D ≤ E ⊔ D from le_sup_right)
  exact (show K.map i ≤ F ⊔ K.map i from le_sup_right) ⟨a, ha, rfl⟩

variable {E : IntermediateField F M} [Algebra E L]

omit [CharZero k] in
/-- Every receiver that has the prescribed restriction to E
acts in the original way on the whole included field, even if
its offset and representative differ from the reference ones. -/
theorem constant (e : Extension k τ)
    (h : τ.comp (algebraMap E L) = E.val.toRingHom)
    (w : qbar →+* M) (hw : (w.comp (subq L)).comp (algebraMap E L) = E.val.toRingHom)
    (a : k) (ha : algebraMap k M a ∈ E) :
    w (e.toQ a) = algebraMap k M a := by
  let b : E := ⟨algebraMap k M a, ha⟩
  have hb : e.toK (algebraMap E L b) = a := by
    apply (algebraMap k M).injective
    exact (DFunLike.congr_fun e.local_eq _).trans (DFunLike.congr_fun h b)
  have h₀ : w (e.toQ (e.toK (algebraMap E L b))) = algebraMap k M a := by
    rw [show e.toQ (e.toK (algebraMap E L b)) = subq L (algebraMap E L b)
        from DFunLike.congr_fun e.marked _]
    exact DFunLike.congr_fun hw b
  rwa [hb] at h₀

end
end SectionConjecture.LogBound.MarkedCentres
