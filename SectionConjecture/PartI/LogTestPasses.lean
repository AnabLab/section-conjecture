import SectionConjecture.PartI.LogCoordinates

/-!
# The bounded test implies condition (6.1)

`AV.OriginChart.passes` is condition (6.1) (`eq:mv`) of draft Criterion 6.1 (`crit:sc`): the
tuple of local logarithms lies in the `ℚ_ℓ`-span `ℒ_ℓ(J/K)` of the logarithms of global
points. The Lean hypothesis of `exists_level_diagonal_of_logTests` is the bounded test
`BoundedSpanTest`. We show that the latter implies the former at every finite family of
completions over `ℚ_ℓ`.
-/

open SAV

namespace SectionConjecture.PartI

open AV

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {J : AbVar K} {O : OriginChart J}
  {W : Type} [Fintype W] {Lw : W → Type} [∀ w, NormedField (Lw w)]
  [∀ w, IsUltrametricDist (Lw w)] [∀ w, ProperSpace (Lw w)] [∀ w, CharZero (Lw w)]
  [∀ w, Algebra K (Lw w)] [∀ w, Algebra ℚ_[ℓ] (Lw w)] [∀ w, ContinuousSMul ℚ_[ℓ] (Lw w)]
  [∀ w, FiniteDimensional ℚ_[ℓ] (Lw w)]

/-- **The bounded test gives (6.1)** (draft Criterion 6.1, `crit:sc`, `eq:mv`). At a finite
family of completions over `ℚ_ℓ`, a tuple passing the bounded test against the diagonal
images of `J(K)` has its logarithms in `ℒ_ℓ(J/K)`. -/
theorem passes_of_boundedSpanTest (u : ∀ w, O.Logarithm (Lw w))
    (hv : ∀ w, ‖(ℓ : Lw w)‖ < 1) (y : ∀ w, J.Point (Lw w))
    (h : BoundedSpanTest ℓ y
      (Set.range fun P : J.Point K => fun w => J.map (Algebra.ofId K (Lw w)) P)) :
    OriginChart.passes u ℓ y := by
  obtain ⟨c, hc⟩ := exists_coefficients_of_boundedSpanTest u hv y h
  exact (OriginChart.passes_iff u ℓ y).mpr ⟨c, fun w => (hc w).symm⟩

end SectionConjecture.PartI
