import SectionConjecture.LogBound.InverseChart.IntegralValue

/-!
# One arithmetic choice for the inverse and its regular functions

Trperiod 779–795. Fix the number field and denominator simultaneously
for any finite family of functions. No enlargement depends on the
degree of truncation or the point of division.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries

variable {k R σ ι : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Fintype σ] {q : R →ₐ[k] k} {u : σ → R}

/-- A formal inverse with the finite coefficient data for a family
of functions regular at the origin. -/
structure ArithmeticChart (b : Parameters q u) (r : ι → Regular q) where
  system : System k b.J σ
  solves : system.Solves b.coord (shift q u)
  formula : ∀ i, Regular.Formula (r i) u
  ground : Complexity.Ground (system.data ∪ ⋃ i, (formula i).data)

namespace ArithmeticChart

variable {b : Parameters q u} {r : ι → Regular q}

theorem exists_for [Algebra.IsAlgebraic ℚ k] [Finite ι] (b : Parameters q u)
    (r : ι → Regular q) (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    Nonempty (ArithmeticChart b r) := by
  obtain ⟨S, hs⟩ := b.system hu
  let w := fun i => (Regular.Formula.exists_for (r i) u hu).some
  obtain ⟨G⟩ := Complexity.Ground.exists_for
    (S.finite.union (Set.finite_iUnion fun i => (w i).finite))
  exact ⟨⟨S, hs, w, G⟩⟩

variable (D : ArithmeticChart b r) {F : IntermediateField ℚ k} {m : ℕ}

/-- This conclusion holds for the chosen field and all later enlargements. -/
theorem coefficients (hF : D.ground.field ≤ F)
    (hm : 0 < m) (hd : D.ground.den ∣ m)
    {f : R →ₐ[k] b.Series} (hf : b.IsInverse f)
    (i : ι) {y : b.Series}
    (hy : scale b.J (m ^ 2 : k) (f (r i).den) * y =
      scale b.J (m ^ 2 : k) (f (r i).num)) (d : b.J →₀ ℕ) :
    coeff d y ∈ F ∧ (d ≠ 0 → IsIntegral ℤ (coeff d y)) := by
  obtain ⟨hs, h₀⟩ := b.formal_solution D.solves hf
  let g := (scale b.J (m ^ 2 : k)).comp f
  have hg (a : R) : constantCoeff (g a) = q a :=
    (scale_constant _ _).trans (hf.origin a)
  have hx := hs.integral h₀ D.ground (fun _ h => Or.inl h) hF hm hd
  exact (D.formula i).coefficients D.ground hF hm hd
    (fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)) hg hx hy d

end ArithmeticChart
end
end SectionConjecture.LogBound.InverseChart
