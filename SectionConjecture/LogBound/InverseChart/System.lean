import SectionConjecture.LogBound.InverseChart.Generators
import SectionConjecture.LogBound.InverseChart.Unique

/-!
# The fixed system for the inverse chart

Trperiod 779–795. Write the coordinates as linear terms in the
parameters plus quadratic expressions in the unknowns, with
polynomial multipliers. These equations hold in the coordinate
ring, for the formal inverse and at every actual point.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPolynomial

/-- The fixed linear part and the polynomial coefficients of the quadratic terms. -/
structure System (k J σ : Type) [Field k] where
  L : σ → J → k
  P : σ → σ × σ → MvPolynomial σ k

variable {k R J σ : Type} [Field k] [CommRing R] [Algebra k R] [Fintype σ]

/-- The system has no constant terms or pure linear unknowns. -/
def System.Solves [Fintype J] (S : System k J σ) {A : Type} [CommRing A] [Algebra k A]
    (x : J → A) (y : σ → A) : Prop :=
  ∀ i, y i = (∑ j, S.L i j • x j) + ∑ e, aeval y (S.P i e) * (y e.1 * y e.2)

theorem System.Solves.map [Fintype J] {S : System k J σ} {x : J → R} {y : σ → R}
    (h : S.Solves x y) {A : Type} [CommRing A] [Algebra k A] (f : R →ₐ[k] A) :
    S.Solves (f ∘ x) (f ∘ y) := by
  intro i
  simpa only [Function.comp_def, comp_aeval_apply, map_add, map_sum, map_smul, map_mul]
    using congrArg f (h i)

namespace Parameters

variable {q : R →ₐ[k] k} {u : σ → R} (b : Parameters q u)

theorem system (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ S : System k b.J σ, S.Solves b.coord (shift q u) := by
  choose P hP using fun i => quadratic_terms q u hu (b.rest_mem (u i))
  refine ⟨⟨fun i => b.slope (u i), P⟩, fun i => ?_⟩
  rw [hP i, rest, shift, diff_val]
  abel

/-- The same system for the formal inverse in the selected variables. -/
theorem formal_solution {S : System k b.J σ}
    (hs : S.Solves b.coord (shift q u)) {f : R →ₐ[k] b.Series} (hf : b.IsInverse f) :
    S.Solves MvPowerSeries.X (f ∘ shift q u) ∧
      ∀ i, MvPowerSeries.constantCoeff (f (shift q u i)) = 0 := by
  have he : f ∘ b.coord = MvPowerSeries.X := funext hf.parameter
  exact ⟨he ▸ hs.map f, fun i => (hf.origin _).trans (shift_zero q u i)⟩

end Parameters
end
end SectionConjecture.LogBound.InverseChart
