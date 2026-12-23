import SectionConjecture.LogBound.Complexity.Archimedean
import SectionConjecture.LogBound.Division.Valid

/-!
# Cleared equation lists in Lemma 12.2

The exponent has already been fixed on the duplication law. The
constants and the number field are chosen before varying the level
or the jet order. Clearing denominators preserves both the specified
monomial factors and all ranks proved for the original list.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Complexity

open AV Vertical Division

noncomputable section

variable {k σ ρ : Type} [Field k] [CharZero k] {G : AbVar k} {O : OriginChart G}
  {n h : ℕ} {V : Family G n} {s : V.Normalized O} {u : σ → O.R}
  {b : Tower s u} {E : Equations.Relations.System k (Slots σ ρ n) h}
  {a : Rate b.forms} {H : Clearing.Forms E.poly}

/-- Ground data and constants for the list. The rate a is supplied
as an input, before choosing the locus equations. -/
structure IntegralRows (a : Rate b.forms) (H : Clearing.Forms E.poly) where
  bounds : Bound a H
  ground : Ground bounds.constants

namespace IntegralRows

theorem exists_for [Algebra.IsAlgebraic ℚ k] [Finite σ] [Finite ρ]
    (a : Rate b.forms) (H : Clearing.Forms E.poly) : Nonempty (IntegralRows a H) := by
  obtain ⟨P⟩ := Bound.exists_for a H
  obtain ⟨K⟩ := Ground.exists_for P.finite
  exact ⟨⟨P, K⟩⟩

variable (L : IntegralRows a H)

/-- The exponent of the common denominator in the integral rows.
Thus the size cost is O_R(D^e), D = 2^r and e fixed before R. -/
def order (r R : ℕ) := (R + L.bounds.size) * (2 ^ r) ^ a.exponent

/-- The cleared equations at division level r and jet cutoff R. -/
def rows (r R : ℕ) := L.ground.clear (L.order r R) ∘ b.equations H r R

/-- They are still the chosen monomial multiples of one base list. -/
theorem multiples (r R : ℕ) :
    L.rows r R = Equations.Jet.equations R
      (L.ground.clear (L.order r R) ∘ (b.level r).equations H b.chart (2 ^ r)) := by
  funext j
  simp only [rows, Function.comp_apply, Tower.equations, Equations.Jet.equations, Ground.clear]
  rw [mul_left_comm]

/-- One number field for all levels and orders, with integral
coefficients after clearing. -/
theorem coefficients (r R : ℕ) (j) (d : Slots σ ρ n →₀ ℕ) :
    AddMonoidAlgebra.coeff (L.rows r R j) d ∈ L.ground.field ∧
      IsIntegral ℤ (AddMonoidAlgebra.coeff (L.rows r R j) d) :=
  ⟨L.ground.in_field (L.bounds.rows r R j) _, L.ground.isIntegral (L.bounds.rows r R j) _⟩

/-- Total and Lie degrees of each integral row, with no D in the
second bound. -/
theorem degrees (r R : ℕ) (j) :
    (L.rows r R j).totalDegree ≤ L.order r R ∧
      ∀ d ∈ (L.rows r R j).support, Finsupp.weight lie d ≤ R + L.bounds.size := by
  have hs : (L.rows r R j).support = (b.equations H r R j).support := L.ground.support _ _
  have hd := L.bounds.degrees r R j
  exact ⟨(totalDegree_le_of_support_subset hs.le).trans hd.1, by rw [hs]; exact hd.2⟩

/-- One logarithmic coefficient bound, uniform over complex
embeddings, for all the monomial multiples. -/
theorem archimedean :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r R : ℕ) (j) (e : k →+* ℂ),
      Real.log (max 1 (mass (NumberField.place e) (L.rows r R j))) ≤ L.order r R * C := by
  obtain ⟨C, hc, he⟩ := L.ground.log_bound L.bounds.finite
  exact ⟨C, hc, fun r R j e => he (L.bounds.rows r R j) e⟩

variable {F : Type} [Field F] [Algebra k F]

/-- Cleared version of the vanishing and rank statement, with the
same quantifiers as `Tower.Valid`. -/
def Valid (y : Tuple O ρ n F) : Prop :=
  ∀ {M : Type} [Field M] [CharZero M] [Algebra k M] (f : F →ₐ[k] M)
    (r : ℕ) (q : O.R →ₐ[k] M), 2 ^ r • O.toChart.point q = O.toChart.point (y.map f).q →
    b.Allowed r q →
    let x := (y.map f).divide s (2 ^ r) q
    (∀ R j, aeval (x.entries u) (L.rows r R j) = 0) ∧
    ∀ (e : M →+* ℂ) (i R : ℕ), i + 1 ≤ R →
      Module.finrank ℂ (Equations.Jet.Ambient.Space ℂ (Slots σ ρ n) (i + 1)) -
        Module.finrank ℂ (Equations.Jet.images (i + 1) e (x.entries u) (L.rows r R)) ≤
          (i + 1) ^ (h - 1)

/-- Clearing requires no reduction of the set of allowed points. -/
theorem valid {y : Tuple O ρ n F} (hy : b.Valid H y) : L.Valid y := by
  intro M _ _ _ f r q hq hb x
  obtain ⟨hz, hr⟩ := hy f r q hq hb
  constructor
  · exact fun R j => (L.ground.vanish_iff _).mpr (hz R j)
  · intro e i R hi
    rw [rows, L.ground.images]
    exact hr e i R hi

end IntegralRows

end
end SectionConjecture.LogBound.Complexity
