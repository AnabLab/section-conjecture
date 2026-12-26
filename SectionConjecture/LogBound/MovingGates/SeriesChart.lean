import SectionConjecture.LogBound.MovingGates.WordSum

/-!
# The homogeneous data of a multivariate chart

Trperiod 779–815. Use the original coefficient on a regular
group entry and the numerator after radial integration on a
logarithmic entry. The constant term is allowed its own denominator.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Real

variable {J S F : Type} [Field F] {φ : F →+* qbar}
  {w : S → ℕ} {a : ℕ} {A L : ℝ}

/-- Recover the coefficient of the radial differential at positive
degree. Degree zero is handled by the chart centre. -/
def raw (w j : ℕ) (x : F) :=
  if j = 0 then 0 else if w = 0 then x else (j : F) * x

/-- Bounds after the fixed integer scaling, before the extra prime power. -/
structure Expansion (φ : F →+* qbar) (w : S → ℕ) (J : Type) (a : ℕ) (A L : ℝ) where
  series : S → MvPowerSeries J F
  clears : ∀ i, IsIntegral ℤ ((a : qbar) * φ (MvPowerSeries.coeff 0 (series i)))
  size : ∀ i, ∀ o : Emb qbar, o.base = none →
    o.abv (φ (MvPowerSeries.coeff 0 (series i))) ≤ exp A
  integral : ∀ i (d : J →₀ ℕ), 0 < d.degree →
    IsIntegral ℤ (φ (raw (w i) d.degree (MvPowerSeries.coeff d (series i))))
  growth : ∀ i, ∀ (o : Emb qbar) (d : J →₀ ℕ), 0 < d.degree →
    o.abv (φ (raw (w i) d.degree (MvPowerSeries.coeff d (series i)))) ≤
      exp (o.arch (L * d.degree))

namespace Expansion

variable [Fintype J] (D : Expansion φ w J a A L)

private theorem word_cases (i : S) (j : ℕ) (s : Fin j → J) :
    wordCoeff (D.series i) j s = 0 ∨
      ∃ d : J →₀ ℕ, j = d.degree ∧
        wordCoeff (D.series i) j s = MvPowerSeries.coeff d (D.series i) := by
  by_cases h : (⟨j, s⟩ : Σ j, Fin j → J) ∈ Set.range index
  · obtain ⟨d, hd⟩ := h
    exact Or.inr ⟨d, congrArg Sigma.fst hd.symm,
      (congrArg (fun t : Σ j, Fin j → J => wordCoeff (D.series i) t.1 t.2) hd.symm).trans
        (wordCoeff_index _ d)⟩
  · exact Or.inl (wordCoeff_zero _ h)

/-- No extra degree factor is lost by choosing a word for each monomial. -/
def chart : Chart φ S J a A L where
  center i := MvPowerSeries.coeff 0 (D.series i)
  coeff i j s := raw (w i) j (wordCoeff (D.series i) j s)
  clears := D.clears
  size := D.size
  integral i j s := by
    rcases j.eq_zero_or_pos with rfl | hj
    · simp [raw, isIntegral_zero]
    rcases D.word_cases i j s with h | ⟨d, rfl, h⟩
    · simp [h, raw, isIntegral_zero]
    · rw [h]
      exact D.integral i d hj
  growth i v j hj s := by
    rcases D.word_cases i j s with h | ⟨d, rfl, h⟩
    · simpa [raw, h] using (exp_pos (v.arch (L * j))).le
    · rw [h]
      exact D.growth i v d hj

theorem numerator_chart (i : S) (j : ℕ) (s : Fin j → J) :
    numerator (w i) (D.chart.coeff i) j s = (j : F) * wordCoeff (D.series i) j s := by
  by_cases hj : j = 0
  · simp [numerator, chart, raw, hj]
  by_cases hw : w i = 0 <;> simp [numerator, chart, raw, hj, hw]

end Expansion
end
end SectionConjecture.LogBound.MovingGates.Radial.Ground
