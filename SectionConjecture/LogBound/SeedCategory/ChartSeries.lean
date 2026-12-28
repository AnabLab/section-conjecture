import SectionConjecture.LogBound.SeedCategory.GenericArcs

/-!
# Rational data along a line over the ordinary coefficient ring

Part of #2721. The point and the direction can satisfy relations. A denominator
which is a unit at the centre works on every specialization of the chosen chart.
Its inverse is taken in the ordinary power series ring before specialization.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open PowerSeries
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

variable {R K I n : Type} [CommRing R] [Field K]

/-- Substitute the formal line of centre η and velocity a. -/
def chartLine (η a : I → R) (P : MvPolynomial I R) : R⟦X⟧ :=
  MvPolynomial.eval₂ C (fun b => C (η b) + X * C (a b)) P

theorem constant_chartLine (η a : I → R) (P : MvPolynomial I R) :
    constantCoeff (chartLine η a P) = P.eval η := by
  rw [chartLine, MvPolynomial.eval₂_comp_left]
  change _ = MvPolynomial.eval₂ (RingHom.id R) η P
  congr 1
  funext b
  simp

theorem map_chartLine (ψ : R →+* K) (η a : I → R) (P : MvPolynomial I R) :
    PowerSeries.map ψ (chartLine η a P) =
      lineSubst (ψ ∘ η) (ψ ∘ a) (P.map ψ) := by
  rw [chartLine, lineSubst, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map]
  congr 1
  · ext z
    simp
  · funext b
    simp

/-- Series of P/Q on the open where Q(η) is a unit. -/
def chartSeries (η a : I → R) (P Q : MvPolynomial I R) : R⟦X⟧ :=
  chartLine η a P * Ring.inverse (chartLine η a Q)

theorem map_chartSeries (ψ : R →+* K) (η a : I → R) (P Q : MvPolynomial I R)
    (hq : IsUnit (Q.eval η)) :
    PowerSeries.map ψ (chartSeries η a P Q) =
      lineSeries (ψ ∘ η) (ψ ∘ a) (P.map ψ) (Q.map ψ) := by
  have hu : IsUnit (chartLine η a Q) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constant_chartLine]
    exact hq
  have hn := hu.map (PowerSeries.map ψ)
  rw [PowerSeries.isUnit_iff_constantCoeff] at hn
  rw [chartSeries, lineSeries, map_mul, ← map_chartLine, ← map_chartLine]
  congr 1
  apply left_inv_eq_right_inv
  · rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
  · exact PowerSeries.mul_inv_cancel _ hn.ne_zero

/-- Chart matrix in the ring, prior to choosing a field or a point. -/
def chartMatrix (η a : I → R) (P Q : Matrix n n (MvPolynomial I R)) :
    Matrix n n R⟦X⟧ := Matrix.of fun i j => chartSeries η a (P i j) (Q i j)

/-- A single determinant at the centre suffices for all slopes in this chart. -/
theorem chartMatrix_unit [Fintype n] [DecidableEq n] (η a : I → R)
    (P Q : Matrix n n (MvPolynomial I R)) (hQ : ∀ i j, IsUnit ((Q i j).eval η))
    (hM : IsUnit (Matrix.of fun i j => (P i j).eval η * Ring.inverse ((Q i j).eval η))) :
    IsUnit (chartMatrix η a P Q) := by
  have hm : (chartMatrix η a P Q).map constantCoeff =
      Matrix.of fun i j => (P i j).eval η * Ring.inverse ((Q i j).eval η) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, chartMatrix, Matrix.of_apply, Matrix.of_apply, chartSeries,
      map_mul, constant_chartLine]
    congr 1
    have hu : IsUnit (chartLine η a (Q i j)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, constant_chartLine]
      exact hQ i j
    refine left_inv_eq_right_inv ?_ (Ring.mul_inverse_cancel _ (hQ i j))
    · rw [← constant_chartLine η a (Q i j), ← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
  rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
    RingHom.mapMatrix_apply, hm, ← Matrix.isUnit_iff_isUnit_det]
  exact hM

/-- The ordinary arc for an arbitrary slope. The connection along the
chosen axis is multiplied by the slope. This applies at slope zero too. -/
def arcAt (η : I → K) [DecidableEq I] (j : I) (s : K)
    (Pg Qg Pω Qω : Matrix n n (MvPolynomial I K)) (e : n → ℤ) :
    FormalTransport K n where
  ω := Matrix.of fun u v => C s * lineSeries η (Pi.single j s) (Pω u v) (Qω u v)
  G := Matrix.of fun u v => lineSeries η (Pi.single j s) (Pg u v) (Qg u v)
  e := e

variable [DecidableEq I]

theorem arcAt_one (η : I → K) (j : I)
    (Pg Qg Pω Qω : Matrix n n (MvPolynomial I K)) (e : n → ℤ) :
    arcAt η j 1 Pg Qg Pω Qω e = genericTransport η j Pg Qg Pω Qω e := by
  simp [arcAt, genericTransport]

/-- Ordinary matrices producing the actual field-valued transport data.
No injection from a generic fraction field is assumed. -/
theorem arcAt_map (ψ : R →+* K) (η : I → R) (j : I) (s : R)
    (Pg Qg Pω Qω : Matrix n n (MvPolynomial I R)) (e : n → ℤ)
    (hQ : ∀ u v, IsUnit ((Qg u v).eval η) ∧ IsUnit ((Qω u v).eval η)) :
    arcAt (ψ ∘ η) j (ψ s) (Pg.map (MvPolynomial.map ψ)) (Qg.map (MvPolynomial.map ψ))
      (Pω.map (MvPolynomial.map ψ)) (Qω.map (MvPolynomial.map ψ)) e =
      ⟨(C s • chartMatrix η (Pi.single j s) Pω Qω).map (PowerSeries.map ψ),
        (chartMatrix η (Pi.single j s) Pg Qg).map (PowerSeries.map ψ), e⟩ := by
  have he : ψ ∘ (Pi.single j s : I → R) = Pi.single j (ψ s) := by
    funext i
    by_cases h : i = j
    · subst i; simp
    · simp [Pi.single_eq_of_ne h]
  unfold arcAt
  congr 1
  · refine Matrix.ext fun u v => ?_
    simp only [Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      chartMatrix, map_mul, map_C, map_chartSeries ψ _ _ _ _ (hQ u v).2, he]
  · refine Matrix.ext fun u v => ?_
    simp only [Matrix.of_apply, Matrix.map_apply, chartMatrix,
      map_chartSeries ψ _ _ _ _ (hQ u v).1, he]

end SectionConjecture.LogBound.SeedCategory.GenericArcs
