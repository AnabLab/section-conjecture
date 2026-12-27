import SectionConjecture.LogBound.SeedCategory.ChartFuel
import SectionConjecture.LogBound.SeedCategory.FaceRays

/-!
# Reading the face formula on a prescribed series map

Trperiod 1129–1155. Keep the ordinary fractions even when the
input specifies its formal line by a ring homomorphism. Evaluating
the fractions along this line recovers the prescribed map itself.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open Matrix PowerSeries Pivot
open scoped PowerSeries
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection

variable {E : IntermediateField ℚ ℂ} {I J R : Type} [CommRing R]
    {D : Plain E I} {A : Matrix J J D.A} (F : D.A →+* R)
    (u : I → R) (τ : D.A →+* R⟦X⟧)
    (hc : ∀ b : E, τ (algebraMap E D.A b) = C (F (algebraMap E D.A b)))
    (hx : ∀ i, τ (D.X i) = C (F (D.X i)) + X * C (u i))

include hc hx in
theorem FaceFormula.on_line (a : FaceFormula D A) :
    chartMatrix (F ∘ D.X) u (a.num.map (MvPolynomial.map (FaceFormula.coeff F)))
      (a.den.map (MvPolynomial.map (FaceFormula.coeff F))) = A.map τ := by
  have h (p : MvPolynomial I E) :
      chartLine (F ∘ D.X) u (p.map (FaceFormula.coeff F)) =
        p.eval₂ (FaceFormula.coeff τ) (τ ∘ D.X) := by
    rw [chartLine, MvPolynomial.eval₂_map]
    exact congrArg₂ (fun c z => p.eval₂ c z) (RingHom.ext fun b => (hc b).symm)
      (funext fun i => (hx i).symm)
  ext i j
  simp only [chartMatrix, of_apply, map_apply, chartSeries, h]
  obtain ⟨hu,he⟩ := a.specializes τ i j
  rw [← he, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

variable [DecidableEq I] {ω : Matrix J J D.A}
    (a : FaceFormula D A) (b : FaceFormula D ω) (i : I) (s : R) (e : J → ℤ)

include hc in
/-- Include the actual velocity. In particular, at zero velocity the
connection vanishes and the frame still comes from the same formula. -/
theorem faceArc_on_line
    (hy : ∀ l, τ (D.X l) = C (F (D.X l)) + X * C (Pi.single i s l))
    {K : Type} [Field K] (ψ : R →+* K) :
    faceArc a b F i s e K ψ =
      ⟨C (ψ s) • ω.map ((PowerSeries.map ψ).comp τ),
        A.map ((PowerSeries.map ψ).comp τ), e⟩ := by
  unfold faceArc chartArc
  rw [arcAt_map ψ _ i s _ (a.den.map (MvPolynomial.map (FaceFormula.coeff F)))
    _ (b.den.map (MvPolynomial.map (FaceFormula.coeff F))) e
    (fun r t => ⟨a.units_at F r t, b.units_at F r t⟩)]
  rw [FaceFormula.on_line F _ τ hc hy a, FaceFormula.on_line F _ τ hc hy b]
  congr 1
  ext x y
  simp [Matrix.smul_apply]

end SectionConjecture.LogBound.SeedCategory.GenericArcs
