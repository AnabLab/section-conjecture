import SectionConjecture.LogBound.SeedCategory.ChartTread

/-!
# Ordinary formulae on the face of the detector

For #2721, #3672. The face of a boundary pair is one principal open.
Write a regular matrix there as entrywise fractions, with powers of the
defining equation as denominators. The same polynomials work at every
mark and after passage to a common coefficient ring for several inputs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {E : IntermediateField ℚ ℂ} {I n R : Type} [CommRing R]

/-- A single regular matrix with ordinary numerators and unit denominators. -/
structure FaceFormula (D : Plain E I) (A : Matrix n n D.A) where
  num : Matrix n n (MvPolynomial I E)
  den : Matrix n n (MvPolynomial I E)
  unit : ∀ i j, IsUnit (D.alg (den i j))
  eq : ∀ i j, A i j * D.alg (den i j) = D.alg (num i j)

namespace FaceFormula

variable {D : Plain E I} {A : Matrix n n D.A}

theorem exists_for (A : Matrix n n D.A) : Nonempty (FaceFormula D A) := by
  have h (i j : n) : ∃ p q : MvPolynomial I E, IsUnit (D.alg q) ∧
      A i j * D.alg q = D.alg p := by
    obtain ⟨⟨p,_,k,rfl⟩, hp⟩ := IsLocalization.surj (Submonoid.powers D.poly) (A i j)
    exact ⟨p, D.poly^k, by rw [map_pow]; exact D.unit.pow k, hp⟩
  choose p q hq hp using h
  exact ⟨Matrix.of p, Matrix.of q, hq, hp⟩

def coeff (f : D.A →+* R) := f.comp (algebraMap E D.A)

theorem eval_alg (f : D.A →+* R) (P : MvPolynomial I E) :
    P.eval₂ (coeff f) (f ∘ D.X) = f (D.alg P) := by
  rw [D.alg_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  rfl

variable (a : FaceFormula D A)

theorem specializes (f : D.A →+* R) (i j : n) :
    IsUnit ((a.den i j).eval₂ (coeff f) (f ∘ D.X)) ∧
    f (A i j) * (a.den i j).eval₂ (coeff f) (f ∘ D.X) =
      (a.num i j).eval₂ (coeff f) (f ∘ D.X) := by
  rw [eval_alg, eval_alg, ← map_mul, a.eq]
  exact ⟨(a.unit i j).map f, rfl⟩

theorem units_at (f : D.A →+* R) (i j : n) :
    IsUnit ((a.den i j).map (coeff f) |>.eval (f ∘ D.X)) := by
  rw [MvPolynomial.eval_map]
  exact (a.specializes f i j).1

theorem matrix_at (f : D.A →+* R) :
    Matrix.of (fun i j => ((a.num i j).map (coeff f)).eval (f ∘ D.X) *
      Ring.inverse (((a.den i j).map (coeff f)).eval (f ∘ D.X))) = A.map f := by
  ext i j
  obtain ⟨hu, he⟩ := a.specializes f i j
  rw [Matrix.of_apply, MvPolynomial.eval_map, MvPolynomial.eval_map, ← he, mul_assoc,
    Ring.mul_inverse_cancel _ hu, mul_one]
  rfl


/-- At any location defined over the chart constants, including marks that do
not factor through the given specialization of the coefficient ring. -/
theorem reads {L : Type} [Field L] (f : D.A →+* R) (ρ : R →+* L) (z : D.A →+* L)
    (he : ρ.comp (coeff f) = coeff z) (i j : n) :
    ((a.den i j).map (coeff f)).eval₂ ρ (z ∘ D.X) ≠ 0 ∧
    z (A i j) * ((a.den i j).map (coeff f)).eval₂ ρ (z ∘ D.X) =
      ((a.num i j).map (coeff f)).eval₂ ρ (z ∘ D.X) := by
  rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_map, he]
  exact ⟨(a.specializes z i j).1.ne_zero, (a.specializes z i j).2⟩

end FaceFormula

open FlagGeneration.GeometricDetection HodgeMetric Availability
open OAI.NumberTheory.Transcendence.Groups (FI)

variable [Tangent.Current]

/-- The frame and the connection on the chosen axis have simultaneous
ordinary formulae, at all marks of the original detector. -/
theorem exists_detector_formula {n : FI} (Y : HodgeEstimate n.α)
    (g : Matrix n n Y.B.A) (j : Y.ι) :
    ∃ (a : FaceFormula Y.B.face (sheet g)) (b : FaceFormula Y.B.face (form Y.V j)),
    ∀ {R : Type} [CommRing R] (f : Y.B.D.A →+* R) (ρ : R →+* ℂ),
      ρ.comp (FaceFormula.coeff f) = algebraMap Y.E ℂ →
      ∀ (z : Y.B.D.Mark) (u v : n.α),
        (((a.den u v).map (FaceFormula.coeff f)).eval₂ ρ (Y.basePt z) ≠ 0 ∧
        chartFrame Y g z u v * ((a.den u v).map (FaceFormula.coeff f)).eval₂ ρ (Y.basePt z) =
          ((a.num u v).map (FaceFormula.coeff f)).eval₂ ρ (Y.basePt z)) ∧
        (((b.den u v).map (FaceFormula.coeff f)).eval₂ ρ (Y.basePt z) ≠ 0 ∧
        connectionEntry Y z j u v * ((b.den u v).map (FaceFormula.coeff f)).eval₂ ρ (Y.basePt z) =
          ((b.num u v).map (FaceFormula.coeff f)).eval₂ ρ (Y.basePt z)) := by
  obtain ⟨a⟩ := FaceFormula.exists_for (D := Y.B.face) (sheet g)
  obtain ⟨b⟩ := FaceFormula.exists_for (D := Y.B.face) (form Y.V j)
  refine ⟨a, b, ?_⟩
  intro R _ f ρ he z u v
  have eq : ρ.comp (FaceFormula.coeff f) =
      FaceFormula.coeff (D := Y.B.face) (Y.B.D.loc z).toRingHom := by
    rw [he]
    exact RingHom.ext fun x => ((Y.B.D.loc z).commutes x).symm
  exact ⟨a.reads f ρ _ eq u v, b.reads f ρ _ eq u v⟩

end SectionConjecture.LogBound.SeedCategory.GenericArcs
