import SectionConjecture.LogBound.SeedCategory.FaceFormula

/-!
# Two rays of one ordinary detector

Trperiod 1129–1155 and trmark 95–111. The chart, gauge, exponents
and the formula for the frame are fixed before specialization. The
connection has one formula per axis. Its value is multiplied by the
actual slope, including at zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open Matrix
open scoped Classical PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability

variable {R P : Type} [CommRing R] [Tangent.Current] {n : FI} {Y : HodgeEstimate n}
    {φ : P → R →+* ℂ} {j : P → EmbeddingReturn Y.B.D}

/-- Geometric input on the chosen open. Invertibility is required
on this open, while adaptedness has its original conditional meaning. -/
structure GaugeAt (φ : P → R →+* ℂ) (Y : HodgeEstimate n) (j : P → EmbeddingReturn Y.B.D) where
  f : Y.B.D.A →+* R
  returnAt : ∀ p, (φ p).comp f = Y.B.D.eval (j p).y
  g : Matrix n n Y.B.A
  e : n → ℤ
  original : Y.V.Adapts Y.g Y.e
  adapted : Y.V.Adapts g e
  unit : IsUnit ((sheet g).map f)

/-- One presentation on the entire face. -/
structure Formula (g : GaugeAt φ Y j) where
  frame : FaceFormula Y.B.face (sheet g.g)
  conn : ∀ i : Y.ι, FaceFormula Y.B.face (form Y.V i)

namespace Formula

variable {g : GaugeAt φ Y j} (c : Formula g)

def Pg := c.frame.num.map (MvPolynomial.map (FaceFormula.coeff g.f))
def Qg := c.frame.den.map (MvPolynomial.map (FaceFormula.coeff g.f))
def Pω (i : Y.ι) := (c.conn i).num.map (MvPolynomial.map (FaceFormula.coeff g.f))
def Qω (i : Y.ι) := (c.conn i).den.map (MvPolynomial.map (FaceFormula.coeff g.f))

local notation "η" => (g.f ∘ Y.B.face.X)

theorem nonempty (g : GaugeAt φ Y j) : Nonempty (Formula g) := by
  let a := (FaceFormula.exists_for (D := Y.B.face) (sheet g.g)).some
  let b (i : Y.ι) := (FaceFormula.exists_for (D := Y.B.face) (form Y.V i)).some
  exact ⟨a, b⟩

theorem units (i : Y.ι) (a b : n) :
    IsUnit ((c.Qg a b).eval η) ∧ IsUnit ((c.Qω i a b).eval η) :=
  ⟨c.frame.units_at g.f a b, (c.conn i).units_at g.f a b⟩

theorem unit_frame (i : Y.ι) (s : R) :
    IsUnit (chartMatrix η (Pi.single i s) c.Pg c.Qg) := by
  apply chartMatrix_unit _ _ _ _ (fun a b => (c.units i a b).1)
  exact (c.frame.matrix_at g.f).symm ▸ g.unit

theorem constants (p : P) :
    (φ p).comp (FaceFormula.coeff g.f) = algebraMap Y.E ℂ := by
  rw [FaceFormula.coeff, ← RingHom.comp_assoc, g.returnAt]
  exact RingHom.ext fun a => ((Y.B.D.loc (j p).y).commutes a)

/-- Both readings use the same coefficients at every mark, including
ones away from the open where the chosen frame is invertible. -/
theorem readings (ρ : R →+* ℂ)
    (h : ρ.comp (FaceFormula.coeff g.f) = algebraMap Y.E ℂ)
    (z : Y.B.D.Mark) (i : Y.ι) (a b : n) :
    ((c.Qg a b).eval₂ ρ (Y.basePt z) ≠ 0 ∧
      chartFrame Y g.g z a b * (c.Qg a b).eval₂ ρ (Y.basePt z) =
        (c.Pg a b).eval₂ ρ (Y.basePt z)) ∧
    ((c.Qω i a b).eval₂ ρ (Y.basePt z) ≠ 0 ∧
      connectionEntry Y z i a b * (c.Qω i a b).eval₂ ρ (Y.basePt z) =
        (c.Pω i a b).eval₂ ρ (Y.basePt z)) := by
  have e : ρ.comp (FaceFormula.coeff g.f) =
      FaceFormula.coeff (D := Y.B.face) (Y.B.D.loc z).toRingHom := by
    rw [h]
    exact RingHom.ext fun x => ((Y.B.D.loc z).commutes x).symm
  exact ⟨c.frame.reads g.f ρ _ e a b, (c.conn i).reads g.f ρ _ e a b⟩

/-- The coordinates at the designated return are those at its target,
where the shot reads the period and the Betti flag. -/
theorem coordinates (p : P) :
    (φ p) ∘ η = Y.basePt (j p).y :=
  funext fun a => DFunLike.congr_fun (g.returnAt p) (Y.B.face.X a)

theorem at_return (p : P) :
    ((sheet g.g).map g.f).map (φ p) = chartFrame Y g.g (j p).y ∧
    IsUnit (chartFrame Y g.g (j p).y) := by
  have h : ((sheet g.g).map g.f).map (φ p) = chartFrame Y g.g (j p).y :=
    Matrix.ext fun a b => DFunLike.congr_fun (g.returnAt p) (sheet g.g a b)
  exact ⟨h, h ▸ (φ p).mapMatrix.isUnit_map g.unit⟩

end Formula
end SectionConjecture.LogBound.SeedCategory.GenericArcs
