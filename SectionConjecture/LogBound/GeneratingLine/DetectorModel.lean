import SectionConjecture.LogBound.GeneratingLine.PairedModel
import SectionConjecture.LogBound.GeneratingLine.TargetPair

/-!
# Order the generating line with the detector's affine coefficients

Trmark 122–174 and trwindow 92–116. The auxiliary formula comes
before the requested finite sets on the spread. Add the actual two
coefficients to that list so they are available on every subsequent
ordered chart.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Polynomial
open scoped Classical

variable [Tangent.Current] {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {Y : Availability.HodgeEstimate n} {m : ℕ} (h : Pass H Y.hall)
    {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [CommRing E] [CommRing R] [IsDomain R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ}
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)
    (i : H.A →+* E) (a : Y.ι) (c : H.A)

set_option maxHeartbeats 400000 in
theorem detector_model (ready : Y.flower.Ready m)
    (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (y : H.Mark) (ref : H.eval y = z.comp i) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F) (le : Y.E ≤ F)
      (P : Formula (pairedCentre Y.G le) (pairedNormal F Y.ι)),
      ∀ {J : Type} [Finite J] (w : J → E) (s : Set E) (_ : s.Finite) (t : Set R) (_ : t.Finite),
      ∃ d : OrderedPair (p := p) (q := q) Y.B σ hz w (detectorPair h i a c p)
        (detectorCoeffs h i c ∪ s) t P, d.legs.Everywhere Y.V.toArithmeticSystem := by
  let l (j : Y.ι) := p (C (detectorBase h i j) + X * C ((Pi.single a (i c) : Y.ι → E) j))
  let r (j : Y.ι) := p (C (detectorBase h i j))
  have eq (j : Y.ι) :
      z (detectorBase h i j) = Y.B.face.coord (Y.hall.loc (h.lift y)) j := by
    change (z.comp i) (h.ψ _) = Y.hall.eval (h.lift y) _
    rw [h.eval_lift, ref]
    rfl
  have left : z ∘ q ∘ l = Y.B.face.coord (Y.hall.loc (h.lift y)) := by
    funext j
    change z ((q.comp p) _) = _
    rw [hq]
    simpa using eq j
  have right : z ∘ q ∘ r = Y.B.face.coord (Y.hall.loc (h.lift y)) := by
    funext j
    change z ((q.comp p) _) = _
    rw [hq]
    simpa using eq j
  obtain ⟨F, hF, le, P, take⟩ := paired_model σ hz l r Y.V.toArithmeticSystem Y.G
    ready.good.generates hf hp hq (by rw [left]; exact Y.B.face.good_coord _)
    (by rw [right]; exact Y.B.face.good_coord _)
  exact ⟨F, hF, le, P, fun w s hs t ht => take w _
    ((detectorCoeffs_finite h i c).union hs) t ht⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
