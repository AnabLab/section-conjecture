import SectionConjecture.LogBound.SeedCategory.FixedTemplate
import SectionConjecture.LogBound.SeedCategory.FaceRays

/-!
# The ordinary detector on its actual face

Trperiod 1129–1155 and trmark 95–111. Choose an adapted frame on
the original detector before the scale, using one point of the
common source. Its determinant after pullback is a function on
that source which is nonzero at that point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open Matrix
open scoped Classical
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Period

variable [Tangent.Current] {A : Hall} {n : FI} {H : HodgeEstimate n}

/-- A single adapted frame at one point of the common source. -/
structure FaceChoice (H : HodgeEstimate n) (a : Pass A H.hall) (x : A.Mark) where
  g : Matrix n n H.B.A
  e : n → ℤ
  adapted : H.V.Adapts g e
  regular : IsUnit (chartFrame H g (a.lift x))

namespace FaceChoice

theorem exists_of_good (h : H.V.Good) (a : Pass A H.hall) (x : A.Mark) :
    Nonempty (FaceChoice H a x) := by
  obtain ⟨g, e, had, hu⟩ := h.cover (H.B.base.pt (H.B.D.loc (a.lift x)))
  exact ⟨g, e, had, hu⟩

variable {X : SystemData} {w : DetectorData X H} {m d k : ℕ}

/-- Use the very matrix supplied by the fixed template at the chosen
mark. The detector pass can also be pulled back to a common hall. -/
def fromBounds (a : Pass A X.X.H) (x : A.Mark) (g : Matrix n n H.B.A) (e : n → ℤ)
    (h : (regaugeData w g e).SatisfiesBounds m d k (a.lift x)) :
    FaceChoice H (w.j.comp a) x :=
  ⟨g, e, h.boundedGauge.adapts, h.boundedGauge.unit⟩

theorem exists_of_template (a : Pass A X.X.H) (x : A.Mark)
    (h : ∀ z, ∃ g e, (regaugeData w g e).SatisfiesBounds m d k z) :
    ∃ q : FaceChoice H (w.j.comp a) x,
      (regaugeData w q.g q.e).SatisfiesBounds m d k (a.lift x) := by
  obtain ⟨g,e,he⟩ := h (a.lift x)
  exact ⟨fromBounds a x g e he, he⟩

variable {a : Pass A H.hall} {x : A.Mark} (q : FaceChoice H a x)

/-- Determinant on the source, before passing to any localization. -/
def pivot : A.A := ((sheet q.g).map a.ψ).det

theorem regular_pivot : IsUnit (A.eval x q.pivot) := by
  rw [pivot, RingHom.map_det, RingHom.mapMatrix_apply, a.eval_matrix,
    ← isUnit_iff_isUnit_det]
  exact q.regular

theorem pivot_ne : q.pivot ≠ 0 :=
  fun h => q.regular_pivot.ne_zero (by rw [h, map_zero])

variable {R P : Type} [CommRing R] (f : A.A →+* R)
    (v : P → EmbeddingReturn A) (φ : P → R →+* ℂ)

/-- Both specializations use the actual detector pass at the target
of the return. Use the chosen adapted gauge for the ordinary template. -/
def atPass (h : ∀ p, (φ p).comp f = A.eval (v p).y) (hu : IsUnit (f q.pivot)) :
    GaugeAt φ (regauge H q.g q.e) (fun p => (v p).pass a) where
  f := f.comp a.ψ
  returnAt p := (congrArg (fun b => RingHom.comp b a.ψ) (h p)).trans
    (a.eval_lift (v p).y).symm
  g := q.g
  e := q.e
  original := q.adapted
  adapted := q.adapted
  unit := by
    rw [pivot, RingHom.map_det, RingHom.mapMatrix_apply, ← isUnit_iff_isUnit_det] at hu
    exact hu

end FaceChoice
end SectionConjecture.LogBound.SeedCategory.GenericArcs
