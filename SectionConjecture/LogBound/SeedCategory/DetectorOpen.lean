import SectionConjecture.LogBound.SeedCategory.DetectorFace

/-!
# Choosing the open for a finite family of detectors

Trmark 95–111. All occurrences use their prescribed detector passes,
with the bounded gauges selected at the same mark. Invert one
determinant product before the later choice of any lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open Matrix
open scoped Classical
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Period

variable [Tangent.Current]

/-- One ordinary occurrence, retaining the entire template statement
at its fixed order. -/
structure DetectorOn (A : Hall) where
  X : SystemData
  n : FI
  H : HodgeEstimate n
  w : DetectorData X H
  a : Pass A X.X.H
  m : ℕ
  d : ℕ
  k : ℕ
  bounds : ∀ z, ∃ g e, (regaugeData w g e).SatisfiesBounds m d k z

namespace DetectorOn

variable {A : Hall} (b : DetectorOn A) (x : A.Mark)

def choice : FaceChoice b.H (b.w.j.comp b.a) x :=
  (FaceChoice.exists_of_template b.a x b.bounds).choose

theorem bounded :
    (regaugeData b.w (b.choice x).g (b.choice x).e).SatisfiesBounds b.m b.d b.k (b.a.lift x) :=
  (FaceChoice.exists_of_template b.a x b.bounds).choose_spec

/-- The packet family remains available with this ordinary choice of
gauge. The family can still choose a new gauge at each later mark. -/
theorem packets [HodgeMetric.Rules] :
    PacketsOn (regaugeData b.w (b.choice x).g (b.choice x).e) b.m b.d :=
  fixed_packet _ b.bounds

/-- A regauging does not change the detector's return or comparison. -/
theorem original (v : EmbeddingReturn A) :
    (regauge b.H (b.choice x).g (b.choice x).e).shot (v.pass (b.w.j.comp b.a)) =
      b.H.shot (b.w.give (v.pass b.a)) := rfl

variable {I : Type} [Fintype I] (B : I → DetectorOn A)

/-- The same open works across all positions, including repetitions. -/
def product : A.A := ∏ i, ((B i).choice x).pivot

theorem regular_product : IsUnit (A.eval x (product x B)) := by
  rw [product, map_prod]
  exact IsUnit.prod_iff.mpr fun i _ => ((B i).choice x).regular_pivot

theorem product_ne : product x B ≠ 0 :=
  fun h => (regular_product x B).ne_zero (by rw [h, map_zero])

variable {R P : Type} [CommRing R] (f : A.A →+* R)
    (v : P → EmbeddingReturn A) (φ : P → R →+* ℂ)

theorem unit_pivot (hu : IsUnit (f (product x B))) (i : I) :
    IsUnit (f ((B i).choice x).pivot) := by
  rw [product, map_prod] at hu
  exact IsUnit.prod_iff.mp hu i (Finset.mem_univ _)

/-- The detector face at the actual target of each return, also valid
on any further localization with the same evaluations. -/
def chart (h : ∀ p, (φ p).comp f = A.eval (v p).y) (hu : IsUnit (f (product x B))) (i : I) :
    GaugeAt φ (regauge (B i).H ((B i).choice x).g ((B i).choice x).e)
      (fun p => (B i).w.give ((v p).pass (B i).a)) :=
  ((B i).choice x).atPass f v φ h (unit_pivot x B f hu i)

end DetectorOn
end SectionConjecture.LogBound.SeedCategory.GenericArcs
