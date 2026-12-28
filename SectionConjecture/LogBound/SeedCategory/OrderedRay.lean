import SectionConjecture.LogBound.SeedCategory.RayReindex
import SectionConjecture.LogBound.SeedCategory.ChartFuel
import SectionConjecture.LogBound.SeedCategory.FaceRays

/-!
# Ordered transport matrices on a paired ray

Trmark 95–111. Compare both coefficients of the normalized equation
and all exponents before taking its Laurent flag.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula

open Matrix
open scoped Classical PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Pivot

variable {R P K J B : Type} [CommRing R] [Tangent.Current] [Field K]
    {n : FI} {H : HodgeEstimate n} {φ : P → R →+* ℂ} {j : P → EmbeddingReturn H.B.D}
    {g : GaugeAt φ H j} (c : Formula g) [DecidableEq B]
    (e : n.α ≃ J) (u : H.ι ≃ B) (i : H.ι) (s : R) (ψ : R →+* K)

local notation "η" => (g.f ∘ H.B.face.X)

def orderedRay : FormalTransport K J :=
  ⟨(PowerSeries.C s • chartMatrix (η ∘ u.symm) (Pi.single (u i) s)
    (reorder e u (c.Pω i)) (reorder e u (c.Qω i))).map (PowerSeries.map ψ),
    (chartMatrix (η ∘ u.symm) (Pi.single (u i) s)
      (reorder e u c.Pg) (reorder e u c.Qg)).map (PowerSeries.map ψ), g.e ∘ e.symm⟩

theorem orderedRay_eq :
    let W := faceArc c.frame (c.conn i) g.f i s g.e K ψ
    let V := c.orderedRay e u i s ψ
    (∀ a b, V.ω (e a) (e b) = W.ω a b) ∧
      (∀ a b, V.G (e a) (e b) = W.G a b) ∧ ∀ a, V.e (e a) = W.e a := by
  have h : faceArc c.frame (c.conn i) g.f i s g.e K ψ =
      ⟨(PowerSeries.C s • chartMatrix η (Pi.single i s) (c.Pω i) (c.Qω i)).map
        (PowerSeries.map ψ),
        (chartMatrix η (Pi.single i s) c.Pg c.Qg).map (PowerSeries.map ψ), g.e⟩ :=
    arcAt_map ψ η i s c.Pg c.Qg (c.Pω i) (c.Qω i) g.e (c.units i)
  rw [h]
  simp [orderedRay, reorder_chart]

end SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula
