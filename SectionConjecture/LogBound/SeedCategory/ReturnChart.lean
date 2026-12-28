import SectionConjecture.LogBound.SeedCategory.PickRead
import SectionConjecture.LogBound.SeedCategory.FixedTemplate

/-!
# Reading a certified packet on the original detector

Trmark 95–111. The chosen step may be on a new gauge. Its
landing still has the coordinates of the original return.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula

open Matrix
open scoped Classical PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Pivot Transport Period Nonstandard

variable {R P : Type} [CommRing R] [Tangent.Current]
    {n : FI} {H : HodgeEstimate n} {φ : P → R →+* ℂ} {j : P → EmbeddingReturn H.B.D}
    {g : GaugeAt φ H j} (c : Formula g)

local notation "η" => (g.f ∘ H.B.face.X)

private theorem coord_of_step (i : H.ι) :
    ∀ᵂ M, ∀ {Y : EstimateFamily ☆n} (d : Gauge H) (w : SeedCategory.Labels n)
      (v : Y.Step) (m : ★P) (a : Ax Y), ☆(Y = regauge H d w) →
      ☆(HEq v (j m)) → ☆(HEq a i) →
      ☆(H.basePt (j m).y i) = loc Y (Y.landing v) a := by
  eventually M =>
  intro Y d w v m a hr hv ha
  transfer [hr, hv, ha]
  subst Y
  obtain rfl := eq_of_heq hv
  obtain rfl := eq_of_heq ha
  rfl

/-- `PacketChart.base` and the constants for both frame and connection.
All variables come from the same marked lift at one pick. -/
theorem return_chart (s t : R) :
    ∀ᵂ M, ∀ [AutWorld M] [Finite (Ix.E ☆n)] {Y : EstimateFamily ☆n}
      [Finite (Ax Y)] {S : Scale} {y : Y.Mark} (r : CompatibleFrame Y S y)
      {cost : ℕ} {v : S.Pick → Y.Step} (_h : Y.Cert S cost y v)
      (p : S.Pick) (m : ★P) (ψ : R →+* S.K) (u : H.ι ≃ Ax Y)
      (d : Gauge H) (w : SeedCategory.Labels n), ☆(Y = regauge H d w) →
      ☆(HEq ⬡(v p) (j m)) → (∀ i : H.ι, ☆(HEq ⬡(u i) i)) →
      (∀ a ∈ c.tests s t, S.twist p (ψ a) = ☆(φ m a)) →
      (∀ b, (S.K.subtype.comp ψ).comp (FaceFormula.coeff g.f) (Module.finBasis ℚ H.E b) =
        ☆(algebraMap H.E ℂ (Module.finBasis ℚ H.E b))) ∧
      ∀ i : H.ι, ψ (η i) = r.b (u i) := by
  have he := Filter.eventually_all.mpr fun i => coord_of_step (j := j) i
  have local_read : ∀ᵂ M, ∀ [AutWorld M] [Finite (Ix.E ☆n)] {Y : EstimateFamily ☆n}
      {S : Scale} {y : Y.Mark} {cost : ℕ} {v : S.Pick → Y.Step},
      Y.Cert S cost y v → ∀ (d : Gauge H) (w : SeedCategory.Labels n),
      ☆(Y = regauge H d w) → S.Over ☆H.E := by
    eventually M =>
    intro _ _ Y S y cost v cert d w hr
    have ho := cert.rooted.over
    unfold Scale.Over at *
    transfer [ho, hr]
    subst Y
    exact ho
  refine ((he.and local_read).and ((c.pick_read s t).and lands)).mono ?_
  intro M hs _ _ _ Y _ S y r cost v cert p m ψ u d w hr hv hu ht
  obtain ⟨hb,hx⟩ := hs.2.1 p m ψ (hs.1.2 cert d w hr) ht
  refine ⟨hb, fun i => (S.twist p).injective ?_⟩
  exact (hx i).trans ((hs.1.1 i d w (v p) m (u i) hr hv (hu i)).trans
    (hs.2.2 r cert p (u i)).symm)

end SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula
