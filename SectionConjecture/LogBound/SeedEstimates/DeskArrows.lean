import SectionConjecture.LogBound.SeedEstimates.PlanDesk
import SectionConjecture.LogBound.SeedEstimates.ChartSquare
import SectionConjecture.LogBound.MarkedCharts.SeedFrames

/-!
# The two integral endpoints of each cleared incidence

Trmark 188–211 and 299–318. Every route uses the same source and target
systems as at the reference mark. Read the arrow cleared in their integral
bases, at any precision. This also applies to the distinct middle objects.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period Motion Grid DigitWindows
open scoped LaurentSeries

variable {H : Hall} {I : Type} [Fintype I] [DecidableEq I]
    {R : Type} [CommRing R] {φ : EmbeddingReturn H → R →+* ℂ}

/-- One system in the integral basis of a vertex, before fixing a finite level. -/
structure IntegralVertex (V : EmbeddingReturn H → PointComparison I) (g : GL I ℚ) where
  system : ArithmeticSystem 2 H I
  integral : system.Integral
  moves : ∀ q : EmbeddingReturn H, q.move system = Motion.read (Motion.frame g) ((V q).move 0)

/-- The frame torsors on the actual system of this vertex. -/
def IntegralVertex.frames {V : EmbeddingReturn H → PointComparison I} {g : GL I ℚ}
    (a : IntegralVertex V g) : MarkedCharts.SeedFrames H :=
  MarkedCharts.SeedFrames.ofIntegral a.integral

variable {i j : FI} {U : EmbeddingReturn H → PointComparison i} {V : EmbeddingReturn H → PointComparison j}
    {g : GL i.α ℚ} {h : GL j.α ℚ}

/-- Choose this once per object. The route comparison below works for
every choice at a shared endpoint. -/
def Plan.integralVertex [Tangent.Current]
    {F : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}
    (p : Plan φ i U F) (inputs : ∀ s ∈ p.inputs, OnDesk s.shot 1) :
    IntegralVertex U (p.basis (fun _ => 1)) :=
  let a := p.onDesk inputs
  ⟨a.choose, a.choose_spec.1, a.choose_spec.2⟩

/-- The chosen integer numerator commutes with arithmetic transport on the
whole desk. Both systems are tested with the same embedding return. -/
theorem Arrow.cleared_route {f : Arrow R i j} (hf : f.agrees φ U V)
    (a : IntegralVertex U g) (b : IntegralVertex V h)
    (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    let C := (f.framed g h).cleared.val.map (Int.castRingHom ℤ_[2])
    C * (a.integral.trZ s t r).val = (b.integral.trZ s t r).val * C := by
  obtain ⟨q, eq⟩ := route_return s t r
  exact Arrow.cleared_turn g h q 0
    ((a.integral.up_trZ s t r).trans ((eq a.system).trans (a.moves q)))
    ((b.integral.up_trZ s t r).trans ((eq b.system).trans (b.moves q))) hf

/-- The corresponding square between the two finite label groups. -/
theorem Arrow.band_route {f : Arrow R i j} (hf : f.agrees φ U V)
    (a : IntegralVertex U g) (b : IntegralVertex V h)
    (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) (L : Region) :
    let C := copZ L (f.framed g h).cleared.val
    C.comp (copP L (a.integral.trZ s t r).val) = (copP L (b.integral.trZ s t r).val).comp C := by
  dsimp only
  rw [← copP_int, ← Band.copP_mul, ← Band.copP_mul]
  exact congrArg (copP L) (Arrow.cleared_route hf a b s t r)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
