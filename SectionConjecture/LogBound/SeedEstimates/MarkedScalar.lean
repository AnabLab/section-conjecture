import SectionConjecture.LogBound.SeedEstimates.ScalarBands
import SectionConjecture.LogBound.SeedEstimates.PeriodTour
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ConstantHodge

/-!
# The marked fibre of a scalar source

Fxstart 10–42, trmark 382–394. A row on a finite band is the
restriction of the integral primitive quotient on this marked fibre.
The small loop runs around the specified cusp, in the basis continued
from the auxiliary point along the positive radius.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ScalarColumns

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Modularity.Pat HodgeBounds DigitWindows SurfaceMetric Transport
open scoped Grid Alphabet UpperHalfPlane Matrix

/-- Attach the two integral vectors before reduction on the translated
band. The same section fixes the normalization of the row. -/
structure Primitive {a : ℕ} {K L : Region} (r : BandRow a K L) where
  q : Fin 2 → ℤ
  v : Fin 2 → ℤ
  unit : q ⬝ᵥ v = 1
  projection : ∀ j, (q j : Word K) = r.q j
  section_eq : ∀ j, (v j : Word K) = r.v j

/-- A radial approach followed by a positive turn about the given cusp.
The punctured disc contains no other hole. -/
def Radial {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
    (s : HyperbolicMarking P t) (c : ℂ) (γ : SurfaceMetric.deck s.p) : Prop :=
  ∃ (r : ℝ) (_ : 0 < r) (_ : r < 1) (x : ℍ)
    (ray : Path s.start x) (turn : Path x (γ.val x)),
    (∀ z : ℂ, z ≠ c → ‖z - c‖ ≤ r → z ∈ P.U t) ∧
    (∀ u, (s.p (ray u)).val = c + (1 - (u.val : ℂ) * (1 - r))) ∧
    (∀ u, (s.p (turn u)).val = c + r * Complex.exp (2 * Real.pi * u.val * Complex.I))

/-- Work in the coordinates of the actual block and its chosen names.
The rank-one case uses the unit variation. For every positive index
the same integral quotient annihilates the variation of the lifted
cusp circuit. -/
structure MarkedScalar {a : ℕ} {K L : Region} (r : BandRow a K L) extends Primitive r where
  T : Type
  [space : TopologicalSpace T]
  P : MarkedLines T
  block : MarkedBlock P (Fin (2*a+1))
  chart : ArchChart block
  names : Fin (2*a+1) → block.gen.Name
  t : T
  s : HyperbolicMarking P t
  cusp : ℂ
  hole : cusp ∉ P.U t
  auxiliary : P.aux t = cusp + 1
  start : (s.p s.start).val = P.aux t
  constant : a = 0 →
    (∀ x y h, block.change x y h = 1) ∧
    (∀ y, chart.B y = Dummy.dot _ ∧ chart.F y = Dummy.pure _)
  turn : 0 < a → ∃ (γ : SurfaceMetric.deck s.p) (U : DP.Mat ℤ),
    Radial s cusp γ ∧ U ≠ 1 ∧ (U - 1) * (U - 1) = 0 ∧ q ᵥ* U = q ∧
    (s.mon block γ).val = DP.mat (2*a) U

attribute [instance] MarkedScalar.space

end SectionConjecture.LogBound.SeedEstimates.ScalarColumns
end
