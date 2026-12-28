import SectionConjecture.LogBound.TorusCharts.PolynomialLine
import SectionConjecture.LogBound.SeedEstimates.CommonTowers
import SectionConjecture.LogBound.GeneratingLine.ScalarAnchor

/-!
# The tower choice at the initial desk

Trmark 95–119 and 155–220. Start on the polynomial line at the
prescribed mark. Use the given scalar embedding and the cost bound
on this list, reserving one unit for the strict rank test.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests

open SAV Vertical AV TorusCharts TorusCharts.GenericData
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix FlagGeneration.CurveDetection HodgeBounds HodgeBounds.FourierGates
open RootedSweep GeneratingLine MarkedCharts.HallFrames Polynomial
open SectionConjecture.LogBound.LegendreBlock
open scoped Classical

universe z v

variable {K₀ : IntermediateField ℚ ℂ} {P : Desk K₀ → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {J : Type} {s : J → Input E.1.A (EmbeddingReturn E.1)}
    {q : ∀ j, Requests.{z,v} B E (s j)} {a : ∀ j, (q j).Emission}
    (u : ∀ j, Assembly (q j) (a j))
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {g n n₀ : ℕ} {V : Universal G g} {U : ScalarOpen V.family}
    {K : Type} [Field K] [Algebra K ℂ] [Algebra k K]
    [Algebra (MvPolynomial (Fin g) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin g) U.C.R) K] {I : Type} {x : I → ℂ}
    (B₀ : Centre U n₀ K (markingField K x)) (σ : k →+* ℂ)
    (fixed : ∀ a : k, algebraMap K ℂ (algebraMap k K a) = σ a)
    (h : E.1.A →+* B₀.ring) {M : ℕ}

local notation "id₀" => RingHom.id ℂ
local notation "hz" =>
  B₀.generic_constants (id₀) (e := algebraMap K ℂ) rfl fixed

/-- The initial desk supplies the map of rings, with no auxiliary
choice of a moving neighbourhood or a return. -/
theorem towers_on_marking [CharZero K] [IsFractionRing (MvPolynomial (Fin g) U.C.R) K]
    [Finite J] {b : V.family.B k} (regular : U.At b) (hn : 0 < n)
    (cost : ∀ j, (u j).fee ≤ M)
    (hy : E.1.eval E.1.zero = (TorusCharts.GenericData.Reading.ambient B₀.M.e).comp h) :
    ∃ (plans : ∀ j, TowerPlan (p := RingHom.id B₀.ring[X]) (e := evalRingHom 0)
        (u j) σ (hz) h (M + 1))
      (L : IntermediateField K ℂ), FiniteDimensional K L ∧
      ∀ t : Set L, t.Finite → ∃ H : Centre U n K L,
        Nonempty (TupleOrigin.Comparisons B₀ (id₀) (fun j => (plans j).origin) H) ∧
        t ⊆ Set.range H.M.e ∧ (∀ y ∈ t, y ≠ 0 → ∃ r : H.ringˣ, H.M.e r = y) ∧
        Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L := by
  have : IsDomain B₀.ring := B₀.M.domain
  exact common_towers u B₀ (id₀) (p := RingHom.id B₀.ring[X]) (e := evalRingHom 0)
    σ (hz) h regular hn rfl (fun j => Nat.le_succ_of_le (cost j))
    (RingHom.Etale.of_bijective Function.bijective_id) rfl E.1.zero hy

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
