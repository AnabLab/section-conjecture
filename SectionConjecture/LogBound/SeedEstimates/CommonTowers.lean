import SectionConjecture.LogBound.GeneratingLine.TupleCentre
import SectionConjecture.LogBound.SeedEstimates.RequestTower

/-!
# The towers of all the requested grades on one spread

Trmark 95–119 and 155–220. The desk, its generic embedding and the
assemblies are common input. Each assembly receives one formula and
one fixed determinant before the final spread is chosen. No lift,
marking or embedding at that later stage enters this choice.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests

open SAV Vertical AV TorusCharts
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
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra K ℂ]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] {L₀ : IntermediateField K Ω}
    (B₀ : Centre U n₀ K L₀) (τ : Ω →+* ℂ)
    {R : Type} [CommRing R] {p : B₀.ring[X] →+* R} {e : R →+* B₀.ring}
    (σ : k →+* ℂ)
    (hz : ∀ i : k, (τ.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C i)) = σ i)
    (h : E.1.A →+* B₀.ring) {M : ℕ}

/-- One field and fibre work for the whole request list, with the
cost bound uniform through all subsequent descents. -/
theorem common_towers [CharZero K] [IsFractionRing (MvPolynomial (Fin g) U.C.R) K]
    [Finite J] [IsDomain R] {b : V.family.B k} (regular : U.At b) (hn : 0 < n)
    (extendsK : τ.comp (algebraMap K Ω) = algebraMap K ℂ)
    (cost : ∀ j, (u j).fee ≤ M) (hp : p.Etale) (he : e.comp p = evalRingHom 0)
    (y : E.1.Mark) (hy : E.1.eval y = (τ.comp B₀.M.genericPoint).comp h) :
    ∃ (plans : ∀ j, TowerPlan (p := p) (e := e) (u j) σ hz h M)
      (L : IntermediateField K ℂ), FiniteDimensional K L ∧
      ∀ t : Set L, t.Finite → ∃ H : Centre U n K L,
        Nonempty (TupleOrigin.Comparisons B₀ τ (fun j => (plans j).origin) H) ∧
        t ⊆ Set.range H.M.e ∧ (∀ y ∈ t, y ≠ 0 → ∃ r : H.ringˣ, H.M.e r = y) ∧
        Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L := by
  let plans := fun j =>
    ((u j).tower_early σ hz h (cost j) B₀.spreadChart_etale hp he y hy).some
  exact ⟨plans, TupleOrigin.common_centre B₀ τ (fun j => (plans j).origin) regular hn extendsK⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
