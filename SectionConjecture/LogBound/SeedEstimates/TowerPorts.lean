import SectionConjecture.LogBound.SeedEstimates.CommonTowers
import SectionConjecture.LogBound.SeedEstimates.PortPrefix

/-!
# The common field with the specified limiting sections

Trmark 189–211. Choose the marked sections with their arithmetic
transport first. In every tower they remain the sections used by
the affine window, for every subsequent displacement and branch.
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

set_option maxHeartbeats 400000 in
/-- Select one tower for each ordered request, retaining both its
coefficient equations and its two end markings through the descent. -/
theorem towers_with_sections [CharZero K] [IsFractionRing (MvPolynomial (Fin g) U.C.R) K]
    [Finite J] [IsDomain R] {b : V.family.B k} (regular : U.At b) (hn : 0 < n)
    (extendsK : τ.comp (algebraMap K Ω) = algebraMap K ℂ)
    (cost : ∀ j, (u j).fee ≤ M) (hp : p.Etale) (he : e.comp p = evalRingHom 0)
    (y : E.1.Mark) (hy : E.1.eval y = (τ.comp B₀.M.genericPoint).comp h) :
    ∃ (plans : ∀ j, TowerPlan (p := p) (e := e) (u j) σ hz h M)
      (ports : ∀ j, SectionPorts E.1 ((u j).atArcs (q j).template).O),
      (∀ j, (plans j).eqs.slope = (ports j).slope ∧
        (∀ l i, (plans j).eqs.base l i =
          ((ports j).face l).ψ ((((u j).atArcs (q j).template).O.B l).face.X i)) ∧
        (∀ ℓ p₀, (plans j).eqs.arcs ℓ p₀ = (ports j).arcs p₀.y) ∧
        ∀ q₀, Motion.liftTurn (((u j).atArcs (q j).template).V.tr ((ports j).route q₀)) =
          ((s j).shot q₀).move 0) ∧
      ∃ L : IntermediateField K ℂ, FiniteDimensional K L ∧
      ∀ t : Set L, t.Finite → ∃ H : Centre U n K L,
        Nonempty (TupleOrigin.Comparisons B₀ τ (fun j => (plans j).origin) H) ∧
        t ⊆ Set.range H.M.e ∧ (∀ y ∈ t, y ≠ 0 → ∃ r : H.ringˣ, H.M.e r = y) ∧
        Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L := by
  have src := fun j => (u j).carries (q j).template
  unfold GradePresentation.Carries at src
  choose ports read turn using src
  let eqs := fun j => (ports j).equations (A := (u j).atArcs (q j).template)
    (X := fun ℓ p₀ => (u j).atArcs ((q j).arcsAt ℓ p₀)) (read j)
  choose plans agree using fun j => (u j).tower_for_equations σ hz h (eqs j)
    (cost j) B₀.spreadChart_etale hp he y hy
  refine ⟨plans, ports, ?_,
    TupleOrigin.common_centre B₀ τ (fun j => (plans j).origin) regular hn extendsK⟩
  intro j
  rw [agree j]
  exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, turn j⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
