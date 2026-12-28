import SectionConjecture.LogBound.SeedEstimates.GradeTower
import SectionConjecture.LogBound.SeedEstimates.OrderedLift

/-!
# Ordered windows on the actual centre

Trmark 155–220. Keep the prescribed lift when passing from the
numbered hall point to the window of the corresponding tuple.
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
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g n n₀ : ℕ} {V : Universal G g} {U : ScalarOpen V.family}
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra K ℂ]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] {L₀ : IntermediateField K Ω}
    (B₀ : Centre U n₀ K L₀) (τ : Ω →+* ℂ)
    {R : Type} [CommRing R] {p : B₀.ring[X] →+* R} {e : R →+* B₀.ring}
    (σ : k →+* ℂ)
    (hz : ∀ i : k, (τ.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C i)) = σ i)
    (h : E.1.A →+* B₀.ring) {M : ℕ}

open ArchSlice.Wire.ReferenceFeet

variable {u B₀ τ σ hz h} {L : IntermediateField K ℂ} {H : Centre U n K L}
    (plans : ∀ j, TowerPlan (p := p) (e := e) (u j) σ hz h (M + 1))
    (m : TupleOrigin.Comparisons B₀ τ (fun j => (plans j).origin) H)
    (j : J) {I : Type} [Finite I] (w : I → B₀.ring)
    {s₀ : Set B₀.ring} (hs : s₀.Finite) {t : Set R} (ht : t.Finite)
    {extra : Set H.ring} (hextra : extra.Finite)

local notation "T₀" => atCentre plans m j w hs ht hextra

set_option maxHeartbeats 400000 in
/-- Take the ordered window at the precise point of the final spread used
in `TowerStops.read`. Its restriction to the base is the marked stop. -/
theorem windowAtCentre (cost : (u j).fee ≤ M) (ξ : H.Fibre) :
    (plans j).WindowOver (T₀).tuple (σ.comp ξ.toRingHom) := by
  apply (plans j).window_over (s₀ := s₀) (t₀ := t) (w := w) (T₀).tuple cost
  intro x
  exact (congrArg (σ.comp ξ.toRingHom) (RingHom.congr_fun
    (frameAtCentre_chart plans m j w hs ht hextra) (MvPolynomial.C x))).trans
      (TraceCharts.fibre_point_spreadChart ξ x)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
