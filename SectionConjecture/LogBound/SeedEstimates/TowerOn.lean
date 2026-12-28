import SectionConjecture.LogBound.SeedEstimates.SpreadStops
import SectionConjecture.LogBound.SeedEstimates.ChartTour
import SectionConjecture.LogBound.SeedEstimates.CommonTowers

/-!
# The chart and frame of each grade on the common centre

Trmark 155–220. Request the interpolation functions on the replacement
base itself. The frame used on each placement is supplied by the same
descent, before taking a level.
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
    (plans : ∀ j, TowerPlan (p := p) (e := e) (u j) σ hz h M)
    (m : TupleOrigin.Comparisons B₀ τ (fun j => (plans j).origin) H)
    (j : J) {I : Type} [Finite I] (w : I → B₀.ring)
    {s₀ : Set B₀.ring} (hs : s₀.Finite) {t : Set R} (ht : t.Finite)
    {extra : Set H.ring} (hextra : extra.Finite)

local notation "req" => chart_request (H := H) σ (endpoints H.ring)

/-- The same presentation with the further functions requested on the
actual common fibre. -/
abbrev atCentre :=
  ((plans j).descend (TupleOrigin.onCentre m j) w s₀ hs t ht _
    ((req).choose_spec.1.union hextra)).choose

theorem atCentre_kept :
    ∀ x ∈ (req).choose, x ∈ Set.range (atCentre plans m j w hs ht hextra).M.A.incl :=
  fun x hx => (atCentre plans m j w hs ht hextra).kept x (.inl hx)

local notation "T₀" => atCentre plans m j w hs ht hextra

/-- Choose the frame on the entire space of markings of this line. -/
abbrev frameAtCentre :=
  (((plans j).descend (TupleOrigin.onCentre m j) w s₀ hs t ht _
    ((req).choose_spec.1.union hextra)).choose_spec
    (π := id) (canonical (H := (T₀).tuple.hall) (T₀).M.line)).some

theorem frameAtCentre_chart :
    (T₀).tuple.base.base.comp B₀.spreadChart = H.spreadChart :=
  TupleOrigin.onCentre_chart m j

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
