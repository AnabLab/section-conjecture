import SectionConjecture.LogBound.SeedEstimates.TowerOn
import SectionConjecture.LogBound.SeedEstimates.TowerStops
import SectionConjecture.LogBound.SeedEstimates.StopsTable

/-!
# The stops on the chosen tower at a prescribed level

Trmark 155–220. Number the full fibre in the common chart, then
interpolate on the level of the frame selected on this chart.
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

local notation "T₀" => atCentre plans m j w hs ht hextra
local notation "F₀" => frameAtCentre plans m j w hs ht hextra

variable {O : OriginChart G} (r₀ : V.family.Normalized O) {ι : Type} (z₀ : ι → O.R)
    (present : Nonempty H.Fibre) (hz₀ : Algebra.adjoin k (Set.range z₀) = ⊤)
    (lev : ℕ)

set_option maxHeartbeats 400000 in
/-- Compute the stops using exactly the interpolation request on this centre. -/
abbrev stopsAtCentre :=
  letI : Nonempty (s j).n.α := (u j).nonempty
  (tower_stops (H := H) σ r₀ z₀ (T₀).M.D (F₀) lev present
    (frameAtCentre_chart plans m j w hs ht hextra) (T₀).aux Function.surjective_id
    (atCentre_kept plans m j w hs ht hextra) hz₀).some

set_option maxHeartbeats 400000 in
/-- Order this same frame at the chosen visible level over the supplied point. -/
abbrev tableAtCentre {visible : ℕ} (pos : 1 ≤ lev) (le : lev ≤ visible)
    (β : (T₀).M.D.R →+* qbar) :=
  letI : Nonempty (s j).n.α := (u j).nonempty
  stops_table (T₀).M.D (F₀) visible β pos le

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
