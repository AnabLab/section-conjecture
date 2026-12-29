import SectionConjecture.LogBound.TateSeeds.TateVertices
import SectionConjecture.LogBound.TateSeeds.TateFixed
import SectionConjecture.LogBound.TateSeeds.TateRim
import SectionConjecture.LogBound.TateSeeds.CuspEdges

/-!
# Scalar routes after the choice of a marked fibre

Trcal 114–124, 194–232 and trchoice 348–425. The compact reference
regions give a uniform gap and a coordinate bound before the pitch is
selected. The same inequalities must survive restriction to the cusp
line for every order, row and phase of the measured packet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open SurfaceMetric DiagramBounds FourierGates MarkedCharts VolumeComparison Puiseux
open MovingGates MovingGates.Vertical Adapter BoundaryCosts.Physical Filter
open scoped Classical

variable {w : CuspRoute Unit} {σ : qbar →+* ℂ} {P : Pool} {S : Bool → ℝ}

/-- The two endpoint markings agree before restriction. Only the
interior markings are required to be stationary. -/
structure Stops (w : CuspRoute Unit) : Prop where
  long : 2 ≤ w.r.n
  start : w.r.centre 0 = w.S.c
  arc : w.r.arc 0 = Polynomial.X
  mid : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0
  loop : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1

/-- Coordinate bounds on the actual reference region. The lower
bounds concern only distinct neighbouring stops, the punctures and
the two fixed points used for the comparison. -/
structure Separated (w : CuspRoute Unit) (σ : qbar →+* ℂ) (δ R : ℝ) : Prop where
  cusp : w.S.c ∈ w.S.C.holes
  radius : ‖σ (w.M.q w.S.c)‖ + 1 ≤ R
  gap : ∀ i ∈ w.S.C.holes, σ (w.M.q i) = σ (w.M.q w.S.c) ∨
    δ ≤ ‖σ (w.M.q i) - σ (w.M.q w.S.c)‖
  aux : ∀ i ∈ w.S.C.holes, δ ≤ ‖σ (w.M.q i) - σ (w.M.q w.S.c) - 1‖
  bound : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → ‖σ (w.M.q (w.r.centre j))‖ ≤ R
  inside : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → ∀ i ∈ w.S.C.holes,
    δ ≤ dist (σ (w.M.q (w.r.centre j))) (σ (w.M.q i))
  step : ∀ j : Fin w.r.n, j.castSucc ≠ 0 → j.succ ≠ Fin.last w.r.n →
    δ ≤ dist (σ (w.M.q (w.r.centre j.castSucc))) (σ (w.M.q (w.r.centre j.succ)))

variable (wet : ∀ (θ : Circle) j f, Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))

/-- The restricted vertices with their original arithmetic markings. -/
abbrev markedAt (θ : Circle) :=
  evalMarkings σ (P.tint S (pair 1 θ) ∘ cuspSlot) (wet θ)

local notation "vtx" => markedAt wet

/-- The part needed by both the shifted period trip and the annular
comparison. Each conclusion refers to the same restricted points. -/
structure Cleared (k D : ℝ) : Prop where
  base : w.centre wet = σ.comp w.M.q
  first : ∀ θ j, ((vtx) θ j).comp (Jet.origin w.S.C w.M.F) = w.centre wet
  closed : ∀ θ, (vtx) θ (Fin.last w.r.n) = (vtx) θ 0
  fixed : ∀ θ j, w.r.arc j = 0 → (vtx) θ j = (vtx) 1 j
  coord : ∀ θ j, j ≠ 0 → j ≠ Fin.last w.r.n →
    ((vtx) θ j (Jet.coord w.S.C w.M.F)) = w.centre wet (w.r.centre j)
  small : 4 * Real.exp (-S false) ≤ 1
  clear : ∀ i ∈ w.S.C.holes, w.centre wet i = w.centre wet w.S.c ∨
    4 * Real.exp (-S false) ≤ ‖w.centre wet i - w.centre wet w.S.c‖
  apart : ∀ i ∈ w.S.C.holes,
    4 * Real.exp (-S false) ≤ ‖w.centre wet i - w.centre wet w.S.c - 1‖
  edges : ∀ (U : TopologicalSpace.Opens ℂ),
    (∀ z : ℂ, z ∈ U ↔ ∀ h ∈ w.S.C.holes, z ≠ w.centre wet h) →
    ∀ θ (j : Fin w.r.n), Edges U ((vtx) θ j.castSucc (Jet.coord w.S.C w.M.F)) ((vtx) θ j.succ (Jet.coord w.S.C w.M.F)) D k

/-- **Goal for the scalar seats.** Trcal 114–124, 194–232. Get one threshold before the
marked lifts. Choose it so that four times the radius is at most
both the fixed gap and one. Use `issued_vertices` and
`fixed_evaluations` to read the endpoints and the stationary stops.
Adapt the proof of `cusp_edges` to the uniform gap and
the supplied coordinate bounds. The statement of `cusp_edges` fixes its
threshold after the configuration is known. Here the threshold must
work before that choice. The depth may equal the pitch.
The caller is `calibrated_stops`. -/
theorem uniform_clearance {δ R C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∀ᶠ k : ℝ in atTop, ∀ D ≥ max C R,
      ∀ (w : CuspRoute Unit) (σ : qbar →+* ℂ), w.Stops → w.Separated σ δ R →
      ∀ (P : Pool), P.e = w.M.e → ∀ (S : Bool → ℝ), S false = C * k →
      ∀ (wet : ∀ (θ : Circle) j f,
        Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f)),
      Cleared wet k D := by
  sorry

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
