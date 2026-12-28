import SectionConjecture.LogBound.SeedEstimates.TowerStops

/-!
# Restriction to each detector over the shared row

Trmark 119–174. Given the point of the joint cover and its complex
reading, take the same displacement in every ordered chart. The
detector may use a different pullback to name its vertices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink
open Vertical AV TorusCharts PeriodBounds HodgeBounds MarkedSystems
open Transport MarkedCharts TraceCharts RootedSweep HallFrames
open scoped Polynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {U₀ : Universal G g} {U : ScalarOpen U₀.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {σ : k →+* ℂ}
    {O : OriginChart G} {r₀ : U₀.family.Normalized O} {ι : Type} {z₀ : ι → O.R}
    {R : Type} [CommRing R] [IsDomain R]
    {f : MvPolynomial (Fin (g + (model G).dim)) k →+* H.ring} {A : RationalChart f}
    {p : H.ring[X] →+* R} {q : R →+* H.ring} {D : MovingChart A p q}
    {z : H.ring →+* ℂ} {hσ : ∀ i : k, z (f (MvPolynomial.C i)) = σ i}
    {C : Cage (D.orderedHall σ z hσ)}
    {I : Type} [Fintype I] [DecidableEq I]
    {P : MarkedLines (D.orderedHall σ z hσ).Pt} {Y : VariationTuple}
    {V : TensorPresentation Y I} {arm : ∀ j, Pass C.W (Y.U j)}
    {place : Placement C P (fun t => t.toRingHom)}
    {n det bound : ℕ} {F : NamedFrame V arm (π := id) place n det bound}
    {n₀ : ℕ}

open Metric


variable {aux : C.aux = 1}
    (u : TowerStops σ r₀ z₀ D F n₀ aux)
    {Q : H.chart.Pullback r₀} {y : Q.Cover H.ring →+* qbar}
    {τ : qbar →+* ℂ} {b : (Fin (g + (model G).dim) → ℂ) → H.ring →+* ℂ}
    {x : Fin (g + (model G).dim) → ℂ}

/-- After the measured point has been fixed, every occurrence
projecting to this row reads the same start. The assumption on χ is
the first equality from the ordered window at that displacement. -/
theorem TowerStops.row_base
    (actual : b x = τ.comp (y.comp (Q.fromSpread H.ring)))
    (m : u.tour.R.P.Cover H.ring →+* qbar)
    (same : m.comp (u.tour.R.P.fromSpread H.ring) = y.comp (Q.fromSpread H.ring))
    {χ : (Fin (g + (model G).dim) → ℂ) → A.R →+* ℂ}
    (agree : χ x = (b x).comp A.incl) :
    (χ x).comp D.ev = τ.comp (m.comp u.X.base) := by
  have h : b x = τ.comp (m.comp (u.tour.R.P.fromSpread H.ring)) :=
    actual.trans (congrArg (fun v : H.ring →+* qbar => τ.comp v) same.symm)
  have h₀ : (χ x).comp D.ev = (b x).comp D.toSpread :=
    congrArg (fun v : A.R →+* ℂ => v.comp D.ev) agree
  have h₁ := congrArg (fun v : H.ring →+* ℂ => v.comp D.toSpread) h
  exact h₀.trans (h₁.trans (congrArg (fun v : D.R →+* H.ring =>
    (τ.comp (m.comp (u.tour.R.P.fromSpread H.ring))).comp v) u.spread.symm))

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
