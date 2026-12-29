import SectionConjecture.LogBound.SeedEstimates.SpreadPorts
import SectionConjecture.LogBound.GeneratingLine.TupleCentre

/-!
# Sections of the ordered tuple at the common centre

The section equations of trmark 189–211 hold on the common base
of the actual ordered tuple, before any lifted point is selected.
Use the tuple at the prescribed centre of each tower.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TupleAt

open SAV Vertical AV TorusCharts
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open RootedSweep CuspLine MarkedCharts Polynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g n n₀ : ℕ} {V : Universal G g} {U : ScalarOpen V.family}
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra K ℂ]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] {L₀ : IntermediateField K Ω}
    {B₀ : Centre U n₀ K L₀} {τ : Ω →+* ℂ}
    {R J : Type} [CommRing R] {p : B₀.ring[X] →+* R} {e : R →+* B₀.ring}
    {o : J → TupleOrigin B₀.spreadChart p e (τ.comp B₀.M.genericPoint)}
    {L : IntermediateField K ℂ} {H : Centre U n K L}
    (m : TupleOrigin.Comparisons B₀ τ o H) (j : J)
    {σ : k →+* ℂ}
    {hz : ∀ i : k, (τ.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C i)) = σ i}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple} {I : Type} {w : I → B₀.ring}
    {c : TupleIndex O → F} {s : Set B₀.ring} {t : Set R} {extra : Set H.ring}
    {Q : Formula c (tupleJet O F)} {a b : ∀ j, (O.t j).ι → B₀.ring}
    (D : TupleAt O σ hz w (tupleBase O p a b) s t Q (o j) (TupleOrigin.onCentre m j) extra)

/-- A single inclusion of the original desk works for all ordered
legs. Only the coordinates at zero enter this comparison. -/
theorem atCentre_ports {E : Hall} (h : E.A →+* B₀.ring)
    (port : ∀ i, Hom E (O.B i).D)
    (hp : e.comp p = evalRingHom 0)
    (hh : (τ.comp B₀.M.genericPoint).comp h = E.a.toRingHom)
    (heq : ∀ j i, a j i = h ((port j).ψ ((O.B j).face.X i))) (i : O.J) :
    D.M.D.toSpread.comp (D.legs.base i).ψ = (m.incl.comp h).comp (port i).ψ :=
  D.tuple.port_base h port hp hh H.M.generic_injective heq i

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TupleAt
