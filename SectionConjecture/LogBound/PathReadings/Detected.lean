import SectionConjecture.LogBound.PathReadings.Increment
import SectionConjecture.LogBound.PathReadings.Pair

/-!
# The actual short displacement at each receiver

Lemma 20.2 and (12.4). Every selected receiver uses the
same preassigned fibre coordinates, at its own representative.
-/

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres
variable {P : Packet r E D B W t i q} {a : P.Label} (C : Centre P a H)

open Marking PathCoordinates
open AffinePackets.Graph.Extensions
attribute [local instance] PathReadings.base

variable {M j : ℕ} (T₀ : l.φ.W.family.B k)

open ShortTranslations
variable {a₀ : Full C T₀ j} {d : ℕ} {ν : Request (2 * f.π.a) d}

/-- At every actual offset, use the original choice over k
and the canonical small root at the indicated representative.
One arc root works for all bases and all available bands. -/
theorem at_offset (hm : Odd M) (ht : M • T₀ = 0) (h₀ : Assigned C T₀ M a₀)
    (w : qbar →+* ℂ_[p]) (hw : w.comp (subq P.point.C.sample.s.L) ∈
      P.readings.event a (fun i => ν.exp i))
    (ψ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ_[p])
    (hψ : ψ.toRingHom = w.comp (subq P.point.C.sample.s.L))
    (β : Marking.Basis (2 * f.π.a) P.point.T.n (f.π.A.Point ℂ_[p]))
    (hb : ∀ v, f.π.A.map ψ (cycles P v) = β.map v)
    (j₀ : P.point.C.sample.R.reps)
    (hs : f.π.A.map ψ (alternative P a) = P.point.comparison j₀ +
      (P.point.T.shortBasis β).map (reduce P.point.T.N fun i => ν.exp i)) :
    let ι := receive f.π.toProjector C.ext w (Centre.on_base C w hw)
    Paired (r.level i) j (place f.π.toProjector l.φ.W.family ι (by positivity) a₀)
      (arcRoot T₀ ι M P j j₀) ν := by
  let ι := receive f.π.toProjector C.ext w (Centre.on_base C w hw)
  have ha := received f.π.toProjector C.ext l.φ.W.family
    (D := P.point.T) (a := a₀) (q := alternative P a) (β := cycles P)
    (M := M) h₀ w (Centre.on_base C w hw) ψ hψ β hb
  exact paired ha P.point.shortLevel hs (arcRoot_short T₀ ι hm ht P j j₀)

end
end SectionConjecture.LogBound.PathReadings
