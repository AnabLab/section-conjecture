import SectionConjecture.LogBound.PathReadings.Packet

/-!
# Assigning full path markings to the packet

Proposition 12.1 and Lemma 20.2. Assign the full marking at
an arbitrary odd torsion translate of the ordinary section.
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

/-- The full marking of a given alternative at the prescribed
higher level over the ordinary field. -/
abbrev Full (j : ℕ) :=
  Mark (2 * f.π.a) (2 ^ (j + r.level i)) (T₀ + sectionValue C)

/-- The nominated condition uses both the representative in
the ordinary jet list and the actual markings of this packet. -/
def Assigned (M : ℕ) (a₀ : Full C T₀ j) : Prop :=
  Nominated f.π.toProjector C.ext l.φ.W.family (D := P.point.T)
    (alternative P a) (cycles P) T₀ M (r.level i) j a₀

/-- Choose a single marking over k before the request and
embedding are known. This is a lift of the specified short
marking of the sample, with no change of the ordinary centre. -/
theorem assign [Algebra.IsAlgebraic ℚ k] (hm : Odd M) (ht : M • T₀ = 0) (j : ℕ) :
    ∃ a₀ : Full C T₀ j, Assigned C T₀ M a₀ := by
  let : NeZero P.point.T.n := ⟨P.point.T.full.ne'⟩
  obtain ⟨B₀, hb⟩ := P.point.Z.points.at_field P.point.C.sample.s
    (source f.π.toProjector C.ext) f.π.dim rfl
  exact choose f.π.toProjector C.ext l.φ.W.family j P.point.shortLevel
    (alternative P a) (cycles P) B₀ hb T₀ (sectionValue C) hm ht (root_eq C)

end
end SectionConjecture.LogBound.PathReadings
