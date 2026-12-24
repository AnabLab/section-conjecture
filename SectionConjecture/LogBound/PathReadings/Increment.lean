import SectionConjecture.LogBound.PathReadings.Assign

/-!
# The small projected increment at the receiver

Lemma 20.2. Take a longer division of the original small
point on the existing dyadic tower.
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

variable (i₀ : k →ₐ[f.π.F] ℂ_[p])

/-- The projected arc division. Continue the small branch
above the same representative j₀, and add the compatible
division of the odd translate. -/
def arcRoot (M : ℕ) (P : Packet r E D B W t i q) (j : ℕ)
    (j₀ : P.point.C.sample.R.reps) : f.π.A.Point ℂ_[p] :=
  P.point.lifted.point P.point.admissible (r.level i + r.level i + j) j₀ +
    f.π.A.map i₀ (proj f.π.toProjector l.φ.W.family
      (PathLifts.split M (2 ^ (j + r.level i)) T₀))

omit [IsAlgClosed k] [CharZero k] in
/-- On reducing the arc root to the short level, precisely
the small comparison point and the torsion summand remain. -/
theorem arcRoot_short (hm : Odd M) (ht : M • T₀ = 0)
    (P : Packet r E D B W t i q) (j : ℕ) (j₀ : P.point.C.sample.R.reps) :
    (2 ^ j : ℕ) • arcRoot T₀ i₀ M P j j₀ = P.point.comparison j₀ +
      f.π.A.map i₀ (proj f.π.toProjector l.φ.W.family
        (PathLifts.split M (2 ^ r.level i) T₀)) := by
  rw [arcRoot, smul_add, P.point.lifted.intermediate, ← map_nsmul, ← map_nsmul,
    PathLifts.split_compatible hm ht]
  rfl

end
end SectionConjecture.LogBound.PathReadings
