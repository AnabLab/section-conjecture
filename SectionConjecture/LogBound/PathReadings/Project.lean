import SectionConjecture.LogBound.PathReadings.Nominated

/-!
# Putting the fibre at an arbitrary place

Lemma 14.1. Project across the vector extension and specialize
on the original variety, with its field of definition fixed.
-/

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open SAV AV CategoryTheory AlgebraicGeometry Limits
open OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts
open Projection Projection.Geometry Counterexample.Coordinates
open scoped MonObj
attribute [local instance] completedAlgebra pullbackGrpObj

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p)

attribute [local instance] base
open Marking PathCoordinates PathLifts Vertical
variable {n h : ℕ} [CharZero k] (V : Family (target P) P.a) {Y : V.B k}

/-- Project the marked cycle basis through the vector kernel to
the arithmetic target, without changing a single label. -/
def projectBasis (hn : 0 < n) (B : Marking.Basis h n (V.B k)) :
    Marking.Basis h n (P.A.Point k) where
  map := (proj P V).comp B.map
  inj := by
    intro x y he
    apply B.inj
    exact PathLifts.unique V hn ((arithmetic P).injective he)
      ((B.annihilate x).trans (B.annihilate y).symm)
  onto y hy := by
    let Q := (arithmetic P).symm y
    have hQ : n • Q = V.π k 0 := by
      change n • (arithmetic P).symm y = _
      rw [← map_nsmul, hy, map_zero, map_zero]
    obtain ⟨X, ⟨hx, h₀⟩, _⟩ := PathLifts.lift V hn 0 Q hQ
    obtain ⟨z, hz⟩ := B.onto X h₀
    refine ⟨z, ?_⟩
    change arithmetic P (V.π k (B.map z)) = y
    rw [hz, hx]
    exact (arithmetic P).apply_symm_apply y

variable [IsAlgClosed k] {K : Type} [Field K] [Algebra P.F K]
  (i : k →ₐ[P.F] K)

/-- Put the path marking at any arithmetic embedding. All
torsion over the receiving field has descended from k. -/
def place (hn : 0 < n) (a : Mark h n Y) :
    Mark h n (P.A.map i (proj P V Y)) where
  root := P.A.map i (proj P V a.root)
  projects := by rw [← map_nsmul, ← map_nsmul, a.projects]
  basis := (projectBasis P V hn a.basis).extend i hn

/-- The new division point at each record is exactly the
image of the old one. -/
theorem point_place (hn : 0 < n) (a : Mark h n Y) (z : Records h n) :
    (place P V i hn a).point z = P.A.map i (proj P V (a.point z)) := by
  rw [Mark.point, Mark.point, map_sub, map_sub]
  rfl

/-- Passing to the receiver commutes with changing the path
and cycle marking. -/
theorem pull_place (hn : 0 < n) (a b : Mark h n Y) (z : Records h n) :
    (place P V i hn a).pull (place P V i hn b) z = a.pull b z := by
  apply (place P V i hn a).injective
  rw [Mark.point_pull, point_place, point_place, Mark.point_pull]

end
end SectionConjecture.LogBound.PathReadings
