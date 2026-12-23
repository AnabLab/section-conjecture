import SectionConjecture.LogBound.SmallDivision.Choice
import SectionConjecture.LogBound.SpecializedProjection.Distance

/-!
# Comparing the two local charts for division

For (12.4) and (12.5) first choose a disk in the completion, then
a smaller disk over the algebraic closure of the local field.
Canonical division commutes with this inclusion at all levels.
-/

open SAV Filter Topology

namespace SectionConjecture.LogBound.Counterexample

open AV Vertical Projection.Geometry Coordinates Equations

noncomputable section

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}


open AV.Local SmallDivision

namespace Original.Charts

variable {σ ρ : Type} {u : σ → l.T.R} {T : Division.Tower l.sectionAtZero u}
  {z : ρ → l.T.R} {S : Finset (PadicAlgCl p)}

/-- A common choice of disk on which both division laws agree. -/
structure Nested (A : Patch T (PadicAlgCl p)) (B : Disk l.T ℂ_[p]) : Prop where
  subset : B.s ⊆ A.ball.s
  radius : A.ball.r < B.r

theorem nested (T : Division.Tower l.sectionAtZero u) (B : Disk l.T ℂ_[p]) :
    ∃ A : Patch T (PadicAlgCl p), Nested A B := by
  obtain ⟨A, ha, hb⟩ := Patch.exists_for T (Fact.out : p.Prime) (prime_small p) B.s B.pos
  exact ⟨A, ha, hb⟩

namespace Nested

variable {A : Patch T (PadicAlgCl p)} {B : Disk l.T ℂ_[p]} (h : Nested A B)

/-- Inclusion of the small disk into the disk used at the receiver. -/
def embed (h : Nested A B) (v : A.ball.Point) : B.Point := by
  refine ⟨(completion k p).comp v.val, ?_⟩
  intro a ha
  change ‖completion k p (v.val a) - completion k p (l.T.atZero (PadicAlgCl p) a)‖ ≤ B.r
  rw [← map_sub]
  exact (PadicComplex.norm_extends p _).le.trans
    ((v.property a (h.subset ha)).trans h.radius.le)

include h in
/-- All these coordinates belong to the same completed disk, for
every possible enlarged affine model of the chosen multiple. -/
theorem small (d : LocalData A z S s) (D : s.Ring c) :
    Near B.s (l.T.atZero ℂ_[p]) (D.localPoint.comp D.projected) B.r := by
  have he : (h.embed d.center).val = D.localPoint.comp D.projected := by
    change (completion k p).comp d.center.val = _
    rw [d.actual]
    rfl
  rw [← he]
  exact (h.embed d.center).property

theorem root (d : LocalData A z S s) (j : ℕ) :
    B.root B.of_complete x.odd (Approximation.p_lt_one p) j (h.embed d.center) =
      h.embed (d.root j) := by
  apply (B.bijective B.of_complete x.odd (Approximation.p_lt_one p) j).1
  rw [B.mult_root]
  apply B.ext
  rw [B.point_mult]
  change l.T.toChart.point ((completion k p).comp d.center.val) =
    2 ^ j • l.T.toChart.point ((completion k p).comp (d.root j).val)
  rw [← Chart.map_point, ← Chart.map_point, ← map_nsmul, d.point, d.actual]

end Nested

end Original.Charts

end

end SectionConjecture.LogBound.Counterexample
