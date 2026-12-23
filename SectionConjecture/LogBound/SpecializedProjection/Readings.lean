import SectionConjecture.LogBound.SpecializedProjection.Canonical
import SectionConjecture.LogBound.SpecializedProjection.Completion
import SectionConjecture.LogBound.SpecializedProjection.Selection

/-!
# The actual two successive roots in the receiver readings

Equation (12.4) (`eq:gridpoints`). The comparison root and the
intermediate point are the two divisions on the prescribed disk.
Simultaneously their coordinates are close to the corresponding
local coordinates from (12.5).
-/

open SAV IntermediateField Filter
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking AffinePackets Fibres

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}

open Projection.Geometry

open SmallDivision AV.Local

namespace Selected

variable {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {d i : ℕ} (S : r.Selected E D B W d i)

/-- The specialized `Q` in the completed chart. -/
def middle (j : S.C.sample.R.reps) := S.lifted.root S.admissible (r.level i) j

/-- The further small division of `Q` in the marked group. -/
def comparison (j : S.C.sample.R.reps) :=
  S.lifted.point S.admissible (r.level i + r.level i) j

theorem comparison_eq (j : S.C.sample.R.reps) :
    S.comparison j = down f.π.toProjector (l.T.toChart.point
      (B.root B.of_complete x.odd (Approximation.p_lt_one p) (r.level i) (S.middle j)).val) := by
  rw [comparison, Mark.Lifted.point, S.lifted.successive S.admissible]
  rfl

theorem image (j : S.C.sample.R.reps) :
    S.T.N • S.comparison j =
      down f.π.toProjector (l.T.toChart.point (S.middle j).val) := by
  rw [S.shortLevel, S.comparison_eq, ← map_nsmul, B.point_root]

/-- All levels, including the intermediate coordinates in (12.5),
retain the same exponential bound relative to the original point. -/
theorem near {σ α : Type} {u : σ → l.T.R} {T : Division.Tower l.sectionAtZero u}
    {z : α → l.T.R} {J : Finset (PadicAlgCl p)} {A : Patch T (PadicAlgCl p)}
    (h : Original.Charts.Nested A B) (a : Original.Charts.LocalData A z J s)
    (q : ℕ) (j : S.C.sample.R.reps) :
    Near B.s ((completion k p).comp (a.root q).val)
      (S.lifted.root S.admissible q j).val (Real.exp (-r.accuracy i / 2)) := by
  have he : (h.embed a.center).val = D.localPoint.comp D.projected := by
    change (completion k p).comp a.center.val = _
    rw [a.actual]
    rfl
  have hn := S.lifted.near S.admissible _ he q j
  rw [h.root a q] at hn
  exact hn

/-- The equality on the unmarked graph in `Readings.realizes` gives
the actual input of the projected evaluation at the *same* index.
Use this with `comparison_eq` and `image` at that representative. -/
theorem coordinates {τ : S.C.sample.s.L →+* ℂ_[p]} {j : S.C.sample.R.reps}
    (h : ∀ y : (r.affineGraph E i).ring,
      τ (S.C.sample.s.point (Subalgebra.inclusion ((r.affineGraph E i).le_model S.Z.B) y)) =
        S.C.sample.X.ground j y) :
    ∀ v, τ (r.closedTuple E i S.Z.B S.C.sample.s v) = S.lifted.eval j (D.inputSlot v) :=
  fun v => (h (r.entry E i (.inl v))).trans (S.lifted.input j v).symm

variable [Algebra f.π.F S.C.sample.s.L] [IsScalarTower f.π.F (fixedField f E) S.C.sample.s.L]

/-- One shift, one marked family and all the receiver events. -/
abbrev Readings := S.C.sample.Readings S.Z.points S.comparison
  (r.degreeFactor E i) (r.round.k i) r.expense

theorem readings [FiniteDimensional f.π.F E] : Nonempty S.Readings :=
  S.lifted.readings S.admissible S.longLevel S.shortLevel

end Selected


end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
