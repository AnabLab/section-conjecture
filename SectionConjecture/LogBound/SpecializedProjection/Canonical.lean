import SectionConjecture.LogBound.SpecializedProjection.Admissible

/-!
# Canonical divisions on all selected branches

In Proposition 12.1 (`prop:two`) take the division on the fixed disk
in the completed geometric chart and then pass to the number field
model. This supplies the comparison points for (12.4).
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

namespace Mark

variable {i : ℕ} {T : Tower} [NeZero T.n] {Z : r.Mark E i s.M T}
  {ρ : ℝ} {a : (r.affineGraph E i).model Z.B} {C : Z.Closed ρ a}

open SmallDivision AV.Local

namespace Lifted

variable {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  (v : Lifted D C) (h : r.Admissible D B W i)

include h in
theorem inside (j : C.sample.R.reps) : (v.eval j : D.S → ℂ_[p]) ∈ W :=
  h.inside _ (v.close j)

/-- The specialized undivided point in the disk. -/
def base (v : Lifted D C) (h : r.Admissible D B W i) (j : C.sample.R.reps) : B.Point :=
  ⟨(v.eval j).comp D.projected, h.small _ (v.close j)⟩

/-- Division in the completed chart at any depth. -/
def root (v : Lifted D C) (h : r.Admissible D B W i) (u : ℕ)
    (j : C.sample.R.reps) : B.Point :=
  B.root B.of_complete x.odd (Approximation.p_lt_one p) u (v.base h j)

/-- Its image on the arithmetic abelian variety. -/
def point (v : Lifted D C) (h : r.Admissible D B W i) (u : ℕ)
    (j : C.sample.R.reps) : f.π.A.Point ℂ_[p] :=
  down f.π.toProjector (l.T.toChart.point (v.root h u j).val)

theorem divides (u : ℕ) (j : C.sample.R.reps) :
    (2 ^ u : ℕ) • v.point h u j = T.n • f.π.A.map (C.sample.X.atBase j) Z.points.r := by
  rw [point, ← map_nsmul, root, B.point_root, v.multiple]
  rfl

/-- The short division of the intermediate point is the full root
in the same disk. -/
theorem successive (u w : ℕ) (j : C.sample.R.reps) :
    v.root h (u + w) j =
      B.root B.of_complete x.odd (Approximation.p_lt_one p) w (v.root h u j) :=
  B.root_add _ _ _ _ _ _

theorem intermediate (u w : ℕ) (j : C.sample.R.reps) :
    (2 ^ w : ℕ) • v.point h (u + w) j = v.point h u j := by
  rw [point, ← map_nsmul, v.successive h, B.point_root]
  rfl

/-- Precision is uniform in the division depth. -/
theorem near (y₀ : B.Point) (hy : y₀.val = D.localPoint.comp D.projected)
    (u : ℕ) (j : C.sample.R.reps) :
    Near B.s (B.root B.of_complete x.odd (Approximation.p_lt_one p) u y₀).val
      (v.root h u j).val (Real.exp (-r.accuracy i / 2)) := by
  apply (B.near_roots _ _ _ _ _ _ (Real.exp_pos _)).mpr
  rw [hy]
  exact h.precise _ (v.close j)

variable [FiniteDimensional f.π.F E]
  [Algebra f.π.F C.sample.s.L] [IsScalarTower f.π.F (fixedField f E) C.sample.s.L]

/-- The density and offset conclusions of Proposition 12.1 with
the canonical small comparison point at every selected branch. -/
theorem readings {u w : ℕ} (ht : T.T = 2 ^ u) (hn : T.N = 2 ^ w) :
    Nonempty (C.sample.Readings Z.points (v.point h (u + w)) (r.degreeFactor E i)
      (r.round.k i) r.expense) := by
  apply C.readings
  intro j
  have he : T.n = 2 ^ (u + w) := by rw [Tower.n, ht, hn, pow_add, mul_comm]
  exact (congrArg (fun m : ℕ => m • v.point h (u + w) j) he).trans (v.divides h (u + w) j)

end Lifted

end Mark


end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
