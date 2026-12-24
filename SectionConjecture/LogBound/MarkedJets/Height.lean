import SectionConjecture.LogBound.MarkedJets.Matrix

/-!
# Height of the simultaneous Taylor matrices

Lemma 12.2 (`lem:equations`) on the marked family. Fix one
constant before the branches, the point and the depth.
-/

namespace SectionConjecture.LogBound.MarkedJets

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
  {S : r.Selected E D B W t i} {j : S.C.sample.R.reps}

variable [Algebra.IsAlgebraic ℚ k]

omit [IsAlgClosed k] in
/-- The constant is fixed before the selected point, branch,
and level of division. The height on the right is computed on
the closed sample that enters (11.1). -/
theorem height (H : D.ListOnOpen z α K e) (R : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
        {W : Set (D.S → ℂ_[p])} {t i : ℕ} {S : r.Selected E D B W t i}
        {j : S.C.sample.R.reps} {v : Point H S j} (g : Roots v) (n a : ℕ),
        1 + affineHeight (entries g n) + affineHeight
            (joint (matrix a (algebraMap k k) (entries g n) (H.list.rows n R))) ≤
          C * ((2 : ℝ) ^ n) ^ e *
            (1 + affineHeight (r.closedTuple E i S.Z.B S.C.sample.s)) := by
  obtain ⟨C, hc, bound⟩ := H.estimate R
  refine ⟨C, hc, ?_⟩
  intro E B W t i S j v g n a
  have hd : ((2 ^ n : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [← v.height]
  exact bound v.g v.avoid n a _ (g.allowed n n)
    ((D.evaluate v.g z).maps_divide l.sectionAtZero _ hd (g.divides n))

end
end SectionConjecture.LogBound.MarkedJets
