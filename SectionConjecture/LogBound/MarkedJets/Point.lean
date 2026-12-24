import SectionConjecture.LogBound.MarkedJets.Open
import SectionConjecture.LogBound.SpecializedProjection.Readings

/-!
# The closed point on the actual marked branch

Proposition 12.1 and Lemma 12.2. Apply descent to the
evaluation of every marked representative on the selected
packet, without choosing a replacement for the closed point.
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
  (H : D.ListOnOpen z α K e)
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  (S : r.Selected E D B W t i) (j : S.C.sample.R.reps)

/-- The one fixed open condition on the original algebra.
It can be imposed before choosing any scale or field lift. -/
def domain : Set (D.S → ℂ_[p]) :=
  {φ | φ (Subalgebra.inclusion D.input H.avoid) ≠ 0}

omit [IsAlgClosed k] in
/-- The open condition is available at the actual local tuple. -/
theorem neighborhood : domain H ∈ 𝓝 (D.localPoint : D.S → ℂ_[p]) := by
  let v := Subalgebra.inclusion D.input H.avoid
  have hn : D.S.val v ≠ 0 := fun h => H.nz (Subtype.ext h)
  filter_upwards [D.nonzero (fun _ : Unit => v) (fun _ => hn)] with φ h
  exact h ()

/-- A point over the original ground field, with exact equality
after completion and no extension cost on the height. -/
structure Point where
  g : D.S →ₐ[k] k
  completion : (Algebra.ofId k ℂ_[p]).comp g = S.lifted.eval j
  avoid : D.restrict g H.avoid ≠ 0
  height : affineHeight (D.restrict g ∘ Specialization.input k (c.entries o)) =
    affineHeight (r.closedTuple E i S.Z.B S.C.sample.s)

/-- Every representative, even before the receiver is fixed,
realizes the same height comparison at the given closed point. -/
theorem point (hw : W ⊆ domain H) : Nonempty (Point H S j) := by
  have he : D.restrict (S.lifted.eval j) H.avoid ≠ 0 :=
    hw (S.lifted.inside S.admissible j)
  let τ := S.C.sample.X.lifts.embedding (j, 1)
  have hτ : ∀ v, τ (r.closedTuple E i S.Z.B S.C.sample.s v) =
      S.lifted.eval j (D.inputSlot v) :=
    S.coordinates (τ := τ) (j := j) (S.C.sample.X.evaluates_unmarked j 1)
  obtain ⟨g, hg, ha, hc⟩ := recover H (S.lifted.eval j) he τ
    (r.closedTuple E i S.Z.B S.C.sample.s) hτ
  exact ⟨g, hg, ha, hc⟩

end
end SectionConjecture.LogBound.MarkedJets
