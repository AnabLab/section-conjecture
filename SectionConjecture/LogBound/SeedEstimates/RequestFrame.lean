import SectionConjecture.LogBound.SeedEstimates.RequestArcs

/-!
# Nonempty frame and fixed template at every code

The excursion order in trmark 155–220 needs at least one column.
The nonzero monodromy of every detector supplies it, even before
choosing any displacement. A unit expression has one column.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period HodgeBounds.FourierGates

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E D : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

theorem Tests.Selected.nonempty {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {w : DetectorData X Y} {f : Pass D.1 X.X.H} {a : Y.ι} {c : D.1.A}
    {r : Detector.Ray w f a c} (h : B.Selected D r) : Nonempty n.α := by
  cases h with
  | @mk X f x m => exact M5.grade_nonempty _ ((B X f x).test m).bounded

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}
    {a : q.Emission}

theorem Assembly.nonempty (u : Assembly q a) : Nonempty s.n.α := by
  induction u with
  | pair r =>
    rw [← r.frame_eq]
    obtain ⟨i⟩ := r.selected.nonempty
    exact ⟨i, i⟩
  | unit => exact ⟨()⟩
  | dual _ ih => exact ih
  | tensor _ _ ih jh =>
    obtain ⟨i⟩ := ih
    obtain ⟨j⟩ := jh
    exact ⟨i, j⟩

/-- Use the central mark with zero slopes to name the initial frame.
The coefficients used at returns are still those of the actual rays. -/
def template (q : Requests.{z,v} B E s) : q.Arcs :=
  fun j =>
    let r := q.ask j
    let b := r.Y.b.arc ((r.w.j.comp r.f).lift r.D.1.zero) 0
    (b, b)

/-- The width and rank are fixed by the same fee as the two loop families. -/
theorem Assembly.template_data (u : Assembly q a) {n : ℕ} (cost : u.fee ≤ n) :
    Nonempty s.n.α ∧ Fintype.card s.n.α ≤ n ∧
      let A := u.atArcs q.template
      A.V.B.L ≤ n ∧ A.Bright u.fee ∧ A.Antipodal ∧
        A.HasChart (E := E) (fun ℓ p => u.atArcs (q.arcsAt ℓ p)) := by
  have h := u.bright_at q.template
  exact ⟨u.nonempty, h.1.rank.trans cost, h.1.width.trans cost, h, u.antipodal _,
    u.chart _⟩

end Requests

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
