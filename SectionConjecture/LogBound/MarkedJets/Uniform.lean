import SectionConjecture.LogBound.MarkedJets.Height
import SectionConjecture.LogBound.Markings.Towers

/-!
# The marked height at the depth of the actual packet

Use (12.2) (`eq:scales`) to pay for all the matrices in
Lemma 12.2 with the same power of the packet parameter.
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
omit [CharZero k] [IsAlgClosed k] in
/-- The choice of chart exponent in (12.2) absorbs the growth
from the chosen dyadic level. This applies at every scale ≥ 1. -/
theorem absorb (r : Stages f C₁) (he : e ≤ C₁) (i : ℕ) (hi : 1 ≤ r.round.k i) :
    ((2 : ℝ) ^ r.level i) ^ e ≤ (r.round.k i : ℝ) ^ (r.window.τ₁ / 4) := by
  have hk : (1 : ℝ) ≤ r.round.k i := by exact_mod_cast hi
  refine (pow_le_pow_left₀ (by positivity) (r.binary i hi).1 e).trans ?_
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hk), mul_comm r.window.lambda₀]
  apply Real.rpow_le_rpow_of_exponent_le hk
  refine le_trans ?_ r.window.chart.le
  apply mul_le_mul_of_nonneg_right _ r.window.positive.le
  exact (Nat.cast_le.mpr he).trans (le_add_of_nonneg_left zero_le_one)

variable [Algebra.IsAlgebraic ℚ k]

omit [IsAlgClosed k] in
/-- Joint version of Lemma 12.2 on the depth actually used by
the marked samples. The same constant covers arbitrarily many
embeddings of a sample and arbitrarily many orders. -/
theorem uniform (r : Stages f C₁) (he : e ≤ C₁) (H : D.ListOnOpen z α K e) (R : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
        {W : Set (D.S → ℂ_[p])} {t i : ℕ} {S : r.Selected E D B W t i}
        {j : S.C.sample.R.reps} {v : Point H S j} (g : Roots v) (a : ℕ), 1 ≤ r.round.k i →
        1 + affineHeight (entries g (r.level i)) + affineHeight
            (joint (matrix a (algebraMap k k) (entries g (r.level i))
              (H.list.rows (r.level i) R))) ≤
          C * (r.round.k i : ℝ) ^ (r.window.τ₁ / 4) *
            (1 + affineHeight (r.closedTuple E i S.Z.B S.C.sample.s)) := by
  obtain ⟨C, hc, bound⟩ := height (r := r) H R
  refine ⟨C, hc, ?_⟩
  intro E B W t i S j v g a hi
  exact (bound g (r.level i) a).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (absorb r he i hi) (zero_le_one.trans hc))
    (add_nonneg zero_le_one (affineHeight_nonneg _)))

end
end SectionConjecture.LogBound.MarkedJets
