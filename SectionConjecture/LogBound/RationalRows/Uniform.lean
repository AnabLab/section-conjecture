import SectionConjecture.LogBound.RationalRows.Combined
import SectionConjecture.LogBound.RationalRows.Centres
import SectionConjecture.LogBound.MarkedJets.Uniform

/-!
# Uniform growth at the sampled level after adjoining coordinates

Lemma 12.2 (`lem:equations`) and (12.2) (`eq:scales`). The
exponent used in the window can be chosen from the preparation
alone. Both the graph size and its degrees may be chosen later.
-/

namespace SectionConjecture.LogBound.RationalRows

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

open RationalJets MarkedJets

variable {τ : Type} {P : Data k (Slots σ ρ f.π.a) τ}

/-- Combine the two polynomial costs before applying the single
division bound from (12.2). -/
theorem combine {U C d Z X Y T : ℝ} {a e : ℕ} (hu : 1 ≤ U) (hc : 1 ≤ C)
    (hd : 0 ≤ d) (hz : 0 ≤ Z) (hx : X ≤ C * d ^ e * Z) (hy : Y ≤ U * d ^ a * X)
    (hw : d ^ (a + e) ≤ T) : Y ≤ U * C * T * Z := by
  refine hy.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
  rw [← mul_assoc, mul_mul_mul_comm U, ← pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) hz

variable [Algebra.IsAlgebraic ℚ k] [Finite σ] [Finite ρ] [Finite τ]

set_option maxHeartbeats 390000 in
omit [IsAlgClosed k] in
/-- One bound for every order, every actual root on the marked
sheet and every later value of the coordinates on the graph.
The exponent α.exponent + e precedes the choice of P and R. -/
theorem uniform (r : Stages f C₁) (he : α.exponent + e ≤ C₁)
    (H : D.ListOnOpen z α K e) (L : ListBound H P) (R : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
        {W : Set (D.S → ℂ_[p])} {t i : ℕ} {S : r.Selected E D B W t i}
        {j : S.C.sample.R.reps} {v : Point H S j} (g : Roots v) (a : ℕ), 1 ≤ r.round.k i →
        let q := MarkedJets.entries g (r.level i)
        ∀ y' : τ → k, P.Defined q → P.Solves q y' →
        1 + affineHeight (Sum.elim q y') + affineHeight
            (joint (matrix a (algebraMap k k) (Sum.elim q y') (L.rows (r.level i) R))) ≤
          C * (r.round.k i : ℝ) ^ (r.window.τ₁ / 4) *
            (1 + affineHeight (r.closedTuple E i S.Z.B S.C.sample.s)) := by
  obtain ⟨C, hc, hC⟩ := MarkedJets.height (r := r) H R
  obtain ⟨U, hu, hU⟩ := L.estimate P R k
  refine ⟨U * C, one_le_mul_of_one_le_of_one_le hu hc, ?_⟩
  intro E B W t i S j v g a hi q y' hx hy
  let Z := 1 + affineHeight (r.closedTuple E i S.Z.B S.C.sample.s)
  have hz : 0 ≤ Z := add_nonneg zero_le_one (affineHeight_nonneg _)
  let d := (2 : ℝ) ^ r.level i
  have hq : 1 + affineHeight q ≤ C * d ^ e * Z :=
    (le_add_of_nonneg_right (affineHeight_nonneg _)).trans (hC g (r.level i) a)
  exact combine hu hc (pow_nonneg (by norm_num) _) hz hq (hU (r.level i) a q y' hx hy)
    (MarkedJets.absorb r he i hi)

end
end SectionConjecture.LogBound.RationalRows
