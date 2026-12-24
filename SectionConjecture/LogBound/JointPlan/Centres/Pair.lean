import SectionConjecture.LogBound.JointPlan.Centres.Minors
import SectionConjecture.LogBound.JointPlan.Centres.Simultaneous

/-!
# A common and an arc calculation on the same lift

Lemma 17.1 (`lem:table`). Keep the two integral presentations fixed
across the lifts. Read the ordinary minors on the selected embedding
of the very point used by the common flag.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence Groups
open Filter

variable {S : MarkedWires.Shape} {h d R : ℕ} {w : ℕ → ℕ}
  {f : Frame S h d}

/-- The two central presentations of §19.1, with their kernel
coordinates, before selecting any particular weighted slot. -/
structure Presentations (f : Frame S h d) (w : ℕ → ℕ) (R : ℕ) where
  left : FI
  right : FI
  main : ∀ i, Presentation (f.common.view (w i)) left R
  arc : ∀ i, Presentation (f.arc.view (w i)) right R
  mainMarker : left.α → ℝ
  arcMarker : right.α → ℝ
  energy : ℝ

/-- Subpower growth on the two integral changes of basis. -/
def Presentations.small (p : Presentations f w R) (u : ℕ → ℕ) (l : Filter ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l,
    (∀ j k, |((p.main i).matrix j k : ℝ)| ≤ (u i : ℝ) ^ δ) ∧
    (∀ j k, |((p.arc i).matrix j k : ℝ)| ≤ (u i : ℝ) ^ δ)

/-- The selected algebraic place, including the field and the
embedding on which the coordinate and minor estimates are made. -/
def JetData.atPlace {H : Ranks.Hodge h d R} (a : JetData S H) (v : Place) : Prop :=
  ∃ h : ∀ x, IsAlgebraic ℚ (a.embedding x),
    ({ K := a.field, embedding := a.embedding, algebraic := h } : Place) = v

open JetHeight Module in
/-- The matrix tested for ordinary minors has exactly the equation
rank of the supplied Hodge jets, even with redundant generators. -/
theorem JetData.equation_matrix_rank {H : Ranks.Hodge h d R} (a : JetData S H)
    (i : Fin R) [Fintype (Column a.pointVariables.α (i.val + 1))] :
    finrank ℂ (LinearMap.range (matrix (i.val + 1) a.embedding a.common
      a.ordinaryEquationColumn).transpose.mulVecLin) = (H.costs.jets i).c := by
  unfold common
  rw [ordinary_range, LinearEquiv.finrank_map_eq, a.equation_rank]
  have hmap : MvPolynomial.map a.embedding ∘ a.ordinaryEquationColumn = a.equationColumn :=
    funext a.equationColumn_map
  rw [← hmap]
  rfl

/-- The two unperturbed complex frames of one retained lift.
Only the common frame needs the estimates of §17.3. The shared
monomials keep their scaling. The common time centre is θ, while
the complex arc has its own nonzero time (§18, `pocode.tex`). -/
structure PairAt (p : Presentations f w R) (B : Scales.Band)
    (H : Ranks.Hodge h d R) (i : ℕ) (j : f.Γ i) where
  data : HodgeData S H
  place : data.jets.atPlace (f.place i j)
  ordinary : OrdinaryAt B (w i) R data.jets.ordinary data.jets.ordinaryEquationColumn
    data.jets.embedding
  main : Location data false
  arc : Location data true
  scales : main.inputScale = arc.inputScale
  commonExtension : Extension main
  arcExtension : Extension arc
  conversion : Conversion commonExtension (f.mainFlags i j).activeBound
  commonFlags : CentralFlags (p.main i) commonExtension (f.mainFlags i j) p.energy p.mainMarker
  arcFlags : CentralFlags (p.arc i) arcExtension (f.arcFlags i j) p.energy p.arcMarker
  kernel : ∀ r η, (p.main i).rawLength (f.mainFlags i j) p.mainMarker r η =
    (p.arc i).rawLength (f.arcFlags i j) p.arcMarker r η

namespace PairAt

variable {p : Presentations f w R} {B : Scales.Band} {H : Ranks.Hodge h d R}
  {i : ℕ} {j : f.Γ i} (g : PairAt p B H i j)

include g in
/-- Before weighting, the six uncharged readings agree at the
same band endpoint and active length. -/
theorem same_lengths (r η : ℝ) :
    (f.mainFlags i j).lengths r η = (f.arcFlags i j).lengths r η := by
  obtain ⟨hm, m⟩ := g.commonFlags.lengths r η
  obtain ⟨ha, a⟩ := g.arcFlags.lengths r η
  funext t
  cases t
  · exact hm.trans ha.symm
  · exact m.scalar.trans a.scalar.symm
  · rw [m.base, a.base, hm, ha, g.kernel]
  · rw [m.equations, a.equations, m.scalar, a.scalar]
  · rw [m.inputs, a.inputs, m.scalar, a.scalar]
  · exact m.output.trans a.output.symm

end PairAt
end
end SectionConjecture.LogBound.JointPlan.Centres
