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
  /-- One shift by kernel coordinates for each `P` and `D` column of the
  common presentation, the same on every slot (`PairAt.commonLift`). -/
  mainShift : ℕ → Request h d ⊕ Coeff h d R → left.α → ℤ
  /-- The same for the arc presentation (`PairAt.arcLift`). -/
  arcShift : ℕ → Request h d ⊕ Coeff h d R → right.α → ℤ
  /-- Both origins use the torsion splitting through `T`, so the arc
  polynomial frame has no translation. -/
  arcTorsion : ∀ i, (arc i).frame.c = 0

/-- One bound on the two integral changes of basis and on the shifts
of the `P` and `D` columns. In the adapted order the entries are
`0` and `±1` (`blueprint/Proof-RankTable.md`). -/
def Presentations.bounded (p : Presentations f w R) (l : Filter ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l,
    (∀ j k, |((p.main i).matrix j k : ℝ)| ≤ C) ∧
    (∀ j k, |((p.arc i).matrix j k : ℝ)| ≤ C) ∧
    (∀ c a, |(p.mainShift i c a : ℝ)| ≤ C) ∧
    (∀ c a, |(p.arcShift i c a : ℝ)| ≤ C)

/-- The marker of a `P` or `D` column: `m₀ + j/2` on `P` in weight `j`
and, on the diagonal, the larger marker `m₀ + 200 j` of the coefficient
in degree `j`, with `m₀ = 200 R + E` (trperiod 1240–1256). These are the
weights of `Extension.markers`. -/
def columnMarker (R : ℕ) (energy : ℝ) : Request h d ⊕ Coeff h d R → ℝ
  | .inl μ => 200 * (R : ℝ) + energy + (μ.degree : ℝ) / 2
  | .inr z => 200 * (R : ℝ) + energy + 200 * (z.2.degree : ℝ)

/-- The `P` coordinates of the basis column `c`. -/
def unitP (c : Request h d ⊕ Coeff h d R) : Request h d → ℂ :=
  fun μ => if c = .inl μ then 1 else 0

/-- The `D` coordinates of the basis column `c`. -/
def unitD (c : Request h d ⊕ Coeff h d R) : Coeff h d R → ℂ :=
  fun z => if c = .inr z then 1 else 0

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
structure PairAt (p : Presentations f w R) (B : Scales.Band) (u : ℕ → ℕ)
    (H : Ranks.Hodge h d R) (i : ℕ) (j : f.Γ i) where
  data : HodgeData S H
  place : data.jets.atPlace (f.place i j)
  /-- The §17.3 test at the active size `u i`; the labels keep `w i`. -/
  ordinary : OrdinaryAt B (u i) R data.jets.ordinary data.jets.ordinaryEquationColumn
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
  /-- Each shifted `P` and `D` column of the common presentation lies
  below its marker in the ambient markers of this lift. With the fixed
  shifts, one integral chart serves every slot (Lemma 17.1). -/
  commonLift : ∀ c, (p.main i).vector (fun a => (p.mainShift i c a : ℂ)) (unitP c) (unitD c)
    0 0 0 0 0 ∈ cutoff (f.mainFlags i j).marker (columnMarker R p.energy c)
  /-- The same on the arc presentation. -/
  arcLift : ∀ c, (p.arc i).vector (fun a => (p.arcShift i c a : ℂ)) (unitP c) (unitD c)
    0 0 0 0 0 ∈ cutoff (f.arcFlags i j).marker (columnMarker R p.energy c)

namespace PairAt

variable {p : Presentations f w R} {B : Scales.Band} {u : ℕ → ℕ} {H : Ranks.Hodge h d R}
  {i : ℕ} {j : f.Γ i} (g : PairAt p B u H i j)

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
