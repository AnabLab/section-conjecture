import SectionConjecture.LogBound.PlaneAnchor.Joins
import SectionConjecture.LogBound.AbelianPanel.Bounds
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.MixedLoci

/-!
# The weight-one filtration from half the marked period columns

For a smooth projective family, the first cohomology of a marked fibre is pure of weight one, so
`F¹` and its conjugate are complementary and `F¹` has half the full dimension. If half the columns
of an invertible period matrix lie in `F¹`, they therefore span it, and the whole Hodge filtration
is the coordinate filtration supported on those columns, moved by the period matrix. This is the
filtration input (C2.8) of the curve construction in the plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies

namespace ProjectiveFiltration

variable {n : Type} [DecidableEq n] [Fintype n]

/-- In a mixed Hodge structure which is pure of weight one, `F¹` has half the full dimension. -/
theorem two_mul_finrank (M : Groups.MHS n) (bot : M.W 0 = ⊥) (top : M.W 1 = ⊤) :
    2 * finrank ℂ (M.F 1) = Fintype.card n := by
  have dis := M.opposed.disjoint 1 1 1 rfl
  have spa := M.opposed.spanning 1 1 1 rfl
  simp only [sub_self, bot, top, bot_sup_eq, top_inf_eq] at dis spa
  have h := Submodule.finrank_sup_add_finrank_inf_eq (M.F 1) (Groups.conjSub (M.F 1))
  rw [top_le_iff.mp spa, le_bot_iff.mp dis, finrank_top, finrank_bot,
    PeriodRelations.Adelic.Polarization.dim_conj, finrank_fintype_fun_eq_card] at h
  omega

/-- If the columns of an invertible matrix indexed by `S` lie in a subspace of dimension `|S|`,
that subspace is the image of the coordinate subspace supported on `S`. -/
theorem eq_push_one {A : Matrix n n ℂ} (hA : IsUnit A) {S : Finset n}
    {V : Submodule ℂ (n → ℂ)} (dim : finrank ℂ V = S.card) (columns : ∀ k ∈ S, A.col k ∈ V) :
    V = MumfordTate.Spec.push A
      (IteratedPeriods.standardFiltration (fun k => if k ∈ S then 1 else 0)) 1 := by
  have ind : LinearIndependent ℂ (fun k : S => A.col k) :=
    (Matrix.linearIndependent_cols_of_isUnit hA).comp _ Subtype.val_injective
  have le : Submodule.span ℂ (Set.range fun k : S => A.col k) ≤ V :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact columns k k.2)
  have eq := Submodule.eq_of_le_of_finrank_eq le
    (by rw [finrank_span_eq_card ind, dim, Fintype.card_coe])
  apply le_antisymm
  · rw [← eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨Pi.single k.1 1, ?_, A.mulVec_single_one k.1⟩
    exact IteratedPeriods.PolarizedFlagFrame.single_mem_standardFiltration k.1 (by simp)
  · rintro _ ⟨x, hx, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_eq_sum]
    refine V.sum_mem fun k _ => ?_
    by_cases hk : k ∈ S
    · rw [op_smul_eq_smul]
      exact V.smul_mem _ (columns k hk)
    · have h0 : x k = 0 := hx k (by simp [hk])
      simp [h0]

end ProjectiveFiltration

/-- In weight one exactly half the columns in the first Hodge step
determine the entire Hodge filtration in the given frame. -/
theorem projective_filtration
    {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    (X : SchFT H.A) [Smooth X.π] [IsProjective X.π]
    (m : Marking H n (Cell.single X) 1)
    (d : Basis n H.A ((Cell.single X).HN 1))
    (P : Panel 2 H n) (hp : m.DefinesPeriodFrame d P)
    (S : Finset n) (half : 2 * S.card = Fintype.card n)
    (columns : ∀ s : H.Mark, ∀ k ∈ S, (P.P s).val.col k ∈ (P.fiber s).F 1) :
    ∀ s : H.Mark, (P.fiber s).F = MumfordTate.Spec.push (P.P s).val
      (IteratedPeriods.standardFiltration (fun k => if k ∈ S then 1 else 0)) := by
  intro s
  obtain ⟨bot, top, low, high⟩ := AbelianPanel.single_bounds (hp.mhs s)
  have unit : IsUnit (P.P s).val := (P.P s).isUnit
  have dim := ProjectiveFiltration.two_mul_finrank _ (bot 0 one_pos) (top 1 le_rfl)
  funext r
  rcases lt_trichotomy r 1 with hr | rfl | hr
  · rw [low r (by omega), eq_comm, eq_top_iff]
    intro x _
    rw [MumfordTate.Spec.mem_push_iff unit]
    intro i hi
    dsimp only at hi
    split_ifs at hi <;> omega
  · exact ProjectiveFiltration.eq_push_one unit (by omega) (columns s)
  · rw [high r hr, eq_comm, eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    have h0 : x = 0 := funext fun i => hx i (by dsimp only; split_ifs <;> omega)
    simp [h0]

end SectionConjecture.LogBound.PlaneTest
