import SectionConjecture.LogBound.AbelianPanel.Blocks

/-!
# Evaluating the columns of the relative period matrix

Evaluate a column on a rational Betti functional by extending coefficients.
The boundary vector of the rational frame remains the unit boundary at every mark.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell Module
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies

namespace SectionConjecture.LogBound.AbelianPanel.Framed

variable {H : Hall} {G : AGp (Sp H.E)} {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)} {d : Basis ι H.E ((single G.alg).HN 1)}
    (F : Framed Y a d)

/-- The period action on any column, in rational path coordinates. -/
theorem period_action (v : H.Mark)
    (q : (relative Y).HB (H.seat (H.loc v)) ℚ 1 →ₗ[ℚ] ℚ)
    (qC : (relative Y).HB (H.seat (H.loc v)) ℂ 1 →ₗ[ℂ] ℂ)
    (hcoeff : ∀ x, qC ((relative Y).coeffB (H.seat (H.loc v)) 1 (algebraMap ℚ ℂ) x) =
      (q x : ℂ)) (j : Unit ⊕ ι) :
    ∑ i, (F.P.P v).val i j * (q (F.m.b v i) : ℂ) =
      qC ((relative Y).periodN (H.eval v) 1 (F.c j)) := by
  have h := FitsPeriod.expresses (s := H.eval v) (F.frame.period v)
  refine Eq.trans ?_ ((h.map qC).eq j).symm
  exact Finset.sum_congr rfl fun i _ => congrArg ((F.P.P v).val i j * ·) (hcoeff _).symm

/-- The complexified first Betti basis element is the period of the first column. -/
lemma cast_first (h : G.AbVar) (v : H.Mark) :
    (relative Y).castB (H.seat (H.loc v)) 1 ℚ ℂ (F.m.b v (.inl ())) =
      (relative Y).periodN (H.eval v) 1 (F.c (.inl ())) := by
  obtain ⟨Ω, ho⟩ := ground_period h a d
  have e := (FitsPeriod.expresses (s := H.eval v) (F.frame.period v)).eq (.inl ())
  rw [F.period_matrix ho v] at e
  simp only [Function.comp_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq,
    Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, one_smul] at e
  exact e.symm

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space LogFam.spaceScalar

set_option maxHeartbeats 400000 in
/-- The boundary description of the rational first basis vector holds at every mark. -/
theorem first_at (v : H.Mark) :
    F.m.b v (.inl ()) = boundaryB (sectionOf G 0) (sectionOf G Y)
      (H.seat (H.loc v)) (unitB (H.seat (H.loc v)) ℚ 1) := by
  suffices ∀ B : Matrix (Unit ⊕ ι) Unit ℚ, Expresses B
      (boundaryB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc v)) ∘
        pointBetti (H.seat (H.loc v))) (F.m.b v) →
      F.m.b v (.inl ()) = boundaryB (sectionOf G 0) (sectionOf G Y)
        (H.seat (H.loc v)) (unitB (H.seat (H.loc v)) ℚ 1) from
    this _ (Expresses.basis _ _)
  intro B hb
  have := CohomologyFiberLaws.holds
  have h : Keeps (X := single (SFT.base (Sp H.A))) (Y := relative Y) (i := 0) (j := 1)
      (H.eval v) (H.eval v) (boundaryB (sectionOf G 0) (sectionOf G Y) (Sp.pt (H.eval v)))
      (boundary (sectionOf G 0) (sectionOf G Y)) :=
    CohomologyFiberLaws.delta (H.eval v) (difference (sectionOf G 0) (sectionOf G Y))
      (show (0 : ℤ) + 1 = 1 from rfl)
  have e := h.period (b := pointBetti (H.seat (H.loc v))) (b' := F.m.b v)
    (P := 1) (P' := F.P.P v) (d' := F.c) (D := inclusion H.A ι) (β := B)
    (d := fun i => (Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0
      (fieldUnit H i))
    (unit_period_mark H v) (F.frame.period v) hb (expresses_inclusion F.firstN)
  rw [F.first v, Units.val_one, Matrix.mul_one, Matrix.mul_one] at e
  have he : inclusion ℚ ι = B := by
    ext i j
    exact (algebraMap ℚ ℂ).injective (congrArg (fun m : Matrix (Unit ⊕ ι) Unit ℂ => m i j) e)
  subst B
  have e₀ := expresses_inclusion (R := ℚ) (b := F.m.b v) (x := fun _ => F.m.b v (.inl ())) rfl
  have he₀ := congrFun (e₀.left_unique hb) ()
  rw [Function.comp_apply, pointBetti_apply] at he₀
  exact he₀

end SectionConjecture.LogBound.AbelianPanel.Framed
