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

/-- The unit class at a mark has period one. -/
lemma point_period (H : Hall) (v : H.Mark) :
    (single (SFT.base (Sp H.A))).periodN (H.eval v) 0
      ((Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0
        (fieldUnit H ())) = unitB (H.seat (H.loc v)) ℂ 1 := by
  have h := (FitsPeriod.expresses (s := H.eval v) (unit_period_mark H v)).eq ()
  simp only [Function.comp_apply, Fintype.sum_unique, Units.val_one,
    Matrix.one_apply_eq, one_smul] at h
  refine h.trans ?_
  change (single (SFT.base (Sp H.A))).castB (H.seat (H.loc v)) 0 ℚ ℂ
    (pointBetti (H.seat (H.loc v)) ()) = _
  rw [pointBetti_apply, castB_unitB, map_one]

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space LogFam.spaceScalar

private lemma boundary_period {X : SchFT H.A} (s t : SFT.base (Sp H.A) ⟶ X)
    (u : H.A →+* ℂ) (x : (single (SFT.base (Sp H.A))).HN 0) :
    (pointsCell s t).periodN u 1 (boundary s t x) =
      δB (Sp.pt u) ℂ (difference s t) (show (0 : ℤ) + 1 = 1 from rfl)
        ((single (SFT.base (Sp H.A))).periodN u 0 x) := by
  have := Geo.Comparison.assembled
  have e : boundary s t x = coneδ (Geo.N H.A) (difference s t)
      (show (0 : ℤ) + 1 = 1 from rfl) x := rfl
  rw [e]
  unfold pointsCell
  unfold difference
  rw [period_delta]

/-- The image of the first de Rham basis element under the period comparison. -/
lemma period_first (v : H.Mark) :
    (relative Y).periodN (H.eval v) 1 (F.c (.inl ())) =
      δB (H.seat (H.loc v)) ℂ (difference (sectionOf G 0) (sectionOf G Y))
        (show (0 : ℤ) + 1 = 1 from rfl) (unitB (H.seat (H.loc v)) ℂ 1) := by
  unfold relative
  rw [F.firstN, boundary_period, point_period H v]
  rfl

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

/-- Rational normalization of the path functional at any mark. -/
theorem action_first (h : G.AbVar) (v : H.Mark)
    (q : (relative Y).HB (H.seat (H.loc v)) ℚ 1 →ₗ[ℚ] ℚ)
    (qC : (relative Y).HB (H.seat (H.loc v)) ℂ 1 →ₗ[ℂ] ℂ)
    (hcoeff : ∀ x, qC ((relative Y).coeffB (H.seat (H.loc v)) 1 (algebraMap ℚ ℂ) x) =
      (q x : ℂ))
    (hδ : qC (δB (H.seat (H.loc v)) ℂ (difference (sectionOf G 0) (sectionOf G Y))
      (show (0 : ℤ) + 1 = 1 from rfl) (unitB (H.seat (H.loc v)) ℂ 1)) = 1) :
    q (F.m.b v (.inl ())) = 1 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_one]
  exact (hcoeff _).symm.trans
    ((congrArg qC ((F.cast_first h v).trans (F.period_first v))).trans hδ)

/-- The boundary description of the rational first basis vector holds at every mark. -/
theorem first_at (h : G.AbVar) (v : H.Mark) :
    F.m.b v (.inl ()) = boundaryB (sectionOf G 0) (sectionOf G Y)
      (H.seat (H.loc v)) (unitB (H.seat (H.loc v)) ℚ 1) := by
  apply (relative Y).castB_injective (H.seat (H.loc v)) 1 ℚ ℂ
  rw [F.cast_first h v, F.period_first v]
  let s := H.seat (H.loc v)
  have hu : (single (SFT.base (Sp H.A))).castB s 0 ℚ ℂ (unitB s ℚ 1) = unitB s ℂ 1 := by
    rw [castB_unitB, map_one]
  rw [← hu]
  exact δS_postS (SFT.anFunctor s) ℚ (difference (sectionOf G 0) (sectionOf G Y))
    (algebraMap ℚ ℂ).toAddMonoidHom (show (0 : ℤ) + 1 = 1 from rfl) _

end SectionConjecture.LogBound.AbelianPanel.Framed
