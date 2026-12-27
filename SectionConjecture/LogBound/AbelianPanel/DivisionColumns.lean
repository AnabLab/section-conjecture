import SectionConjecture.LogBound.AbelianPanel.DivisionPull

/-!
# Cycle coordinates of the pulled-back positive path

For #2720, relativepaths 23–53. Read the difference between the
two logarithms in the absolute period basis. This determines the
boundary row independently of lifts in the relative extension.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Geo AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type}

/-- The period of a rational functional determines its cycle readings.
This applies equally to a normalized logarithm and to the pullback
along a division path. -/
theorem Framed.reading_of_period [Fintype ι] [DecidableEq ι]
    {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)} {Ω : GL ι ℂ}
    (F : Framed Y a d) (ho : FitsPeriod (base H) a d Ω) (v : H.Mark)
    (q : (relative Y).HB (H.seat (H.loc v)) ℚ 1 →ₗ[ℚ] ℚ)
    (qC : (relative Y).HB (H.seat (H.loc v)) ℂ 1 →ₗ[ℂ] ℂ)
    (cast : ∀ x, qC ((relative Y).coeffB (H.seat (H.loc v)) 1 (algebraMap ℚ ℂ) x) =
      (q x : ℂ)) (hfirst : q (F.m.b v (.inl ())) = 1)
    (u : ι → ℚ)
    (he : ∀ j, qC ((relative Y).periodN (H.eval v) 1 (F.c (.inr j))) =
      (F.P.P v).val (.inl ()) (.inr j) + ∑ i, Ω.val i j * (u i : ℂ)) :
    ∀ i, q (F.m.b v (.inr i)) = u i := by
  have eq : (fun i => (q (F.m.b v (.inr i)) : ℂ)) = fun i => (u i : ℂ) := by
    apply Matrix.vecMul_injective_of_isUnit Ω.isUnit
    funext j
    have hp := F.period_action v q qC cast (.inr j)
    rw [he, F.period_matrix ho v] at hp
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, hfirst, Rat.cast_one, mul_one] at hp
    simpa only [Matrix.vecMul, dotProduct, mul_comm] using add_left_cancel hp
  intro j
  exact_mod_cast congrFun eq j

variable [Fintype ι] [DecidableEq ι] (E : G.VecExt) (N : ℕ)
    (D : E.total.pt (Sp.pt (algebraMap H.E H.A))) [ExpTheory]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)} {Ω : GL ι ℂ}

set_option maxHeartbeats 400000 in
/-- With the record convention N L_D = L_Y − z Ω, the positive path
on the division fibre reads the negative of the cycle record on the
pulled-back columns. The lifts themselves need only be calibrated
on the vector extension. -/
theorem Framed.division_columns (F : Framed (E.p.pt _ ((N • 𝟙 E.total).pt _ D)) a d)
    (h : G.AbVar) (hb : E.total.Balanced (base H)) (ho : FitsPeriod (base H) a d Ω)
    (v : H.Mark) (L : E.total.Lie (base H)) (hL : E.total.exp (base H) L = atMark E.total D v)
    (ℓ : ι → Dual H.E E.total.ratLie)
    (hc : ∀ j, pullN 1 (extensionMap E ((N • 𝟙 E.total).pt _ D)) (F.c (.inr j)) =
      relativeInvariant (ℓ j) ((N • 𝟙 E.total).pt _ D))
    (z : ι → ℤ)
    (record : ∀ j, (F.P.P v).val (.inl ()) (.inr j) =
      N • extendDual (base H) (ℓ j) L + ∑ i, Ω.val i j * (z i : ℂ)) :
    ∀ i, divisionRead E N D v L hL ℚ (F.m.b v (.inr i)) = -(z i : ℚ) := by
  refine F.reading_of_period ho v (divisionRead E N D v L hL ℚ)
    (divisionRead E N D v L hL ℂ) (divisionRead_cast E N D v L hL) ?_
    (fun j => -(z j : ℚ)) ?_
  · rw [F.first_at]
    exact divisionRead_unit E N D v L hL
  · intro j
    rw [divisionRead_period E N D v L hL (ℓ j) _ (hc j) h hb, record]
    simp [Finset.sum_neg_distrib]

/-- Restriction fixes the absolute part, and the positive path fixes
the remaining boundary coefficient. -/
theorem Framed.division_pullB (F : Framed (E.p.pt _ ((N • 𝟙 E.total).pt _ D)) a d)
    (T : Framed (E.p.pt _ D) a d) (h : G.Good) (L : E.total.Lie (base H))
    (hL : E.total.exp (base H) L = atMark E.total D H.zero)
    (tz : ∀ j, logRead E D H.zero L hL ℚ (T.m.b H.zero (.inr j)) = 0)
    (z : ι → ℤ) (hz : ∀ i, divisionRead E N D H.zero L hL ℚ (F.m.b H.zero (.inr i)) =
      -(z i : ℚ)) (i : ι) :
    pullB (H.seat (H.loc H.zero)) ℚ 1 (divisionMap E N D) (F.m.b H.zero (.inr i)) =
      N • T.m.b H.zero (.inr i) - (z i : ℚ) • T.m.b H.zero (.inl ()) := by
  apply eq_of_restrict_logRead E D H.zero L hL ℚ
  · have hf := F.restB i
    have ht := T.restB i
    unfold restrictB at hf ht
    have he : restrictB (sectionOf G 0) (sectionOf G (E.p.pt _ D)) (H.seat (H.loc H.zero))
        (T.m.b H.zero (.inl ())) = 0 := by
      rw [T.firstB]
      exact (exact_δS_pullS _ _ _ (show (0 : ℤ) + 1 = 1 from rfl)).apply_apply_eq_zero _
    unfold restrictB at he
    rw [division_restrictB E N D h, map_sub, map_nsmul, map_smul, hf, ht, he, smul_zero, sub_zero]
  · rw [map_sub, map_nsmul, map_smul, tz, T.firstB, logRead_unit, nsmul_zero,
      smul_eq_mul, mul_one, zero_sub]
    exact hz i

end SectionConjecture.LogBound.AbelianPanel
