import SectionConjecture.LogBound.TraceCharts.MovingVertices
import SectionConjecture.LogBound.TraceCharts.LineRadii

/-!
# The line radius at a moving vertex

Trmark 437–467. The moving cusp can approach its own puncture to depth
K. At all other holes the separation bound of the base family suffices.
There is no dependence on the level torsor in the resulting exponent.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open Real (exp)

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds

variable {J T : Type} [CommRing T] {c : J → T} {holes : Finset T} {A L K : ℝ}
  {y : T →+* ℂ} (h : VertexBounds c holes A L y)

/-- Line coordinates at a vertex, including ordinary vertices with
zero displacement and the cusp with a moving nonzero displacement. -/
structure AtVertex (c : J → T) (holes : Finset T) (A L K : ℝ)
    (y : T →+* ℂ) (j : J) (z : ℂ) : Prop where
  near : ‖z - y (c j)‖ ≤ exp (-A * (1 + L))
  cusp : c j ∈ holes → exp (-K) ≤ ‖z - y (c j)‖

variable {j : J} {z : ℂ}

theorem AtVertex.centre (hj : c j ∉ holes) :
    AtVertex c holes A L K y j (y (c j)) :=
  ⟨by simp [(Real.exp_pos _).le], fun h => absurd h hj⟩

theorem AtVertex.circle (hK : A * (1 + L) ≤ K) {u : ℂ} (hu : ‖u‖ = exp (-K)) :
    AtVertex c holes A L K y j (y (c j) + u) := by
  constructor
  · rw [add_sub_cancel_left, hu, neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg hK)
  · intro _
    rw [add_sub_cancel_left, hu]

include h in
theorem VertexBounds.line (hA : 1 ≤ A) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hz : AtVertex c holes A L K y j z) :
    ‖z‖ ≤ exp (A * (1 + L) + K) ∧
      ∀ i ∈ holes, exp (-(A * (1 + L) + K)) ≤ ‖z - y i‖ := by
  have hp : 0 ≤ A * (1 + L) := mul_nonneg (by linarith) (by positivity)
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr (le_add_of_nonneg_right hK))
    have hb : 2 * ‖z - y (c j)‖ ≤ exp (A * (1 + L)) := by
      refine (mul_le_mul_of_nonneg_left (hz.near.trans (Real.exp_le_one_iff.mpr
        (by rw [neg_mul]; linarith))) (by norm_num)).trans ?_
      have ha := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ 1 + L)
      linarith [Real.add_one_le_exp (A * (1 + L))]
    linarith only [h.size j, norm_sub_norm_le z (y (c j)), hb]
  · intro i hi
    by_cases he : i = c j
    · subst i
      exact (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left hp))).trans (hz.cusp hi)
    · apply le_trans (Real.exp_le_exp.mpr (show -(A * (1 + L) + K) ≤ -A * (1 + L) by
        rw [neg_mul]; linarith))
      have hsep := h.sep j i hi he
      rw [map_sub] at hsep
      have hd := norm_sub_norm_le (y (c j) - y i) (z - y i)
      rw [sub_sub_sub_cancel_right, norm_sub_rev (y (c j)) z] at hd
      linarith only [hsep, hd, hz.near]

variable {G : Type} [Group G] {D : PuncturedLineData T} {F : Torsor D.B G}

theorem holeInv_le (x : F →+* ℂ) (i : T) (hi : i ∈ D.holes) {B : ℝ}
    (hb : exp (-B) ≤ ‖x (Jet.coord D F) - x (Jet.origin D F i)‖) :
    ‖x (holeInv (F := F) i hi)‖ ≤ exp B := by
  set u := (D.w_clear i hi).unit
  have he : x (algebraMap D.B F ↑u) = x (Jet.coord D F) - x (Jet.origin D F i) := by
    simp [u, Jet.coord, Jet.origin]
  have hm : ‖x (algebraMap D.B F ↑u)‖ * ‖x (holeInv (F := F) i hi)‖ = 1 := by
    rw [← norm_mul, holeInv, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, norm_one]
  rw [← he, Real.exp_neg] at hb
  have hb' : 0 < ‖x (algebraMap D.B F ↑u)‖ := lt_of_lt_of_le (by positivity) hb
  rw [← inv_eq_of_mul_eq_one_right hm]
  exact (inv_le_comm₀ hb' (Real.exp_pos _)).mpr hb

end SectionConjecture.LogBound.TraceCharts
