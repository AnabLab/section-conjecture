import SectionConjecture.LogBound.AbelianPanel.Base
import SectionConjecture.LogBound.AbelianPanel.Betti
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Unit

/-!
# Constant periods on the two ends of the cone sequence
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall}

/-- The Betti frame for the unit in degree zero. -/
def pointBetti {S : Scheme.{0}} (x : S.pt ℂ) :=
  (Basis.singleton Unit ℚ).map (unitB x ℚ)

lemma pointBetti_apply {S : Scheme.{0}} (x : S.pt ℂ) (i : Unit) :
    pointBetti x i = unitB x ℚ 1 := by
  rw [pointBetti, Basis.map_apply, Basis.singleton_apply]

lemma unit_period (H : Hall) :
    FitsPeriod (base H) (pointBetti (base H)) (fieldUnit H) 1 := by
  have := Geo.Comparison.assembled
  apply FitsPeriod.of_expresses (s := algebraMap H.E ℂ)
  constructor
  intro j
  simp only [Function.comp_apply, Fintype.sum_unique, Units.val_one, pointBetti_apply]
  rw [periodN_field, fieldUnit_value, period_unitD, castB_unitB]
  simp

/-- The comparison of the normalized unit over the Hall is still one. -/
lemma unit_period_mark (H : Hall) (v : H.Mark) :
    FitsPeriod (H.seat (H.loc v)) (pointBetti (H.seat (H.loc v)))
      (fun i => (Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0 (fieldUnit H i)) 1 := by
  apply FitsPeriod.pull (σ := algebraMap H.E H.A) (u := Along.singleCart
    (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))) (unit_period H)
    (Along.isCart_singleCart _) (seat_over H v)
  swap
  · exact fun _ => rfl
  intro i
  rw [pointBetti_apply, pointBetti_apply, Along.pullB_unitB]

variable {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The absolute comparison at the ground-field embedding. -/
theorem ground_period (h : G.AbVar) (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (d : Basis ι H.E ((single G.alg).HN 1)) :
    ∃ Ω : GL ι ℂ, FitsPeriod (base H) a d Ω :=
  have := h.smooth
  have := h.projective
  ((compact_coho (H := H) (B := G.alg) 1).period a d).exists

/-- The absolute comparison is constant at all marks. -/
theorem absolute_period {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)} {Ω : GL ι ℂ} (ho : FitsPeriod (base H) a d Ω)
    (v : H.Mark) :
    FitsPeriod (H.seat (H.loc v)) (constantBetti v a)
      (fun i => (Along.singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1 (d i)) Ω := by
  apply FitsPeriod.pull (σ := algebraMap H.E H.A) (u := Along.singleCart
    (G.alg.cart (Sp.map (algebraMap H.E H.A)))) ho (Along.isCart_singleCart _) (seat_over H v)
  · intro i
    rw [constantBetti, Basis.map_apply]
    rfl
  · exact fun _ => rfl

end SectionConjecture.LogBound.AbelianPanel
