import SectionConjecture.LogBound.AbelianPanel.Bounds
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HodgeBounds
import OAI.NumberTheory.Transcendence.Deep.Lisse.CellArch
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-!
# The canonical marking and degree-zero frame on a point
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies Cell Module Groups
open scoped unitInterval

namespace SectionConjecture.LogBound.AbelianPanel

variable (H : Hall)

lemma compatible_point : Compatible (single (SFT.base (Sp H.A))) := by
  have : Smooth (SFT.base (Sp H.A)).π := by change Smooth (𝟙 _); infer_instance
  have : IsProjective (SFT.base (Sp H.A)).π := by change IsProjective (𝟙 _); infer_instance
  exact Compatible.single (SnPair.compact _)

/-- Pull the constant Betti class along every path of markings. -/
def pointMark : Marking H Unit (single (SFT.base (Sp H.A))) 0 where
  b v := pointBetti (H.seat (H.loc v))
  flat a j := by
    let c := (H.seat.comp H.loc).comp a
    let d := ContinuousMap.const I (base H)
    have h (t) : (toE H).pt (c t) = d t := seat_over H (a t)
    let f := Along.singleCart (SFT.Cart.base (toE H))
    obtain ⟨z, hz⟩ := Cell.exists_constant_evB I (base H) (unitB (base H) ℚ 1)
    refine ⟨f.probePull ℚ 0 h z, fun t => ?_⟩
    rw [f.evB_probePull ℚ 0 h t rfl rfl (h t), hz, pointBetti_apply]
    erw [Along.pullB_unitB]
    rfl

lemma pointMark_apply (v : H.Mark) :
    (pointMark H).b v () = unitB (H.seat (H.loc v)) ℚ 1 := pointBetti_apply ..

lemma point_frame :
    ∃ d : Basis Unit H.A ((single (SFT.base (Sp H.A))).HN 0),
      ∀ v, FitsPeriod (H.seat (H.loc v)) ((pointMark H).b v) d 1 := by
  have : Smooth (SFT.base (Sp H.E)).π := by change Smooth (𝟙 _); infer_instance
  have : IsProjective (SFT.base (Sp H.E)).π := by change IsProjective (𝟙 _); infer_instance
  obtain ⟨d, hd⟩ := cartFrame (Along.isCart_singleCart
    (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))) (compact_coho (H := H) 0) (fieldUnit H)
  refine ⟨d, fun v => ?_⟩
  exact (show (⇑d) = _ from funext hd).symm ▸ unit_period_mark H v

/-- The marked line on the point has weight and Hodge degree zero. -/
lemma point_mhs (v : H.Mark) :
    FitsMHS (H.seat (H.loc v)) ((pointMark H).b v) ((Panel.tate 2 H 0).fiber v) := by
  have := CohomologyFiberLaws.holds
  have : Smooth (SFT.base (Sp H.A)).π := by change Smooth (𝟙 _); infer_instance
  have : IsProjective (SFT.base (Sp H.A)).π := by change IsProjective (𝟙 _); infer_instance
  obtain ⟨L, hL, -⟩ := CohomologyFiberLaws.mhs (pointBetti (H.seat (H.loc v)))
  obtain ⟨_, _, hf, hf'⟩ := single_bounds (s := H.eval v) hL
  have he : L = MHS.step Unit 0 := MHS.eq_step_of_F L (hf 0 le_rfl) (hf' 1 (by decide))
  change FitsMHS _ _ (MHS.step Unit (-0))
  rw [neg_zero, ← he]
  exact hL

private lemma tate_P (v : H.Mark) : (Panel.tate 2 H 0).P v = 1 := by
  rw [Panel.tate, Panel.powers_P, neg_zero, zpow_zero, map_one]

lemma point_panel (ha : (pointMark H).DefinesArithmeticTransport
    (Panel.tate 2 H 0).toArithmeticSystem) :
    ∃ d, (pointMark H).DefinesPeriodFrame d (Panel.tate 2 H 0) := by
  obtain ⟨d, hd⟩ := point_frame H
  have hp (v : H.Mark) :
      FitsPeriod (H.seat (H.loc v)) ((pointMark H).b v) d ((Panel.tate 2 H 0).P v) := by
    rw [tate_P]
    exact hd v
  exact ⟨d, ⟨⟨ha, point_mhs H⟩, hp⟩⟩

end SectionConjecture.LogBound.AbelianPanel
