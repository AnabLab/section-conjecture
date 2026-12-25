import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Norm
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.TwistRank
import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LineQuotient

/-!
# Determinant classes of vector bundles

The determinant is additive on short exact sequences of vector bundles of constant rank.
Twisting by a line changes the class by the rank times the class of that line.
-/

noncomputable section

open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace LineBundle

/-- The determinant class of a line bundle is its own Picard class. -/
theorem detPic_toMod {X : Scheme.{0}} (L : X.Line) : L.toMod.detPic = X.pic L :=
  L.vbOfRank.detPic_eq L.toMod.exteriorOne

end LineBundle

namespace ModSh

variable {X : Scheme.{0}}

/-- Determinant classes add in a short exact sequence whose ends are vector bundles
of constant rank. -/
theorem ShortExact.detPic_add {A B C : X.Mod} {i : A.Hom B} {p : B.Hom C} {a c : ℕ}
    (h : ShortExact i p) (hA : A.VBOfRank a) (hC : C.VBOfRank c) :
    B.detPic = A.detPic + C.detPic := by
  have seq : PeriodRelations.CycleClass.SES i p := ⟨h.inj, h.exact, h.surj⟩
  have hB := seq.rank_middle hA hC
  obtain ⟨LA, ⟨eA⟩⟩ := hA.exists_det_line
  obtain ⟨LC, ⟨eC⟩⟩ := hC.exists_det_line
  let e := detExact i p h.inj h.exact h.surj hA.exists_basis hC.exists_basis (b := a + c) rfl
  have eB : (B.exterior (a + c)).Equiv (LA * LC).toMod :=
    e.symm.trans ((eA.tensor eC).trans (tensorTwist LC.toMod LA))
  rw [hB.detPic_eq eB, hA.detPic_eq eA, hC.detPic_eq eC, Scheme.pic_mul]

set_option maxHeartbeats 400000 in
private def exteriorTwist (M : X.Mod) (L : X.Line) (n : ℕ) :
    ((M.twist L).exterior n).Equiv ((M.exterior n).twist (L ^ n)) where
  stalk _ := LinearEquiv.refl _ _
  good := Sheets.map_of_regAt fun x s hs ↦ by
    change ((M.exterior n).twist (L ^ n)).RegAt x s
    refine exterior_apply_regAt (M := M.twist L) ((M.exterior n).twist (L ^ n))
      (fun _ ↦ LinearMap.id) (fun v hv ↦ ?_) hs
    obtain ⟨u, hu⟩ := L.exists_frame x
    have hu' : (L ^ n).RegAt x (↑(u ^ n)) := by
      simpa only [Units.val_pow_eq_pow_val] using hu.pow n
    change (M.exterior n).TwRegAt (L ^ n) x
      (fun y ↦ Wedge.wedge (X.𝒪 y) n (fun i ↦ v i y))
    apply (hu'.tw_iff).mpr
    have hreg := M.regAt_wedge (v := fun i ↦ (u⁻¹).val • v i)
      (fun i ↦ (hu.tw_iff).mp (hv i))
    refine hreg.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simpa only [Pi.smul_apply', Units.inv_pow_eq_pow_inv, Pi.pow_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Wedge.wedge (X.𝒪 y) n).map_smul_univ (fun _ ↦ (u⁻¹).val y) (fun i ↦ v i y)

/-- Twisting a rank-`n` vector bundle by a line adds `n` times the class of the line
in its determinant. -/
theorem VBOfRank.detPic_twist {M : X.Mod} {n : ℕ} (h : M.VBOfRank n) (L : X.Line) :
    (M.twist L).detPic = M.detPic + n • X.pic L := by
  obtain ⟨K, ⟨e⟩⟩ := h.exists_det_line
  let e' : ((M.twist L).exterior n).Equiv (L ^ n * K).toMod :=
    (exteriorTwist M L n).trans (e.twist (L ^ n))
  rw [(h.twist L).detPic_eq e', h.detPic_eq e, Scheme.pic_mul, Scheme.pic_pow, add_comm]

end ModSh

end OAI.NumberTheory.Transcendence
