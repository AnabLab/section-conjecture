import SectionConjecture.LogBound.SeedEstimates.TiltMarked
import SectionConjecture.LogBound.SeedEstimates.MovingBlocks

/-!
# A marked cold vertex with the correct weights on both tapes

Use the adapted lattice basis itself for the cold panel. Its root
filtration is already the standard one at the negative integer weights,
and the original coordinates can therefore be used for the window.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open JointPlan.Centres JointPlan.Centres.ClearedLattice Restriction.Basis
open PeriodFlags Transport RationalRead Matrix

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {h d R : ℕ} {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {p : CentralPlan ok D Y F s}

set_option maxHeartbeats 400000 in
/-- The rational column map identifies the cold weights with the actual
half-integral input markers. No further integral change is needed. -/
theorem DisplayColumns.root_weight (c : DisplayColumns p) (wt : c.W.α → ℤ)
    (marker : ∀ i, c.marker i = (wt i : ℝ) / 2)
    (adapt : ∀ t : ℝ,
      ((((s.root.weight (-⌊2 * t⌋)).restrictScalars ℤ).comap
        (fromFrame c.a.frame)).comap (c.a.adjusted c.m c.n).subtype).map c.b.equivFun.toLinearMap =
          Submodule.pi {i | t < c.marker i} ⊥) :
    c.cold.live.root.weight = FlagInterpolation.std (-wt) := by
  change s.root.weight.comap (c.a.rationalColumns c.b) = _
  rw [c.a.rationalColumns_display]
  let i := (fromFrame c.a.frame).comp (c.a.adjusted c.m c.n).subtype
  have eq := display_weight i c.b c.b 0 s.root.weight wt (by
    intro t
    simp only [Nat.cast_zero, sub_zero, zero_add]
    have step := adapt t
    simp only [marker] at step
    exact step)
  have self : (displayChange c.b c.b).val = 1 :=
    LinearMap.toMatrix_id c.b
  rwa [self, Matrix.map_one _ (map_zero _) (map_one _), ModuleFlag.map_one_mat] at eq

/-- One adapted model for the retained-grid reads and the restrictions
on all integral bands. The Tate character is already in the panel. -/
structure PreparedTilt (p : CentralPlan ok D Y F s) where
  cols : DisplayColumns p
  hn : 0 < cols.n
  wt : cols.W.α → ℤ
  marker : ∀ i, cols.marker i = (wt i : ℝ) / 2
  weight : cols.cold.live.root.weight = FlagInterpolation.std (-wt)
  onto : ∀ t : ℝ, ((Submodule.pi {i | t < cols.marker i} (fun _ => (⊥ : Submodule ℤ ℤ))).comap
    cols.u.U.subtype).map cols.u.read = Submodule.pi {z | t < movingWeight (R := R) z} ⊥
  saturated : ∀ t : ℝ, Module.IsTorsionFree ℤ (((cols.W.α → ℤ) ⧸ cols.u.U) ⧸
    ((Submodule.pi {i | t < cols.marker i} (fun _ => (⊥ : Submodule ℤ ℤ))).map cols.u.U.mkQ))

set_option maxHeartbeats 400000 in
/-- The rational columns are an isomorphism even when the marking and
the two integral clearing factors vary with the reference point. -/
theorem PreparedTilt.card_eq (a : PreparedTilt p) :
    Fintype.card a.cols.W.α = Fintype.card s.root.n.α := by
  let M := a.cols.a.rationalColumns a.cols.b
  have bij : Function.Bijective M.mulVecLin :=
    a.cols.a.rationalColumns_bijective a.cols.b a.cols.hm a.hn
  simpa only [Module.finrank_pi] using (LinearEquiv.ofBijective M.mulVecLin bij).finrank_eq

variable {H : Hall} {A B : Panel 2 H (Unit ⊕ Fin h)}
    {f : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (f j)}
    {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))} {r : Pass D.1 H}

set_option maxHeartbeats 400000 in
/-- Prepare the shifted carrier before choosing an open or an arithmetic level. -/
theorem CentralPlan.prepare_tilt_sized
    (p : CentralPlan ok D ((tilt (jetSum (R := R) U V) R).pull r) F s)
    (ha : (A.pull r).toArithmeticSystem.Integral)
    (hw : ∀ v k, (A.fiber v).W k = FlagInterpolation.std (-AbelianPanel.relativeWeight) (-k))
    (hb : CommonBoundary hz B) (hU : PolynomialPower A d U) (hV : PolynomialPower B (R - 1) V) :
    ∃ a : PreparedTilt p, a.cols.W = FI.of (Fin (Fintype.card s.root.n.α)) := by
  obtain ⟨a⟩ := p.exists_arithmetic_marking (tilt_jetSum_integral_pull r ha hb hU hV)
  obtain ⟨m, n, hm, hn, b, w, u, disc, adapt, allowed, reads, onto, sat⟩ :=
    p.marked_tilt r hw hb hU hV s.root.n (fromFrame a.frame)
      (fromFrame_injective a.frame) (fromFrame_full a.frame) a.clear
  obtain ⟨c⟩ := p.cold_coordinates _ (a.rationalColumns_bijective b hm hn)
  let C : DisplayColumns p := ⟨a, m, n, hm, FI.of _, b, w, u, allowed, reads, c⟩
  choose wt hwt using disc
  let ready : PreparedTilt p := ⟨C, hn, wt, hwt, C.root_weight wt hwt adapt, onto, sat⟩
  have size := ready.card_eq
  change Fintype.card (Fin (Module.finrank ℤ (a.adjusted m n))) = Fintype.card s.root.n.α at size
  rw [Fintype.card_fin] at size
  exact ⟨ready, congrArg (fun k : ℕ => FI.of (Fin k)) size⟩

set_option maxHeartbeats 400000 in
/-- Forget the chosen register size. -/
theorem CentralPlan.prepare_tilt
    (p : CentralPlan ok D ((tilt (jetSum (R := R) U V) R).pull r) F s)
    (ha : (A.pull r).toArithmeticSystem.Integral)
    (hw : ∀ v k, (A.fiber v).W k = FlagInterpolation.std (-AbelianPanel.relativeWeight) (-k))
    (hb : CommonBoundary hz B) (hU : PolynomialPower A d U) (hV : PolynomialPower B (R - 1) V) :
    Nonempty (PreparedTilt p) := by
  obtain ⟨a, _⟩ := p.prepare_tilt_sized ha hw hb hU hV
  exact ⟨a⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
