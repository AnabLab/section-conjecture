import SectionConjecture.LogBound.SeedEstimates.AdjustedSystem
import SectionConjecture.LogBound.SeedEstimates.MarkedJet
import SectionConjecture.LogBound.PeriodFlags.JetIntegral
import SectionConjecture.LogBound.MarkedCharts.LevelTorsors

/-!
# The integral restriction and its named moving system

For #2720, trmark 7–31 and 188–220. Perform the two integral
adjustments on the lattice of the arithmetic marking. The very same
columns prepare the cold step on the flag tapes and the system on
the frame torsor. All of this precedes the choice of precision.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open JointPlan.Centres JointPlan.Centres.ClearedLattice Restriction.Basis
open PeriodFlags Transport RationalRead PeriodLemmas.Kummer Matrix
open MarkedCharts MarkedCharts.LevelTorsors

attribute [local instance] Clarity.holds etaleAnFacts PeriodSystems.TateCharacter.Theory.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {H : Hall} {h d R : ℕ} {A B : Panel 2 H (Unit ⊕ Fin h)}
    {f : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (f j)}
    {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {r : Pass D.1 H}
    (p : CentralPlan ok D ((jetSum (R := R) U V).pull r) F s)

/-- Data chosen on a single side of the specialized central plan.
The moving markers concern the untwisted panel. -/
structure PreparedJet (p : CentralPlan ok D ((jetSum (R := R) U V).pull r) F s) (j : ℕ) where
  a : p.ArithmeticMarking
  m : ℕ
  n : ℕ
  hm : 0 < m
  hn : 0 < n
  W : FI
  b : Module.Basis W.α ℤ (a.adjusted m n)
  marker : W.α → ℝ
  u : Restriction W h d R
  discrete : ∀ i, ∃ z : ℤ, marker i = R + (z : ℝ) / 2
  adapted : ∀ t : ℝ,
    ((((s.root.weight (-⌊2 * (t - R)⌋)).restrictScalars ℤ).comap
      (fromFrame a.frame)).comap (a.adjusted m n).subtype).map b.equivFun.toLinearMap =
        Submodule.pi {i | t < marker i} ⊥
  allowed : u.U = (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker.map
    b.equivFun.toLinearMap
  reads : ∀ x : (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker,
    ∃ y : u.U, y.val = b.equivFun x.val ∧ (m : ℤ) • u.read y = a.clear.columns x.val.val
  onto : ∀ t : ℝ, ((Submodule.pi {i | t < marker i} (fun _ => (⊥ : Submodule ℤ ℤ))).comap
    u.U.subtype).map u.read = Submodule.pi {z | t < movingWeight (R := R) z} ⊥
  saturated : ∀ t : ℝ, Module.IsTorsionFree ℤ (((W.α → ℤ) ⧸ u.U) ⧸
    ((Submodule.pi {i | t < marker i} (fun _ => (⊥ : Submodule ℤ ℤ))).map u.U.mkQ))
  cold : ColdCoordinates p (a.rationalColumns b)
  integral : (inverseTate cold.target.toArithmeticSystem j).Integral
  transport : ∀ v w q, integral.trZ v w q =
    (scale 2 (r.sendLift v w q))⁻¹ ^ j • a.markedMatrix b v w q

set_option maxHeartbeats 400000 in
/-- Supply the arithmetic and filtered inputs simultaneously from the
central plan and the two given polynomial powers. -/
theorem CentralPlan.prepare_jet
    (ha : (A.pull r).toArithmeticSystem.Integral)
    (hw : ∀ v k, (A.fiber v).W k = FlagInterpolation.std (-AbelianPanel.relativeWeight) (-k))
    (hb : CommonBoundary hz B) (hU : PolynomialPower A d U) (hV : PolynomialPower B (R - 1) V)
    (j : ℕ) : Nonempty (PreparedJet p j) := by
  obtain ⟨a⟩ := p.exists_arithmetic_marking
    (jetSum_integral_pull r hU hV ha (hb.integral.pull r))
  obtain ⟨m, n, hm, hn, b, w, u, disc, adapt, allowed, reads, onto, sat⟩ :=
    p.marked_jet r hw hb hU hV s.root.n (fromFrame a.frame)
      (fromFrame_injective a.frame) (fromFrame_full a.frame) a.clear
  obtain ⟨c, hY, tr⟩ := a.jet_system b hm hn j
  exact ⟨⟨a, m, n, hm, hn, FI.of _, b, w, u, disc, adapt, allowed, reads, onto, sat, c, hY, tr r⟩⟩

namespace PreparedJet

variable {p} {j : ℕ} (d₀ : PreparedJet p j)

/-- The weight used by the cold chart is already standard in the
same order as the input to the frame torsor. -/
theorem weight :
    ∃ wt : d₀.W.α → ℤ, (∀ i, d₀.marker i = R + (wt i : ℝ) / 2) ∧
      d₀.cold.live.root.weight = FlagInterpolation.std (-wt) := by
  choose wt hw using d₀.discrete
  refine ⟨wt, hw, ?_⟩
  have eq := display_weight
    ((fromFrame d₀.a.frame).comp (d₀.a.adjusted d₀.m d₀.n).subtype) d₀.b d₀.b R
    s.root.weight wt (by
      intro t
      simp_rw [← hw]
      exact d₀.adapted t)
  have same : (displayChange d₀.b d₀.b).val = 1 := LinearMap.toMatrix_id _
  rw [same, Matrix.map_one _ (map_zero _) (map_one _), ModuleFlag.map_one_mat] at eq
  change s.root.weight.comap (d₀.a.rationalColumns d₀.b) = _
  rw [d₀.a.rationalColumns_display]
  exact eq

/-- Each requested precision has a full frame torsor of this same system. -/
theorem torsor (l : ℕ) :
    ∃ T : Torsor D.1.A (GL d₀.W.α (ZMod (2 ^ l))),
      IsFrameTorsor d₀.integral.onAnchorZ l T :=
  exists_frameTorsor d₀.integral.onAnchorZ d₀.integral.continuous_onAnchorZ l

end PreparedJet

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
