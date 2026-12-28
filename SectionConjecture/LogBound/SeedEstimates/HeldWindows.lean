import SectionConjecture.LogBound.SeedEstimates.ReferenceFactorialWindow
import SectionConjecture.LogBound.SeedEstimates.HeldIssued

/-!
# The physical comparison on every registered window

Reserve one bound before the band and the finite offsets are chosen.
The two applications of the physical comparison retain the same inlet,
tests, and weights. The window at the arc uses the actual integral
translation through the prepared basis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags Function
open SeedCategory FlagRealization SAV AV Vertical TorusCharts MarkedWires
open FlagInterpolation (std)

attribute [local instance] Clarity.holds

universe z v v'

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D₀ : Desk K}
    {src D : Subtype (principal D₀)} {N : Generators src} {B : Tests N}
    {s : LivePlan (admissible src B.selection) D} {ι : Type} [Finite ι]
    {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Surjective π}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}
    {Y Y' : Panel 2 D.1 (PeriodFlags.Ix h d R)}
    {q : CentralPlan (admissible src B.selection) D Y' (shiftedFlag H d R) s}
    {Z : SystemData} {j : Pass src.1 Z.X.H}
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {V : Vertical.Family G n} {O : OriginChart G}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {sec : V.Normalized O} {P : U.Pullback sec}
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    [Module.Free (Localization.Away P.d) (P.Cover A)]
    [Module.Finite (Localization.Away P.d) (P.Cover A)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover A)]

variable {c : JetChart t D.1} {ι₀ : D.1.A →+* A} {x : D.1.A}
    {closed : ∀ i j l, H.δ i (H.dlog (H.δ j) l) = H.δ j (H.dlog (H.δ i) l)}

open JointPlan.Centres.Restriction JointPlan.Centres.Restriction.Basis

set_option maxHeartbeats 400000 in
/-- Upgrade the original registered window and all its translates with
a common cap independent of the chosen offset. -/
theorem LivePlan.GateAt.held_windows
    (gate : LivePlan.GateAt.{z,v} (P := P) (B := B) s Y c closed π onto ι₀ x)
    (a : PreparedTilt q) (cap mref : ℕ) :
    ∃ fuel : ℕ, cap ≤ fuel ∧ mref ≤ fuel ∧
    ∀ (W : Set D.1.Mark) (o : D.1.Mark), IsCompact W →
      (∀ y ∈ insert o W, D.1.eval y x ≠ 0) →
    ∀ (win : (a.cols.cold.live.table π onto).Window a.cols.cold.live.plan),
      win.W = {p | p.y ∈ insert o W} → win.b = 1 → win.Specializes →
    ∀ (b : a.cols.u.Basis) (forgotten : a.cols.u.forgotten.α → ℝ),
      (∀ i j, b.moving i j ≠ 0 → a.cols.marker i ≤ Sum.elim forgotten movingWeight j) →
      (∀ j i, b.project j i ≠ 0 → Sum.elim forgotten movingWeight j ≤ a.cols.marker i) →
    ∀ {f : Pass D.1 Z.X.H} {r : Z.X.H.A} {tests : Set D.1.A},
      LivePlan.IssuedOn.{z,v,v'} (B := B) (Z := Z) a.cols.cold.live (insert o W)
        win a.wt cap mref f r tests →
      (∀ z₀ : Fin h → ℤ,
        LivePlan.IssuedOn.{z,v,v'} (B := B) (Z := Z) a.cols.cold.live (insert o W)
          (win.rebase (b.pathGL (translateGL d z₀))) a.wt cap mref f r tests) →
      LivePlan.HeldIssuedOn.{z,v,v'} (B := B) (Z := Z) a.cols.cold.live (insert o W)
        win a.wt fuel mref f r tests ∧
      ∀ z₀ : Fin h → ℤ,
        LivePlan.HeldIssuedOn.{z,v,v'} (B := B) (Z := Z) a.cols.cold.live (insert o W)
          (win.rebase (b.pathGL (translateGL d z₀))) a.wt fuel mref f r tests := by
  let _ : HodgeMetric.Rules := HodgeMetric.rules
  have landing := a.cols.cold.landing_at (B := B) gate.landing
  obtain ⟨fuel, le, le', issue⟩ :=
    LivePlan.LandingAt.held_issued.{z,v,v'} (B := B) (Z := Z) landing cap mref
  refine ⟨fuel, le, le', ?_⟩
  intro W o comp reg win same iden spec b forgotten down back f r tests base shifts
  have run := issue (insert o W) ⟨o, Set.mem_insert _ _⟩ (comp.insert o) reg
  constructor
  · refine run win 1 a.wt same spec ?_ ?_ base
    · rw [iden, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Units.val_one]
      rfl
    · rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), ModuleFlag.map_one_mat]
      exact a.weight
  intro z₀
  let g : GL (a.cols.cold.live.table π onto).root.n.α ℂ := b.pathGL (translateGL d z₀)
  refine run (win.rebase g) (b.pathChange (translateGL d z₀)) a.wt same
    (win.rebase_source g spec).1 ?_ (PreparedTilt.path_weight (c := a) b forgotten down back z₀)
    (shifts z₀)
  change _ = (g * win.b).val
  rw [iden, _root_.mul_one] <;> rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
