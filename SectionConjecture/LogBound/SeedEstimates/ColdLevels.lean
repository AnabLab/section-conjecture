import SectionConjecture.LogBound.MarkedCharts.StableDepth
import SectionConjecture.LogBound.SeedEstimates.BandAction

/-!
# From an integral turn to the marked restriction

For #2721 and #3672, trmark 7–31 and 345–346. Compare the integral
frame at the root of the Laurent plan with the chosen stable frame,
then with the adjusted lattice used by the restriction. Both losses
are fixed before the wire level and the paths. The two paths below
have the same specified start and end marks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Matrix Transport JointPlan.Centres JointPlan.Centres.Restriction

attribute [local instance] Clarity.holds

section

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}

/-- The root represents a panel, even when its input occurrences have
nontrivial turns. Its plain comparison has zero logarithm. -/
theorem CentralPlan.root_move (p : CentralPlan ok D X F s)
    (q : EmbeddingReturn D.1) (i : ℤ) :
    (s.root.shot q).move i = p.source.tr q.x q.y q.route := by
  rw [p.shot, PointComparison.move, PointComparison.flow_zero _ _ rfl]
  exact _root_.one_mul _

end

namespace CentralPlan.ArithmeticMarking

local notation "lift₂" => GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])
local notation "base₂" => GeneralLinearGroup.map (algebraMap ℚ ℚ_[2])

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}
    {p : CentralPlan ok D X F s} (a : p.ArithmeticMarking)
    {J : Type} [Fintype J] [DecidableEq J] {m n : ℕ}

/-- The root frame sends the original coordinates to the issued ones.
The columns of the stable frame go in the opposite direction. -/
theorem turn_square (G : GL s.root.n.α ℚ) (v w : D.1.Mark)
    (r : D.1.Route (D.1.loc v) (D.1.loc w)) (A : GL s.root.n.α ℤ_[2])
    (h : lift₂ A = base₂ G * p.source.tr v w r * (base₂ G)⁻¹) :
    lift₂ A * (base₂ G * base₂ a.frame) =
      (base₂ G * base₂ a.frame) * lift₂ (a.input v w r) := by
  rw [h, mul_assoc, inv_mul_cancel_left, mul_assoc, mul_assoc, a.square]

/-- One loss for both comparisons, independent of the endpoints, routes
and requested depth. The basis is that of the actual adjusted lattice. -/
theorem turn_depth (G : GL s.root.n.α ℚ) (b : Module.Basis J ℤ (a.adjusted m n))
    (hm : 0 < m) (hn : 0 < n) :
    ∃ c : ℕ, ∀ (l : ℕ) (v w : D.1.Mark) (r t : D.1.Route (D.1.loc v) (D.1.loc w))
      (A B : GL s.root.n.α ℤ_[2]),
      lift₂ A = base₂ G * p.source.tr v w r * (base₂ G)⁻¹ →
      lift₂ B = base₂ G * p.source.tr v w t * (base₂ G)⁻¹ →
      GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation + c)) A =
        GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation + c)) B →
      GeneralLinearGroup.map (PadicInt.toZModPow l) (a.markedMatrix b v w r) =
        GeneralLinearGroup.map (PadicInt.toZModPow l) (a.markedMatrix b v w t) := by
  obtain ⟨c, hc⟩ := MarkedCharts.LevelTorsors.stable_depth (base₂ G * base₂ a.frame)
  refine ⟨c, fun l v w r t A B ha hb e => a.markedMatrix_level b hm hn v w r t l ?_⟩
  exact hc _ A B _ _ (a.turn_square G v w r A ha) (a.turn_square G v w t B hb) e

section

variable {h d R : ℕ} {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}
    {F' : ModuleFlag K (PeriodFlags.Ix h d R)} {p' : CentralPlan ok D Y F' s}
    (M : p'.ArithmeticMarking) {W : FI}

set_option maxHeartbeats 400000 in
/-- Read the raw input using any route with the same marked endpoints
and the same sufficiently deep root turn. The output still uses the
original route, on both parts of the digit graph. -/
theorem turn_band_graph (G : GL s.root.n.α ℚ) (b : Module.Basis W.α ℤ (M.adjusted m n))
    (u : Restriction W h d R) (l t : u.Basis) (hm : 0 < m) (hn : 0 < n)
    (hu : u.U = (M.clear.equations.rangeRestrict.comp (M.adjusted m n).subtype).ker.map
      b.equivFun.toLinearMap)
    (hc : ∀ z : (M.clear.equations.rangeRestrict.comp (M.adjusted m n).subtype).ker,
      ∃ w : u.U, w.val = b.equivFun z.val ∧ (m : ℤ) • u.read w = M.clear.columns z.val.val) :
    ∃ c : ℕ, ∀ (B : Region) (v w : D.1.Mark) (r r' : D.1.Route (D.1.loc v) (D.1.loc w))
      (A A' : GL s.root.n.α ℤ_[2]),
      lift₂ A = base₂ G * p'.source.tr v w r * (base₂ G)⁻¹ →
      lift₂ A' = base₂ G * p'.source.tr v w r' * (base₂ G)⁻¹ →
      GeneralLinearGroup.map (PadicInt.toZModPow (B.len + (↑(m * n) : ℤ_[2]).valuation + c)) A =
        GeneralLinearGroup.map (PadicInt.toZModPow (B.len + (↑(m * n) : ℤ_[2]).valuation + c)) A' →
      ∀ (x : Columns W.α B) (y : Columns (PeriodFlags.Ix h d R) B),
      (∃ hx : opP B (M.markedMatrix b v w r').val x ∈ t.allowed B,
        t.jointRead B ⟨_, hx⟩ = opP B (M.output.trZ v w r).val y) ↔
      ∃ hx : x ∈ l.allowed B, l.jointRead B ⟨_, hx⟩ = y := by
  obtain ⟨c, e⟩ := M.turn_depth G b hm hn
  refine ⟨c, fun B v w r r' A A' ha ha' eq x y => ?_⟩
  have es : opP B (M.markedMatrix b v w r').val = opP B (M.markedMatrix b v w r).val :=
    congrArg (fun z : GL W.α (Word B) => op z.val) (e B.len v w r r' A A' ha ha' eq).symm
  rw [es]
  exact M.band_graph b u l t hm hu hc v w r B x y

end

end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
