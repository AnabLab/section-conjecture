import SectionConjecture.LogBound.JointPlan.Centres.HeldMovement
import SectionConjecture.LogBound.JointPlan.Centres.NominatedSamples
import SectionConjecture.LogBound.SeedEstimates.HeldPolygon
import SectionConjecture.LogBound.SeedEstimates.PhysicalColumns

/-!
# Physical realization of a nominated table

Read the full desk at the midpoint. Use the two moving frames on
the short remaining path to realize the nominated record at that point.
The terminal mark is the one selected in the Hodge comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags MarkedWires
open FlagInterpolation (Tape push)

variable {K : IntermediateField ℚ ℂ} {Pd : Desk K → Prop} {D : Subtype Pd}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}
    [Tangent.Current] {ok : Inputs Pd} {s : LivePlan ok D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I}
    {p : CentralPlan ok D X F s}
    {C₀ : Matrix s.root.n J ℚ} (cold : ColdCoordinates p C₀)
    {chart : JetChart t D.1} {W : Set D.1.Mark}
    {a b : s.root.n.α → ℤ} {r cost bound : ℝ}
    {M L : EmbeddingReturn D.1 → BlockFrame s.root.n.α}

open TraceCharts Restriction DigitWindows
open scoped Alphabet

open Arith PadicSchanuel Encoding EncodingParameters Filter Scales Coding PriceBounds
open MovingGates.Radial OutputJets Components

/-- The same constant pays for the identity window and every change of
origin allowed by the retained tapes. Fix it before obtaining the degree
and cutoff, so the two ends use a single sampled table certificate. -/
theorem ColdCoordinates.price_offsets {band : CentralBand}
    (side : WireSide cold.live.root.n h d R band)
    {offsets : Set (Fin h → ℤ)} (finite : offsets.Finite)
    (cost : ℝ) (hb : 1 ≤ bound) (B : Scales.Band)
    (V T : FI) (m : ℕ) {F₁ : Type} [Field F₁] [NumberField F₁]
    {P : Nat.Primes} {θ : F₁} (q : Coding.OutputJets.Pair V P θ R)
    (polys : Polynomials V q.β R) (hR : 1 < R) (hβ : q.β ≠ 0)
    {a₀ : ℕ} (ha : 0 < a₀) (c T₀ ε : ℝ) (hε : 0 ≤ ε) (small : ε < B.lower / 5)
    {G₀ : Hall} (pass : Pass D.1 G₀) (logs : Fin h → C(G₀.Mark, ℂ)) (comp : IsCompact W) :
    ∃ A : ℝ, 1 ≤ A ∧ (∀ z ∈ offsets, side.pathCost z ≤ A) ∧
      ∃ n : ℕ, ∀ᶠ k : ℕ in atTop,
        JointSampledAt B V T cold.live.root.n h d m a₀ q polys hR c T₀ ε
          (A * (cold.legFactor * cost)) (A * (cold.legFactor * bound)) pass logs W n k := by
  obtain ⟨A, hA⟩ := (finite.image side.pathCost).bddAbove
  have hmax : 1 ≤ max 1 A := le_max_left _ _
  refine ⟨max 1 A, hmax, fun z hz => (hA (Set.mem_image_of_mem _ hz)).trans
    (le_max_right _ _), ?_⟩
  have hk : 0 ≤ max 1 A * (cold.legFactor * bound) :=
    zero_le_one.trans (one_le_mul_of_one_le_of_one_le hmax
      (one_le_mul_of_one_le_of_one_le cold.legFactor_ge hb))
  exact eventually_joint_sampled_columns B V T cold.live.root.n h d m q polys hR hβ
    ha c T₀ ε _ _ hk hε small pass logs comp

set_option maxHeartbeats 400000 in
/-- The physical mark belongs to the original window. The active and
dormant evaluations use the same tapes as the column estimates. -/
theorem ColdCoordinates.held_record
    (active : chart.OnPath (E := D) W s.activeAtMark a M r cost)
    (dormant : chart.OnPath (E := D) W (fun v => quiescent (s.root.shot v).H) b L r cost)
    (bounded : ∀ v : EmbeddingReturn D.1, v.y ∈ W → (M v).Bounded bound ∧ (L v).Bounded bound)
    (hc : 1 ≤ cost)
    {ι : Type} [Finite ι] {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Function.Surjective π}
    (win : Bare.Window (cold.live.table π onto) cold.live.plan)
    (window : win.W = {v | v.y ∈ W})
    {band : CentralBand} (side : WireSide cold.live.root.n h d R band)
    {B : ℝ} (hB : 1 ≤ B) (change : win.b = 1 ∨ ∃ z : Fin h → ℤ,
      win.b = side.basis.pathGL (translateGL d z) ∧ side.pathCost z ≤ B)
    {I₀ X₀ O₀ : FI} {H₀ : Ranks.Hodge h d R}
    {A₀ : HodgeData (systems cold.live.root.n h d R I₀ X₀ O₀).shape H₀} {e : Bool}
    {M₀ : WireSide.Matrices cold.live.root.n I₀ X₀ O₀ h d R}
    {loc : Location A₀ e} {j : Fin R}
    {y : A₀.outputVariables.α → ℂˣ} {Y : A₀.outputVariables.α → ℂ}
    {u f : A₀.outputVariables.α} {hR : 1 < R} {anchor : Fin h} {scale : ℂ}
    {k x : ℝ} {ρ : D.1.A → ℂ} {m : C(unitInterval, D.1.Mark)}
    {W₀ : Set D.1.Mark} (sub : W₀ ⊆ W) (held : chart.Held W₀ r x ρ m)
    (z v : EmbeddingReturn D.1) (mid : z.y = m receiverHalf) (finish : v.y = m 1)
    (raw : RawBlocks M₀) (land : win.Lands v raw.activeMoving raw.dormantMoving)
    (record : SampledRecordAt (A := A₀) loc j y Y u f hR anchor scale k x
      (B * (cold.legFactor * cost)) (B * (cold.legFactor * bound)) raw) :
    z.y ∈ W₀ ∧ (∀ a, D.1.eval z.y a = ρ a) ∧
      ∃ P Q : Tape ℂ cold.live.root.n.α, win.Lands z P Q ∧
        HeldMovement (B * (cold.legFactor * cost)) (B * (cold.legFactor * bound)) x
          raw.activeMoving raw.dormantMoving P Q ∧
        ReadRecordAt (A := A₀) loc j y Y u f hR anchor scale k x M₀ P Q := by
  obtain ⟨read, leg, start, last, inside, small, near⟩ := held
  have first := mid.trans start.symm
  obtain ⟨δ, error, P, Q, hit, ma, md⟩ :=
    cold.physical_columns active dormant bounded hc win window side hB change leg
      (fun w => sub (inside w)) small z v first (finish.trans last.symm) land near
  refine ⟨?_, ?_, P, Q, hit, ⟨δ, error, ma, md⟩, record error P Q ma md⟩
  · rw [first]
    exact inside 0
  · rw [mid]
    exact read

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
