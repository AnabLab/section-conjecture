import SectionConjecture.LogBound.JointPlan.Centres.ClockedAtDepth
import SectionConjecture.LogBound.SeedEstimates.HeldMeasured
import SectionConjecture.LogBound.SeedEstimates.HeldTapeTests
import SectionConjecture.LogBound.Register.Labels

/-!
# A common physical depth for the retained lifts

Intersect the physical event with the sampled depth cutoff before
nominating any blocks. On a retained row both nominated records can
then be read at the actual midpoints of the two marked legs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags MarkedWires
open TraceCharts JointPlan.ProbeProducts Restriction DigitWindows Filter
open PriceChange.RoleSlots (Depths)
open scoped Alphabet

variable {K : IntermediateField ℚ ℂ} {Pd : Desk K → Prop} {D : Subtype Pd}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}

namespace JetChart

/-- The depth used for the two records and the stronger error on both legs. -/
structure HeldDepth {E : Desk K} (chart : JetChart t E) (W : Set E.Mark)
    (r η : ℝ) (k : ℕ) (dep : Depths) (read : Bool → E.A → ℂ)
    (v : Bool → EmbeddingReturn E) (leg : Bool → C(unitInterval, E.Mark)) : Prop where
  positive : 0 < (k : ℝ)
  lower : (k : ℝ) ≤ dep.Sm.val
  upper : dep.Sm.val ≤ (k : ℝ) ^ η * k
  held : ∀ e, chart.Held W r (dep.Sm.val + k) (read e) (leg e)
  finish : ∀ e, (v e).y = leg e 1

/-- Use the first event from `LegsOn.held_tape_tests` with depth
`fun i => (dep i).Sm.val + κ i`. The conclusion is a choice of the
event `keep` in `PhysicalLayer.held_layer`. The extra event can carry
the clocked row, point samples and marking data independent of nomination. -/
theorem eventually_keep_depth {survey : Flags.Survey} (u : survey.Schedule)
    {idx : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop} (round : Scales.Rounded idx α P)
    {U : Filter ℕ} (free : U ≤ atTop) {Λ : ℕ → Type}
    {chart : JetChart t D.1} {W : Set D.1.Mark} {r η : ℝ} (pos : 0 < η)
    {I : Type} [Fintype I] [DecidableEq I] {cost : ℝ}
    {N₀ N₁ : EmbeddingReturn D.1 → BlockFrame I}
    (c : ℕ) (M : ℝ) (dep : ℕ → Depths)
    (read : ∀ i, Λ i → Bool → D.1.A → ℂ) (v : ∀ i, Λ i → Bool → EmbeddingReturn D.1)
    (leg : ∀ i, Λ i → Bool → C(unitInterval, D.1.Mark)) :
    let κ := (Register.retained u round).k
    let len := (Register.schedule u round).scale
    ∀ {extra : ℕ → Prop}, (∀ᶠ i in U, extra i) →
    (∀ᶠ i in U, ∃ m ∈ Set.Icc (2 * ((c + 3 : ℕ) : ℝ)) M, (dep i).Sm.val = m * κ i) →
    (∀ᶠ i in U, ∀ x e,
      chart.Held W r ((dep i).Sm.val + κ i) (read i x e) (leg i x e) ∧
      (v i x e).y = leg i x e 1 ∧
      chart.LegCost (D := D) N₀ cost (leg i x e) (v i x e) ∧
      chart.LegCost (D := D) N₁ cost (leg i x e) (v i x e)) →
    ∀ᶠ i in U, extra i ∧ 0 < len i ^ 2 ∧
      (∃ m ∈ Set.Icc (2 * ((c + 3 : ℕ) : ℝ)) M, (dep i).Sm.val = m * (len i ^ 2 : ℕ)) ∧
      ∀ x, chart.HeldDepth W r η (κ i) (dep i) (read i x) (v i x) (leg i x) := by
  intro κ len extra he cusp paths
  have cutoff := (Register.retained u round).increasing.tendsto_atTop.eventually
    (eventually_held_depth c M pos)
  filter_upwards [he, cusp, paths, cutoff.filter_mono free] with i hi hdep all hk
  have square : κ i = len i ^ 2 := Register.square u round i
  obtain ⟨lo, high⟩ := hk.2 (dep i) hdep
  refine ⟨hi, ?_, ?_, fun x => ⟨hk.1, lo, high, fun e => (all x e).1,
    fun e => (all x e).2.1⟩⟩
  · rw [← square]
    exact Nat.cast_pos.mp hk.1
  · rw [← square]
    exact hdep

end JetChart

open Arith PadicSchanuel Encoding EncodingParameters Scales Coding PriceBounds MovingGates.Radial
open OutputJets Components FactorialColumns
open FlagInterpolation (push)

variable [Tangent.Current] {ok : Inputs Pd} {s : LivePlan ok D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {p : CentralPlan ok D X F s}
    {C₀ : Matrix s.root.n J ℚ} (cold : ColdCoordinates p C₀)
    {chart : JetChart t D.1} {W : Set D.1.Mark} {o : D.1.Mark}
    {a b : s.root.n.α → ℤ} {r cost bound : ℝ}
    {M L : EmbeddingReturn D.1 → BlockFrame s.root.n.α}

set_option maxHeartbeats 400000 in
/-- Read a nominated row using the identity window on the common side
and the window of its retained offset on the arc. Supply `scalar` by
`matched.scalar_tapes full` after rewriting the nomination equality. -/
theorem ColdCoordinates.measured_at_depth
    (active : chart.OnPath (E := D) (insert o W) s.activeAtMark a M r cost)
    (dormant : chart.OnPath (E := D) (insert o W)
      (fun v => quiescent (s.root.shot v).H) b L r cost)
    (bounded : ∀ v : EmbeddingReturn D.1, v.y ∈ insert o W →
      (M v).Bounded bound ∧ (L v).Bounded bound) (hc : 1 ≤ cost)
    {ι : Type} [Finite ι] {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Function.Surjective π}
    (win : Bare.Window (cold.live.table π onto) cold.live.plan)
    (window : win.W = {v | v.y ∈ insert o W}) (hs : win.Specializes) (id₀ : win.b = 1)
    {band : CentralBand} (main arc : WireSide cold.live.root.n h d R band)
    {B : ℝ} (hB : 1 ≤ B) (offset : Fin h → ℤ) (path : arc.pathCost offset ≤ B)
    {k : ℕ} {dep : Depths} {η : ℝ} {read : Bool → D.1.A → ℂ}
    {v : Bool → EmbeddingReturn D.1} {leg : Bool → C(unitInterval, D.1.Mark)}
    (kept : chart.HeldDepth W r η k dep read v leg)
    {V T : FI} {Mb Ma : WireSide.Matrices cold.live.root.n (FixedColumns.equations V T R)
      (FixedColumns.inputs V R) (FixedColumns.output (withBasis V) R) h d R}
    (rb : RawBlocks Mb) (ra : RawBlocks Ma)
    (left : win.Lands (v false) rb.activeMoving rb.dormantMoving)
    (right : (win.rebase (arc.basis.pathGL (translateGL d offset))).Lands (v true)
      ra.activeMoving ra.dormantMoving)
    {H₁ : Ranks.Hodge h d R}
    {A₁ : HodgeData (FactorialColumns.systems V T cold.live.root.n h d R).shape H₁}
    {energy : ℝ} {radius : ℕ}
    {Db Da : Display (FactorialColumns.systems V T cold.live.root.n h d R).shape}
    (fitB : FullLift.bounded radius (LongBlocks.ofRaw A₁ energy rb) Db)
    (fitA : FullLift.bounded radius (LongBlocks.ofRaw A₁ energy ra) Da)
    {H₀ : Ranks.Hodge h d R}
    {A₀ : HodgeData (FactorialColumns.systems V T cold.live.root.n h d R).shape H₀}
    {pb : Location A₀ false} {pa : Location A₀ true} {Eb : Extension pb} {Ea : Extension pa}
    (scalar : ∃ j : Fin R, j.val + 1 = R ∧
      push (splitScalarFrame Eb).mat (centredScalarTape Eb j) = rb.activeScalar ∧
      (splitScalarFrame Eb).tape = rb.dormantScalar ∧
      push (splitScalarFrame Ea).mat (centredScalarTape Ea j) = ra.activeScalar ∧
      (splitScalarFrame Ea).tape = ra.dormantScalar)
    {F₀ : Type} [Field F₀] [NumberField F₀] {P : Nat.Primes} {θ : F₀}
    {m den n N : ℕ} {B₀ : Scales.Band} {hR : 1 < R} {anchor : Fin h}
    {q : Coding.OutputJets.Pair V P θ R} {poly : Polynomials V q.β R}
    {c T₀ σ : ℝ} {clock : ℂ} {value u tb ta : ℂˣ} {zb za : Fin h → ℂ}
    (table : HeldTable B₀ V T cold.live.root.n h d m den n k N anchor q poly hR c T₀ σ η
      (B * (cold.legFactor * cost)) (B * (cold.legFactor * bound)) clock value u tb ta
      zb za A₀ pb pa Eb Ea)
    {E : Type} [Field E] [CharZero E] [NeZero N] {β θ' : E}
    (mark : ShutterRoots.Marking N (multiplier P ⌊ramp B₀ k⌋₊ ^ m) (code B₀ true R R k) β θ')
    (hb : β ≠ 0) (τ : E →+* completedAt none) (base : τ β = value.val)
    {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂]
    {w₁ : I₁ → completedAt none} {l₁ : I₁ → ℕ+} {g₁ : I₁ → ℝ}
    {w₂ : I₂ → completedAt none} {l₂ : I₂ → ℕ+} {g₂ : I₂ → ℝ}
    (Pb : PointRoots.Sample V.α N τ w₁ l₁ g₁) (Pa : PointRoots.Sample V.α N τ w₂ l₂ g₂)
    (nearB : ∀ i, ‖Pb.value (cast (congrArg FI.α table.point_variables) i) - pb.point i‖ ≤
      Real.exp (-(dep.Sm.val + k)))
    (nearA : ∀ i, ‖Pa.value (cast (congrArg FI.α table.point_variables) i) - pa.point i‖ ≤
      Real.exp (-(dep.Sm.val + k))) :
    let z : Bool → EmbeddingReturn D.1 := fun e =>
      ⟨leg e receiverHalf, leg e receiverHalf, RingHom.id _, rfl⟩
    let rate := B * (cold.legFactor * cost)
    let cap := B * (cold.legFactor * bound)
    let scale := playbackScale R (q.a * poly.a)
    ∃ (j : Fin R) (yb ya : A₀.outputVariables.α → ℂˣ) (Yb Ya : A₀.outputVariables.α → ℂ)
      (ramp fac : A₀.outputVariables.α), j.val + 1 = R ∧
      ((z false).y ∈ W ∧ (∀ a, D.1.eval (z false).y a = read false a) ∧
        win.HeldRegistration (A := A₀) (z false) rb Db rate cap k dep.Sm.val
          pb j yb Yb ramp fac hR anchor scale) ∧
      ((z true).y ∈ W ∧ (∀ a, D.1.eval (z true).y a = read true a) ∧
        (win.rebase (arc.basis.pathGL (translateGL d offset))).HeldRegistration (A := A₀)
          (z true) ra Da rate cap k dep.Sm.val pa j ya Ya ramp fac hR anchor scale) := by
  intro z rate cap scale
  obtain ⟨j, last, ab, db, aa, da⟩ := scalar
  obtain ⟨yb, ya, Yb, Ya, ramp, fac, rb', ra', _⟩ := table.at_depth last rb ra ab db aa da
    mark hb τ base Pb Pa dep kept.positive kept.lower kept.upper nearB nearA
  let g : GL (cold.live.table π onto).root.n.α ℂ := arc.basis.pathGL (translateGL d offset)
  have changed : (win.rebase g).b = g := by
    change g * win.b = g
    rw [id₀, _root_.mul_one]
  refine ⟨j, yb, ya, Yb, Ya, ramp, fac, last, ?_, ?_⟩
  · exact cold.held_measured (A₁ := A₁) (A₀ := A₀) (loc := pb) (j := j)
      active dormant bounded hc win window hs main hB (.inl id₀) (kept.held false)
      (z false) (v false) rfl (kept.finish false) rb left fitB rb'
  · exact cold.held_measured (A₁ := A₁) (A₀ := A₀) (loc := pa) (j := j)
      active dormant bounded hc (win.rebase g) window (win.rebase_source g hs).1 arc hB
      (.inr ⟨offset, changed, path⟩) (kept.held true)
      (z true) (v true) rfl (kept.finish true) ra right fitA ra'

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
