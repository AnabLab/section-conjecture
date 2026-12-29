import SectionConjecture.LogBound.JointPlan.Centres.HeldAtSample
import SectionConjecture.LogBound.PriceChange.IssuedRoles

/-!
# Two nominated records at the retained depth

The scalar input of the nomination fixes the terminal jet. Unpack the
common clocked table only once, then use the same shutter marking and
depth for both physical samples.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds MarkedSystems DigitWindows
open PadicSchanuel Encoding EncodingParameters Scales Coding PriceBounds MovingGates.Radial
open OutputJets Components FactorialColumns MarkedWires
open FlagInterpolation (push)
open PriceChange.RoleSlots (Depths)
open Filter
open scoped Alphabet

/-- One cutoff works for every depth in the grid's cusp interval. -/
theorem eventually_held_depth (c : ℕ) (M : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 0 < (k : ℝ) ∧ ∀ D : Depths,
      (∃ m ∈ Set.Icc (2 * ((c + 3 : ℕ) : ℝ)) M, D.Sm.val = m * k) →
      (k : ℝ) ≤ D.Sm.val ∧ D.Sm.val ≤ (k : ℝ) ^ ε * k := by
  have grow : Tendsto (fun k : ℕ => (k : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, grow.eventually_ge_atTop M] with k hk large
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨hk', ?_⟩
  rintro D ⟨m, ⟨lo, hi⟩, eq⟩
  have one : 1 ≤ m := by
    push_cast at lo
    linarith [Nat.cast_nonneg (α := ℝ) c]
  rw [eq]
  exact ⟨le_mul_of_one_le_left hk'.le one, mul_le_mul_of_nonneg_right (hi.trans large) hk'.le⟩

variable {F : Type} [Field F] [NumberField F] {P : Nat.Primes} {θ : F}
    {V T W : FI} {h d R m a n k N : ℕ} {B : Band} {hR : 1 < R}
    {anchor : Fin h} {q : Coding.OutputJets.Pair V P θ R} {b : Polynomials V q.β R}
    {c T₀ s ε C K : ℝ} {clock : ℂ} {value u tb ta : ℂˣ} {zb za : Fin h → ℂ}
    {J : Ranks.Hodge h d R}

section
variable {S : MarkedWires.Shape} {A : HodgeData S J}
    {main : Location A false} {arc : Location A true} {X : Extension main} {Z : Extension arc}
    (held : HeldTable B V T W h d m a n k N anchor q b hR c T₀ s ε C K clock value u tb ta
      zb za A main arc X Z)

include held

theorem HeldTable.point_variables : A.jets.pointVariables = V := by
  cases held with
  | pair _ fixed _ _ _ _ _ _ _ _ _ _ => exact fixed

set_option maxHeartbeats 400000 in
/-- Eliminate before specializing the shape. The point register in the
constructor is only propositionally equal to the chosen register. -/
private theorem HeldTable.by_columns {goal : Prop}
    (use : ∀ {S₀ : MarkedWires.Shape} (D : HodgeData S₀ J)
      (fixed : D.jets.pointVariables = V) (ι : D.jets.equationGenerators.α ↪ T.α)
      {α : F →+* D.jets.field} {f : D.jets.pointVariables.α → PowerSeries F}
      (U : SmallColumns.Table α (tableCodingAt fixed q b).1 (tableCodingAt fixed q b).2
        T W d hR (fun i => D.jets.torusAndLie (.inl i)) (fun i => D.jets.torusAndLie (.inr i))
        anchor a B m c k (onColumns T W D ι).jets.ordinaryEquationColumn f)
      (pb : Location (onColumns T W D ι) false) (pa : Location (onColumns T W D ι) true)
      (X₀ : Extension pb) (Z₀ : Extension pa)
      (lb : PaidLocationBounds pb B k s T₀ clock a N u tb)
      (la : PaidLocationBounds pa B k s T₀ clock a N u ta),
      HeldReading (A := D) (ι := ι) U pb X₀ lb value zb n ε C K →
      HeldReading (A := D) (ι := ι) U pa Z₀ la value za n ε C K →
      HEq A (onColumns T W D ι) → HEq main pb → HEq arc pa → HEq X X₀ → HEq Z Z₀ → goal) :
    goal := by
  cases held with
  | pair D fixed ι U pb pa X₀ Z₀ lb la left right =>
    exact use D fixed ι U pb pa X₀ Z₀ lb la left right HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

end

set_option maxHeartbeats 400000 in
/-- Use the four tape equalities from `BlockInput.Matches.scalar_tapes`.
The two output tuples are the actual marked samples. Their coordinates
are compared heterogeneously because the nominated output type is abstract. -/
theorem HeldTable.at_depth
    {A : HodgeData (FactorialColumns.systems V T W h d R).shape J}
    {main : Location A false} {arc : Location A true} {X : Extension main} {Z : Extension arc}
    (held : HeldTable B V T W h d m a n k N anchor q b hR c T₀ s ε C K clock value u tb ta
      zb za A main arc X Z)
    {j : Fin R} (last : j.val + 1 = R)
    {Mb Ma : Matrices W (FixedColumns.equations V T R) (FixedColumns.inputs V R)
      (FixedColumns.output (withBasis V) R) h d R} (rb : RawBlocks Mb) (ra : RawBlocks Ma)
    (ab : push (splitScalarFrame X).mat (centredScalarTape X j) = rb.activeScalar)
    (db : (splitScalarFrame X).tape = rb.dormantScalar)
    (aa : push (splitScalarFrame Z).mat (centredScalarTape Z j) = ra.activeScalar)
    (da : (splitScalarFrame Z).tape = ra.dormantScalar)
    {L : Type} [Field L] [CharZero L] [NeZero N] {β θ' : L}
    (M : ShutterRoots.Marking N (multiplier P ⌊ramp B k⌋₊ ^ m) (code B true R R k) β θ')
    (hb : β ≠ 0) (σ : L →+* completedAt none) (base : σ β = value.val)
    {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂]
    {w₁ : I₁ → completedAt none} {l₁ : I₁ → ℕ+} {g₁ : I₁ → ℝ}
    {w₂ : I₂ → completedAt none} {l₂ : I₂ → ℕ+} {g₂ : I₂ → ℝ}
    (Pb : PointRoots.Sample V.α N σ w₁ l₁ g₁) (Pa : PointRoots.Sample V.α N σ w₂ l₂ g₂)
    (dep : Depths) (hk : 0 < (k : ℝ))
    (lower : (k : ℝ) ≤ dep.Sm.val) (upper : dep.Sm.val ≤ (k : ℝ) ^ ε * k)
    (nearB : ∀ i, ‖Pb.value (cast (congrArg FI.α held.point_variables) i) - main.point i‖ ≤
      Real.exp (-(dep.Sm.val + k)))
    (nearA : ∀ i, ‖Pa.value (cast (congrArg FI.α held.point_variables) i) - arc.point i‖ ≤
      Real.exp (-(dep.Sm.val + k))) :
    let yb := terminalValues (V := V) false
      (M.values (V := V) hb σ (Pb.roots (RingHom.id ℂ)) u tb)
    let ya := terminalValues (V := V) true
      (M.values (V := V) hb σ (Pa.roots (RingHom.id ℂ)) u ta)
    ∃ (vb va : A.outputVariables.α → ℂˣ) (Yb Ya : A.outputVariables.α → ℂ)
      (ramp fac : A.outputVariables.α),
      SampledRecordAt (A := A) main j vb Yb ramp fac hR anchor
        (playbackScale R (q.a * b.a)) k dep.Sm.val C K rb ∧
      SampledRecordAt (A := A) arc j va Ya ramp fac hR anchor
        (playbackScale R (q.a * b.a)) k dep.Sm.val C K ra ∧
      HEq vb yb ∧ HEq va ya := by
  refine held.by_columns ?_
  intro S₀ D fixed ι α f U pb pa X₀ Z₀ lb la left right data hm ha hX hZ
  subst V
  obtain rfl := eq_of_heq data
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hX
  obtain rfl := eq_of_heq hZ
  have first := HeldReading.at_sample (A := D) (ι := ι) left M hb σ base Pb hk
    lower upper nearB last rb ab db
  have second := HeldReading.at_sample (A := D) (ι := ι) right M hb σ base Pa hk
    lower upper nearA last ra aa da
  exact ⟨_, _, _, _, Sum.inr 2, Sum.inr 5, first.2.2, second.2.2, HEq.rfl, HEq.rfl⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres TorusSamples
attribute [local instance] Place.field

set_option maxHeartbeats 400000 in
/-- Apply the joined point estimates before forgetting the retained row.
Use `held.point_variables` for the last identification of point registers. -/
theorem RowOutputs.origin_near {G W : FI} {h d R : ℕ}
    {sh : MarkedWires.Shape} {v : Place} {row : Reserved.Row sh h R v}
    {embed : row.chart.equationGenerators.α ↪ G.α}
    {B : Scales.Band} {q : Nat.Primes} {m k : ℕ} {σ : ℝ} {value u : ℂˣ} {c : ℕ}
    {commonTime arcTime : ℂ} {sample : row.chart.pointVariables.α → ℂ}
    {cb ca zb za : Fin h → ℂ} {S : MarkedWires.Shape} {J : Ranks.Hodge h d R}
    {A : HodgeData S J} {main : Location A false} {arc : Location A true}
    {X : Extension main} {Z : Extension arc}
    (installed : RowOutputs row.chart.pointVariables G W h d R
      (fun D e => Reserved.RowOrigin row (T := G) embed d D e)
      B q m k σ value u c commonTime arcTime sample cb ca zb za A main arc X Z)
    (fixed : A.jets.pointVariables = row.chart.pointVariables)
    (vb va : row.chart.pointVariables.α → ℂ) {δ : ℝ}
    (left : ∀ i, ‖vb i - v.embedding (row.chart.ordinary i)‖ ≤ δ)
    (right : ∀ i, ‖va i - sample i‖ ≤ δ) :
    (∀ i, ‖vb (cast (congrArg FI.α fixed) i) - main.point i‖ ≤ δ) ∧
    (∀ i, ‖va (cast (congrArg FI.α fixed) i) - arc.point i‖ ≤ δ) := by
  cases installed with
  | pair D e _ kept pb pa _ _ _ _ _ _ common point _ _ _ _ _ =>
    cases kept
    rw [common, eq_of_heq point]
    exact ⟨left, right⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
