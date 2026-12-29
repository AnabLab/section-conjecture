import SectionConjecture.LogBound.SeedEstimates.PreparedIssue
import SectionConjecture.LogBound.Register.Labels
import SectionConjecture.LogBound.SeedEstimates.SeatFormat
import SectionConjecture.LogBound.TorusSelection.SeatStage

/-!
# Admission on the reserved page

Trchoice 348–425. Take the stage bound once for the two lists. The
issued seat retains its own pattern, ticket table and measured chart.
Only the page count and the format of its invoice enter the transfer.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}
variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
variable {q : WorkingAt z} {v : BudgetAt z}

open SeedEstimates PricePlan OperandLetters

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds
open scoped Grid Alphabet

local instance instAdmitSpace : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instAdmitFacts : Arena.Facts := Arena.Facts.holds

open SeedEstimates.M5 ArchSlice CircleSeed.OrdinaryTree

variable [Tangent.Current] {P : FramePages.{0}} {t : ScalarFormats}
    {cert : PriceCert v (SourceTerms.of_frames z P 6) t}
    {i w : ℕ} {D : t.Z → ℝ}

local notation "res₀" => cert.quote.reservation
local notation "cap₀" => JointPlan.Frame.sourceCap u.shape u.band.width a.r.window.lambda₀ z.t₀
local notation "acc₀" => Book.accuracy (PassiveWindows.allowance (z.δ / 100) cap₀ / 4 / 2)
  (5 * Request.count (2 * f.π.a) a.d)

omit [NumberField f.π.F] [Algebra f.π.F ℂ] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Tangent.Current] in
/-- The admission on the actual region. This statement uses just the
number of blocks in the source recipe and keeps the column types by
the equality of the reserved formats. -/
theorem PriceCert.AtStage.admit (stage : cert.AtStage D i)
    (scale : a.r.round.k i = w ^ 2) (j : P.Z)
    {N det : ℕ} (large : ∀ b, P.N j b ≤ N ∧ P.bound j b ≤ det)
    {F₀ : OccurrenceFormat} {x₀ : F₀.Entry ((w ^ 2 : ℕ) : ℝ) (res₀).J acc₀}
    {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (iss : PreparedIssue (w := w) x₀ X X')
    (same : (⟨iss.B, iss.I, iss.m, iss.N, iss.det, iss.cover, iss.budget⟩ :
      SeatFormat (res₀).J acc₀) = P.seatFormat (res₀) j large)
    (blocks : Nat.card (iss.recipe.shape (fun l => LeafSeat.shape (iss.n l))).J =
      Nat.card ((P.formats.recipe j).shape (P.formats.shape j)).J)
    (K : PairConstants)
    (rank : ∀ b, Fintype.card (LeafSeat.cols (P.index j) b) ≤ K.rank)
    (exponent : K.e ≤ v.regime.βmax)
    (lower : ((K.c + 3 : ℕ) : ℝ) ≤ K.C) (upper : K.C ≤ v.regime.C)
    (cost : K.κ ≤ K.ξ / 512 * GridInputs.cap.width)
    (temp : iss.scalar.temp = GridInputs.cap)
    (holes : ∀ b l occ, (iss.table.written b l occ).S.C.holes.card ≤ K.h)
    (deep : ∀ b l occ, Moving.firstJets ≤ (iss.table.written b l occ).C) :
    PairAdmission iss v.regime K := by
  have cap : v.Bc = cap₀ := congrArg BudgetAt.Bc cert.quote.exact_budget
  have count : iss.m = (res₀).count := congrArg SeatFormat.m same
  have card : ∀ b, Fintype.card (LeafSeat.cols iss.I b) ≤ K.rank := by
    let Bnd (f : SeatFormat (res₀).J acc₀) :=
      ∀ b, Fintype.card (LeafSeat.cols f.I b) ≤ K.rank
    exact (congrArg Bnd same).mpr rank
  obtain ⟨pos, nonneg, span, inner, pages, _⟩ := stage
  specialize pages j
  rw [cap] at pos span pages
  rw [scale] at inner pages
  rw [← count] at span
  refine ⟨pos, nonneg, exponent, inner, span, card, ?_, lower, upper, cost,
    le_rfl, by rw [temp]; exact le_rfl, holes, deep⟩
  erw [← blocks] at pages
  exact pages

omit [NumberField f.π.F] [Algebra f.π.F ℂ] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  [Tangent.Current] in
/-- Apply the two page estimates on the original indices of a physical
schedule. Each retained height is exactly the square of the label. -/
theorem PriceCert.on_schedule {s : SourceTerms} (c : PriceCert v s t)
    (D : t.Z → ℝ) {S : Flags.Survey} (u₀ : S.Schedule)
    {l₀ : Filter ℕ} (free : l₀ ≤ atTop) :
    ∀ᶠ i in l₀, a.r.round.k (u₀.index (i + 2)) =
      (Register.schedule u₀ a.r.round).scale i ^ 2 ∧ c.AtStage D (u₀.index (i + 2)) := by
  have hi : StrictMono (fun i : ℕ => u₀.index (i + 2)) :=
    u₀.asc.comp (show StrictMono (fun i : ℕ => i + 2) from
      fun _ _ h => Nat.add_lt_add_right h 2)
  filter_upwards [(hi.tendsto_atTop.mono_left free).eventually (c.at_stage D)] with i stage
  exact ⟨Register.square u₀ a.r.round i, stage⟩

omit [NumberField f.π.F] [Algebra f.π.F ℂ] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Tangent.Current] in
/-- Only the embedding changes at the observation. The same bound
applies on every reading of this issued scalar page. -/
theorem PriceCert.AtStage.scalar_room (stage : cert.AtStage D i)
    (scale : a.r.round.k i = w ^ 2) (j : t.Z)
    {F₀ : OccurrenceFormat} {x₀ : F₀.Entry ((w ^ 2 : ℕ) : ℝ) (res₀).J acc₀}
    {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (iss : PreparedIssue (w := w) x₀ X X')
    (blocks : Nat.card iss.scalar.m.src.J = Nat.card (t.page j).J)
    {δ : ℝ} (small : δ ≤ D j)
    {ℓ' σ' S} (rd : iss.Read ℓ' σ' S) :
    √(Nat.card rd.scalar.m.src.J : ℝ) * δ ≤ acc₀ / 16 * √(Real.log ((w ^ 2 : ℕ) : ℝ)) := by
  have cap : v.Bc = cap₀ := congrArg BudgetAt.Bc cert.quote.exact_budget
  have room := stage.2.2.2.2.2 j δ small
  rw [cap, scale, ← blocks] at room
  exact room

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
