import OAI.Geometry.NodalSets.Elliptic.RealFinitePositiveBounds
import SectionConjecture.LogBound.TorusLevels.ReserveGrid
import SectionConjecture.LogBound.WireDecay.Chain
import SectionConjecture.LogBound.MarkedCatalogue.AlignedRadius

/-!
# One cutoff for both readings

Trchoice 371–425. Fix the finite menu, including its actual score functions,
before the cutoff. The extra tail uses a uniform bound on the wire rates, the
clip after rounding and the scheduled allowance for the final gates. Delay
and registration leave all these choices unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels.PricePlan

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {t : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds
open MarkedDraws MarkedCentres PriceRows Scales TorusCharts
open MarkedCatalogue MarkedSelection Construction ProgramModes

variable [Algebra f.π.F ℂ]
  {U : Opens D} {w : Working U} {z₀ : Regime}

open Volume CostedLists

open OperandLetters

namespace Prescription

variable {τ ι Λ : Type} [Finite τ] [Finite ι] [Finite Λ]

variable (templates : Λ → Five)

/-- A common rate for the receiver and the installed arrays. This also
covers the empty menu. -/
theorem wire_ceiling :
    ∃ C : ℝ, 0 < C ∧ ∀ a j, ((templates a).reading j).C ≤ C := by
  let f (z : Λ × LogBound.Test) := ((templates z.1).reading z.2).C
  let := Fintype.ofFinite (Λ × LogBound.Test)
  obtain ⟨C, hC, bound⟩ := OAI.Yau.real_finite_positive_majorant f
  exact ⟨C, hC, fun a j => bound (a, j)⟩

/-- Both forward comparisons use this same tail. -/
def readingTail (δ K : ℝ) : Decay :=
  WireDecay.decay (wire_ceiling templates).choose_spec.1
    ((score_ceiling templates).choose + δ / 100 / 4) K

variable (q : Prescription r E B t w τ) {δ : ℝ} (hδ : 0 < δ) (K : ℝ)

/-- Install the two-sided comparison before invoking `Thresholds.choose`.
At every original index we keep the previous tail. -/
def withReadings : Prescription r E B t w (Option τ) :=
  { q.forReading hδ with tails := fun
      | none => readingTail templates δ K
      | some a => q.tails a }

/-- The count registered for a given finite set of choices can be fixed
before the alternatives, the lifts and their frame degrees are known. -/
def sizes (a : Λ) : ℕ :=
  limit (fun j => ((templates a).reading j).pair.letters)

/-- Selecting an issued template at each request and alternative keeps
the full syntax bound below the ceiling fixed for the menu. -/
theorem limit_le {h d : ℕ} {A : Type} [Fintype A] (P : Prescriptions h d A)
    (sel : ∀ ν y, ∃ a, P.five ν y = templates a) :
    P.limit ≤ limit (sizes templates) := by
  let := Fintype.ofFinite Λ
  let := Fintype.ofFinite LogBound.Test
  refine Finset.sup_le fun z _ => ?_
  obtain ⟨a, ha⟩ := sel z.1 z.2.1
  refine (congrArg (fun t : Five => (t.reading z.2.2).pair.letters) ha).le.trans ?_
  exact (Finset.le_sup (f := fun j => ((templates a).reading j).pair.letters)
    (Finset.mem_univ z.2.2)).trans
      (Finset.le_sup (f := sizes templates) (Finset.mem_univ a))

variable {templates q hδ K}
    {depth N d : ℕ} {g : PricePlan r E B t w}

/-- The price plan still covers all the trace tails. The new tail and
the exact room needed by the operands hold on the very same plan. -/
theorem fits_readings
    (h : ((withReadings templates q hδ K).reserve templates).Fits ι z₀ depth N g)
    (T : Instructions (2 * f.π.a) d g.Active)
    (issued : ∀ n j ν y, ∃ a, T.five n j ν y = templates a) :
    q.env.F ≤ g.env.F ∧ g.error = (δ / 100) ^ 2 / 12 ∧
    (∀ a, (q.tails a).start ≤ g.cutoff ∧ (q.tails a).bound g.cutoff ^ 2 ≤ 2 * g.error) ∧
    (readingTail templates δ K).start ≤ g.cutoff ∧
    (readingTail templates δ K).bound g.cutoff ^ 2 ≤ 2 * g.error ∧
    g.ScoreRoom T (δ / 100) := by
  exact ⟨(le_max_left _ _).trans h.format, h.error_eq, fun a => h.small (some a),
    (h.small none).1, (h.small none).2,
    (withReadings templates q hδ K).reserve_room templates h T issued⟩

/-- The same selection of the finite designs gives the two numerical
fields of the direct packet. Delay can still use all subsequent fit
thresholds at this packet. -/
theorem packet_prices
    (h : ((withReadings templates q hδ K).reserve templates).Fits ι z₀ depth
      (limit (sizes templates)) g)
    (P : Prescriptions (2 * f.π.a) d g.Active) (delay : ℕ → ℕ)
    (sel : ∀ ν y, ∃ a, P.five ν y = templates a)
    {i : ℕ} (hk : 1 < (r.round.k i : ℝ))
    {G : ℝ} (one : 1 ≤ G)
    (growth : 5 * G ≤ q.env.C * (1 + Real.log (r.round.k i)) ^ q.env.degree) :
    g.ScoreRoom (P.instructions delay) (δ / 100) ∧
    ∃ c : Placements.Prices g i z₀ (P.instructions delay).limit, c.growth = G := by
  have room := (withReadings templates q hδ K).reserve_room templates h
    (P.instructions delay) (fun _ _ => sel)
  obtain ⟨logarithm, fee⟩ := h.costs ((P.instructions delay).terms hk)
    (limit_le templates P sel) hk.le growth
  exact ⟨room, ⟨G, one, logarithm, fee⟩, rfl⟩

/-- Specialize both rate bounds and the clip at an issued design with
the replica's actual grid margin. -/
theorem reading_design {B₁ : Design} (mem : ∃ a j, B₁ = (templates a).reading j)
    {κ : ℝ} (hk : 2 ≤ κ) (hδ : 0 < δ) (j : ℕ) :
    B₁.C ≤ (wire_ceiling templates).choose ∧
    B₁.pair.scoreBound ≤ (score_ceiling templates).choose ∧
    ∀ i, align p (Placements.fixedMargin κ (δ / 100) j) (B₁.pair.radius (signal κ j) i) ≤
      signal κ j * ((score_ceiling templates).choose + δ / 100 / 4) := by
  obtain ⟨a, t, rfl⟩ := mem
  have hc := (score_ceiling templates).choose_spec a t
  refine ⟨(wire_ceiling templates).choose_spec.2 a t, hc, fun i => ?_⟩
  have hd : 0 < δ / 100 := by positivity
  refine (le_abs_self _).trans (((templates a).reading t).pair.aligned_radius
    (signal_pos (one_lt_two.trans_le hk) j) (Placements.fixedMargin_pos hd hk j) ?_ hc i)
  unfold Placements.fixedMargin
  exact le_of_eq (by ring)

end Prescription
end
end SectionConjecture.LogBound.TorusLevels.PricePlan
