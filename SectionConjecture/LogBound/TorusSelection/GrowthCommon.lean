import SectionConjecture.LogBound.TorusSelection.BudgetMenus
import SectionConjecture.LogBound.TorusLevels.DirectCommon
import SectionConjecture.LogBound.CostedLists.JointGrowth

/-!
# The reserved menu at the issue of one packet

Trchoice 348–425. On the original spread, price all five entries
with one chosen growth factor and the same margin. The list of
delays can include the thresholds of the actual operand banks.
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

open PriceChange TourFormats.ScalarBills CatalogueLevels.PhysicalLayer

variable {s : SourceTerms} {t : ScalarFormats} {r : Quoted z s v}
    {bills : TourFormats.ScalarBills r.reservation t}

open JointPlan.Centres MarkedDraws CostedLists

namespace Charges

variable {j : ℕ} {T₀ : ℝ} (w : Charges q j) (m₀ : Booked bills T₀)

attribute [local instance] ListTerms.finite ListTerms.tails

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Select the growth factor before the spread, delays or operands.
Use the full allowance to bound every partial sum of the estimates.
Fix the cost after the spread, before the fitting thresholds. Every
later delay works for the same cost, margin and five designs. -/
theorem common {I : Type} [Fintype I] (C : I → ℝ) (d : I → ℕ) :
    ∃ (e₀ : Envelope) (G₁ : ℕ → ℝ), w.base.env.F ≤ e₀.F ∧
      (∀ i, 1 ≤ G₁ i) ∧
      (∀ i, 1 ≤ (a.r.round.k i : ℝ) →
        G₁ i = e₀.C * (1 + Real.log (a.r.round.k i)) ^ e₀.degree / 5) ∧
      (∀ i, 1 ≤ (a.r.round.k i : ℝ) → ∀ (S : Finset I) (u : I → ℝ),
        (∀ l ∈ S, u l ≤ C l * (1 + Real.log (a.r.round.k i)) ^ d l) →
        ∑ l ∈ S, u l ≤ G₁ i) ∧
      let w' : Charges q j := { w with base := { w.base with env := e₀ } }
      ∀ (b₀ : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime)
        (_issued : let l := w'.lists m₀
          let n := Prescription.limit l.sizes
          let b := l.plan.base l.Λ v.regime (max j l.floor) n
          ∃ I C, b₀.plan = (b.register l.Λ v.regime n).delayFor I C)
        (i : ℕ) (hi : b₀.plan.threshold ≤ i)
        (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
          q.t i (q.w j).w.q)
        (U₁ : Type) [CommRing U₁] [IsDomain U₁]
        (lifts : ℕ+) (spread : SpreadFrames U₁ (2 * f.π.a) a.d b₀.plan.Active)
        (pick : Request (2 * f.π.a) a.d → b₀.plan.Active → Choices s.formats t)
        (_sel : ∀ ν y, spread.five ν y = m₀.templates (ν, pick ν y)),
        let T := (spread.generic.table lifts).prescription
        ∃ cost : Placements.Prices b₀.plan i v.regime T.limit,
        cost.growth = G₁ i ∧ ∀ delay : ℕ → ℕ,
        ∃ d : b₀.DirectCommon U₁ lifts i hi P a.d, d.spread = spread ∧ d.delay = delay ∧
          d.η = z.δ / 100 ∧ d.cost ≍ cost ∧ d.cost.growth = G₁ i ∧
          ∀ ν y j₀, let e₀ := m₀.entry ν (pick ν y) j₀
            e₀.plan.design e₀.pick = (d.spread.five ν y).reading j₀ ∧
            e₀.plan.T ≤ b₀.plan.env.F ∧
            8 * (((1 + 2 ^ e₀.plan.q) * (m₀.E + m₀.E) : ℕ) + 1 : ℝ) + 2 ≤ b₀.plan.env.F ∧
            10 * gateAllowance (bills.input e₀.index).moving +
              5 * gateAllowance (bills.input e₀.index).scalar + w.terminal ≤ b₀.plan.env.F := by
  let N := Prescription.limit (w.lists m₀).sizes
  obtain ⟨e₀, he, bound⟩ := Envelope.joint_growth (max w.base.env.F ((N : ℝ) + 2)) C d
  choose G₂ h using fun i => bound (max 1 (a.r.round.k i : ℝ)) (le_max_left _ _)
  let G₁ := fun i => e₀.C * (1 + Real.log (max 1 (a.r.round.k i : ℝ))) ^ e₀.degree / 5
  have le (i) : G₂ i ≤ G₁ i := by
    unfold G₁
    linarith [(h i).2.1]
  have one (i) : 1 ≤ G₁ i := (h i).1.trans (le i)
  have eq (i) (hi : 1 ≤ (a.r.round.k i : ℝ)) :
      G₁ i = e₀.C * (1 + Real.log (a.r.round.k i)) ^ e₀.degree / 5 := by
    simp only [G₁, max_eq_right hi]
  refine ⟨e₀, G₁, (le_max_left _ _).trans he, one, eq, ?_, ?_⟩
  · intro i hi S u hu
    exact ((h i).2.2 S u (by simpa only [max_eq_right hi] using hu)).trans (le i)
  intro w' b₀ issued i hi P U₁ _ _ lifts spread pick sel T
  obtain ⟨tags, paid⟩ := w'.payment m₀ (g := b₀.plan) issued T pick sel
  have letters : (T.limit : ℝ) + 2 ≤ b₀.plan.env.F := by
    have hn : T.limit ≤ N := Prescription.limit_le (w'.lists m₀).templates T tags
    refine (add_le_add_left (Nat.cast_le.mpr hn) 2).trans ?_
    refine ((le_max_right _ _).trans he).trans ?_
    let t := w'.lists m₀
    have fit : t.plan.Fits t.Λ v.regime (max j t.floor) (Prescription.limit t.sizes)
        b₀.plan := by
      obtain ⟨I, C', hplan⟩ := issued
      rw [hplan]
      exact Prescription.fits_delayFor ..
    exact (le_max_left _ _).trans ((le_max_left _ _).trans fit.format)
  have hk := one_lt_two.trans_le (P.two (q.w j).w)
  have growth : 5 * G₁ i ≤ e₀.C * (1 + Real.log (a.r.round.k i)) ^ e₀.degree := by
    rw [eq i hk.le]
    exact le_of_eq (by ring)
  have all (delay : ℕ → ℕ) :=
    @ListTerms.packet p _ k _ _ _ G U m y x c o b f l e a u _ z q j (w'.lists m₀) v b₀
      issued T delay tags i hk (G₁ i) (one i) growth
  obtain ⟨-, -, -, -, -, -, -, -, cost, hc⟩ := all (fun _ => 0)
  refine ⟨cost, hc, fun delay => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, room, -⟩ := all delay
  have hδ := z.hδ
  exact ⟨⟨spread, delay, _, by positivity, room, cost, letters⟩, rfl, rfl, rfl, HEq.rfl, hc, paid⟩

end Charges
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
