import SectionConjecture.LogBound.JointPlan.Centres.TaylorGerms
import SectionConjecture.LogBound.MarkedWindows.PhysicalTape

/-!
# Physical table versus the displaced Taylor frame

The estimate compares all matrix entries before restriction to the
original registers. The point variables, equation slots and selector
fix the exponent before the Hodge data or the tape is chosen.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open PadicSchanuel.Polylogarithm MvPolynomial Equations.Jet
open Coding.OutputJets MarkedWindows PolynomialCopies
open FactorialColumns (onColumns torusAt)
open scoped MvPolynomialNorm Alphabet

/-- Extract the entries using the monoid structure of the given unit. -/
abbrev wireMatrix {ι : Type} {inst : Monoid (Matrix ι ι ℂ)}
    (u : @Units (Matrix ι ι ℂ) inst) : Matrix ι ι ℂ :=
  @Units.val _ inst u

/-- The packed matrix estimate at a specified exponent, for arbitrary
scalar and polynomial columns on a fixed register. -/
def ColumnLimit (z : RegisterMatch.Parameters) (I : Type) [Fintype I] [DecidableEq I]
    (N : ℕ) : Prop :=
  let f := (z.layout I).shape
  ∀ (H : ℝ), 2 ≤ H → ∀ {δ : ℝ}, 0 ≤ δ → ∀ {v : f.Q → ℂ}, ‖v‖ ≤ H →
    ∀ {F G : f.Lifts ℂ}, (∀ o i m, dist (coeff m (F o i)) (coeff m (G o i)) ≤ δ) →
    ∀ i j, dist (wireMatrix (f.model v F) i j) (wireMatrix (f.model v G) i j) ≤ H ^ N * δ

/-- Choose the exponent from the factorial layout alone, before a Hodge
structure, an embedding of its equations or any sampled values are given. -/
theorem factorial_column_limit (V T W : FI) {h R : ℕ} (d : ℕ) (hR : 1 < R)
    (sel : Fin h → V.α) (a : Fin h) :
    ∃ N : ℕ, ColumnLimit (FactorialColumns.parameters V T W hR sel a) (Request h d) N :=
  ((FactorialColumns.parameters V T W hR sel a).layout (Request h d)).shape.lip_model

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {S : MarkedWires.Shape}
    (T W : FI) (A : HodgeData S H) (ι : A.jets.equationGenerators.α ↪ T.α)
    (hR : 1 < R) (a : Fin h)

local notation "V₀" => JetData.pointVariables (HodgeData.jets A)
local notation "A₀" => onColumns T W A ι
local notation "z₀" => scalarParameters (onColumns T W A ι) hR a
local notation "s₀" => scalarShape (onColumns T W A ι) hR a
local notation "F₀" => PolynomialCopies.model (scalarShape (onColumns T W A ι) hR a) hR a (Request h d)

set_option maxHeartbeats 400000 in
/-- The entrywise comparison at both shutter steps for a fixed exponent. -/
abbrev TableTaylorBound (N : ℕ) : Prop :=
    ∀ (U : PhysicalTape V₀ z₀ (Request h d)) (step : Bool)
      {arc : Bool} (p : Location A₀ arc) (j : Fin R), j.val + 1 = R →
      ∀ (K L : ℕ) (y : output V₀ → ℂˣ) (Y : output V₀ → ℂ),
      spin ∘ Y = (fun i => (y i).val) →
      ∀ {M B η k s D δ : ℝ}, 2 ≤ M → ‖Y‖ ≤ M → 0 ≤ B → 0 ≤ η → 0 ≤ k → 0 ≤ D → 0 ≤ δ →
      PadicSchanuel.Encoding.decay k s 0 ≤ 1/2 →
      (∀ z, JetBound 1 z → JetBound B
        ((logChange j.val tatePeriodUnit (fun i => some (y i))).symm z)) →
      (∀ m ∈ (F₀).support (U.step step), (m.degree : ℝ) ≤ D) →
      (∀ m ∈ (F₀).support (U.step step), 0 < m (.inr 2) ∧
        ‖monoEval m (fun i => (y i).val)‖ ≤ Real.exp (-(k ^ s / 2 * m (.inr 2)))) →
      (∀ b i, ‖U.step step b i‖ * (physicalTailCost R D * PadicSchanuel.Encoding.decay k s K) +
        ‖playbackScale R L‖ * (B * η) ≤ δ) →
      (∀ b i, ReadsJet (V := V₀) j.val R K L y η (U.step step b (.inl i))
        (scalarGerm p j y Y (.inr 2) (.inr 5) b i)) →
      (∀ b μ, ReadsJet (V := V₀) j.val R K L y η (U.w b μ)
        (copyGerm p j y Y (.inr 2) (.inr 5) b μ)) →
      (∀ b i m, dist (((F₀).lifts (U.step step) Y b i).coeff m)
        (((playbackScale R L • taylorLifts p j tatePeriodUnit y Y (.inr 2) (.inr 5) hR a)
          b i).coeff m) ≤ δ) ∧
      ∀ l i, dist (wireMatrix ((F₀).flag (U.step step) Y) l i)
        (wireMatrix ((F₀).model Y (playbackScale R L •
          taylorLifts p j tatePeriodUnit y Y (.inr 2) (.inr 5) hR a)) l i) ≤ M ^ N * δ

set_option maxHeartbeats 400000 in
/-- Use the previously fixed exponent on every table with this point selector. -/
theorem table_taylor_dist_of_limit {N : ℕ}
    (limit : ColumnLimit (FactorialColumns.parameters V₀ T W hR
      (fun j => A.jets.torusAndLie (.inl j)) a) (Request h d) N) :
    TableTaylorBound T W A ι hR a N := by
  have lip : ColumnLimit z₀ (Request h d) N := by
    rw [scalarParameters_onColumns]
    exact limit
  unfold ColumnLimit at lip
  intro U step arc p j last K L y Y hy M B η k s D δ hM hY hB hη hk hD hδ half change deg dec
    cost scalarRead copyRead
  let E := torusAt p tatePeriodUnit y Y (.inr 2) (.inr 5)
  have each (b : Bool) (i : (F₀).In) (x : Ambient.Space ℂ (output V₀) (j.val + 1))
      (read : ReadsJet (V := V₀) j.val R K L y η (U.step step b i) x) (m : output V₀ →₀ ℕ) :
      dist (coeff m (lift R (U.step step b i) Y))
        (coeff m (playbackScale R L • centredSection E j x)) ≤ δ := by
    obtain ⟨x', hr, err⟩ := read
    have sub := (F₀).support_subset (U.step step) b i
    exact (centredSection_playback_near p j last K L (U.step step b i) y Y hy x x' hr
      hB hη change err hk hD half (fun l hl => deg l (sub hl))
      (fun l hl => dec l (sub hl)) m).trans (cost b i)
  suffices near : ∀ b i m, dist (((F₀).lifts (U.step step) Y b i).coeff m)
      (((playbackScale R L • taylorLifts p j tatePeriodUnit y Y (.inr 2) (.inr 5) hR a)
        b i).coeff m) ≤ δ from ⟨near, lip M hM hδ hY near⟩
  refine columnLifts_dist s₀ hR a
    (U.base step + FinalReturns.correction ((z₀).layout (Request h d)) U.r) U.w
    (scalarTaylor p j tatePeriodUnit y Y (.inr 2) (.inr 5))
    (copyTaylor p j tatePeriodUnit y Y (.inr 2) (.inr 5)) Y (playbackScale R L) hδ ?_ ?_
  · intro b i m
    exact each b (.inl i) _ (scalarRead b i) m
  · intro b μ m
    let i : (F₀).In := .inr (axis (Y := (s₀).Y) (s₀).d μ)
    let x := copyGerm p j y Y (.inr 2) (.inr 5) b μ
    have eq : U.step step b i = U.w b μ := U.polynomial step b μ
    have read := Eq.mpr (congrArg (fun w : MonomialWeights (output V₀) =>
      ReadsJet (V := V₀) j.val R K L y η w x) eq) (copyRead b μ)
    exact Eq.mp (congrArg₂ (fun (w : MonomialWeights (output V₀)) (P : MvPolynomial (output V₀) ℂ) =>
      dist (coeff m (lift R w Y)) (coeff m (playbackScale R L • P)) ≤ δ)
      eq (centredSection_copyGerm p j y Y (.inr 2) (.inr 5) b μ)) (each b i x read m)

/-- For a given Hodge datum, one exponent works simultaneously for all tapes,
locations, truncation parameters and ordinary scalar and copy reads. -/
theorem table_taylor_dist :
    ∃ N : ℕ, TableTaylorBound T W A ι hR a N := by
  obtain ⟨N, limit⟩ := factorial_column_limit V₀ T W d hR
    (fun j => A.jets.torusAndLie (.inl j)) a
  exact ⟨N, table_taylor_dist_of_limit T W A ι hR a limit⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
