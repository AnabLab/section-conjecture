import SectionConjecture.LogBound.PriceChange.TaylorSwitch
import SectionConjecture.LogBound.PriceChange.PhysicalShutters

/-!
# The shared and arc endpoints of the physical scalar route

Trwindow 316–352 and trcal 449–475. The ordinary endpoint uses the
first shutter code *at the shared point*. The arc endpoint uses the
second code at the last point. Neither comparison uses the intermediate
point as a Taylor target.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial Polylogarithm PolyAction TorusExpansion
open Schanuel MovingFlags Growth PriceChange ScalarSteps
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {V : FI} {θ : F} {p : Nat.Primes}
  {R h : ℕ} (q : Pair V p θ R) {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel : Fin h → V.α} {anchor : Fin h} (B : Band)

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

/-- The two targets of the scalar schedule in the order of the manuscript. -/
def shutterTarget (side : Bool) : Option Bool := if side then some true else none

/-- The measured state of the complete Taylor basis at one endpoint. -/
def scalarModel [Schanuel.StateSpace.Facts] {s : Shape} {ι : Type}
    {G : ScaledFamily ι} {K S : LogScale G.U} {N r : ℕ} {η : ℝ} (P : Measurement G K S N r η) (E : ℕ)
    (u : ι → s.Q → ℂ) (X : ι → s.Lifts ℂ) :=
  P.x (s.series (10 * E) G.U (fun i => s.model (u i) (X i)))

/-- The starting state uses the identity basis in these same weights. -/
def scalarOrigin [Schanuel.StateSpace.Facts] (s : Shape) {ι : Type}
    {G : ScaledFamily ι} {K S : LogScale G.U} {N r : ℕ} {η : ℝ} (P : Measurement G K S N r η) (E : ℕ) :=
  P.x (s.series (10 * E) G.U (fun _ => 1))

set_option maxHeartbeats 400000 in
/-- Identify the representatives already used by the physical walk and
its shutter extension with the two exact scaled Taylor models. -/
theorem calendar_physical_endpoints [Schanuel.StateSpace.Facts] {ι : Type}
    {G : ScaledFamily ι} {K S : LogScale G.U} {N r E : ℕ} {η L c C ε a : ℝ}
    (P : Measurement G K S N r η) (fit : MatrixModels.Fits G K N r)
    (control : CalendarControl S₀ (scalarCodeDegree V R) E ε)
    (room : 10 * E + 10 * (Shape.R S₀) ≤ N) (ha : 0 < a) (hC : 1 ≤ C)
    (w : ι → Option Bool → Shape.Code S₀) (u : ι → Option Bool → output V → ℂ)
    (table : ∀ᶠ i in G.U, OnShutter q B c (K.height i) (w i) (u i))
    (size : ∀ᶠ i in G.U, ∀ t j, ‖u i t j‖ ≤ L * K.height i ^ 4)
    (slots : ∀ᶠ i in G.U, ∀ t j, j ≠ .inr 2 → ‖spin (u i t j)‖ ≤
      exp (PhysicalTape.slotBudget V B (K.height i) C true j))
    (working : ∀ᶠ i in G.U, ∃ α s, B.admits α s ∧
      ‖spin (u i none (.inr 2))‖ ≤ exp (-(K.height i ^ s)))
    (X : ι → Bool → Shape.Lifts S₀ ℂ)
    (ends : ∀ᶠ i in G.U, ∀ b, TaylorEndpoint S₀ (K.height i) a (w i (some b))
      (u i (shutterTarget b)) (X i b)) :
    let read := fun b => calendarFlag (s := S₀) P E (fun i => w i (shutterTarget b))
      (fun i => u i (shutterTarget b))
    let final := fun b => scalarModel (s := S₀) P E
      (fun i => u i (shutterTarget b)) (fun i => X i b)
    (calendarFlag (s := S₀) P E 0 0).Represents
      (scalarOrigin S₀ P E) ∧
      ∀ b, read b = calendarPoint (final b) ∧ (read b).Represents (final b) := by
  intro read final
  let δ := B.lower / 10
  have pos : 0 < B.lower := by
    unfold Band.lower Band.upper
    linarith only [B.gamma.1]
  have small : 0 < δ := div_pos pos (by norm_num)
  have gap : δ < B.lower / 5 := by unfold δ; linarith
  have prep := K.grows.eventually (eventually_shutter_inputs (T := T) (W := W) (d := d)
    (hR := hR) (sel := sel) (anchor := anchor) q B c L hC small gap)
  have ready := (prep.and (table.and (size.and (slots.and working)))).mono
    (q := fun i =>
      (∀ t, Shape.CodeBounds S₀ (w i t) (K.height i ^ scalarCodeDegree V R)) ∧
      (∀ a b, ∀ m ∈ Shape.support S₀ (w i a), ‖spin (dot m (u i b))‖ ≤ 1 / 2) ∧
      Shape.Close S₀ (K.height i ^ (1 + δ)) (Shape.flag S₀ (w i none) (u i none))
        (Shape.flag S₀ (w i (some false)) (u i none)) ∧
      Shape.Close S₀ (K.height i ^ (1 + δ))
        (Shape.flag S₀ (w i (some false)) (u i (some false)))
        (Shape.flag S₀ (w i (some true)) (u i (some false))))
    fun i ⟨pay, A, heights, bounds, _, _, adm, tiny⟩ => pay adm A heights bounds tiny
  have grow : Tendsto (fun i => K.height i ^ (1 + δ) / K.height i) G.U atTop := by
    refine ((tendsto_rpow_atTop small).comp K.grows).congr' (.of_forall fun i => ?_)
    change K.height i ^ δ = K.height i ^ (1 + δ) / K.height i
    rw [← Real.rpow_sub_one (zero_lt_two.trans_le (fit.two_le i)).ne',
      add_comm, add_sub_cancel_right]
  have codes (x) := ready.mono fun _ h => h.1 x
  have letters (x y) := ready.mono fun _ h => h.2.1 x y
  have start := CalendarControl.taylor_of_switch (s := S₀) P control fit room (.inr 4) ha
    (c := fun i => w i none) (d := fun i => w i (some false))
    (v := fun i => u i none) (G := fun i => X i false)
    (codes none) (codes (some false)) (size.mono fun _ h => h none)
    (letters none none) (letters (some false) none) grow (ready.mono fun _ h => h.2.2.1)
    (ends.mono fun _ h => h false)
  have arc := CalendarControl.taylor_endpoints (s := S₀) P control fit room (.inr 4) ha
    (c := fun i => w i (some true)) (v := fun i => u i (some true)) (G := fun i => X i true)
    (codes (some true)) (letters (some true) (some true)) (ends.mono fun _ h => h true)
  refine ⟨start.2.1, ?_⟩
  intro b
  cases b
  · exact ⟨start.1, start.2.2⟩
  · exact ⟨arc.1, arc.2.2⟩

end SectionConjecture.LogBound.Coding.SmallColumns
