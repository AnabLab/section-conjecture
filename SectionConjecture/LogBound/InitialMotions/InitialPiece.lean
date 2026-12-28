import SectionConjecture.LogBound.InitialMotions.Costs
import SectionConjecture.LogBound.PriceChange.InitialTerminal
import SectionConjecture.LogBound.PriceChange.RampBudget
import SectionConjecture.LogBound.PriceChange.TerminalRun

/-!
# The price and reading of a pure step of the ordinary prefix

Trwindow 316–335 and pojunction 155–164. The deep and time coordinates
are powers of slots. Each other coordinate introduces an algebraic
root with its displacement, including zero displacement. Charge the
diagonal of that root and read the matrix on the same prefix.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InitialMotions.Source

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Arith Real PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate)
open TorusActions TorusCovariance FullRows PriceChange.TerminalBudget
open Equiv (Perm)

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [NumberField K]
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {S : Shape} {n : ℕ} [NeZero n]
    (pc : GL S.Wire (ZMod n) →* Perm Λ) (i : S.Q) (e : L → ℕ+)
    (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {R : L → ℝ}
    (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (R j))

/-- Diagonal cost of the target root. A displaced root needs the
slopes of the wire but has zero pole order. -/
def targetCost (N : ℕ) : Source L K → GrowthBudget K e
  | .slot t k => rootPrice K e t k
  | .shifted x _ _ =>
    { (scalarBudget e {x}).puff (1 / N) with
      h := ρ
      h_nonneg v σ j := (hρ j).nonneg v σ
      h_summable j := (hρ j).summable }

theorem target_paid {u : Source L K} (hu : u.Priced e n ρ) :
    RootPaid (u.targetCost e hρ n) (u.targetRoot n) := by
  cases u with
  | slot t k => exact rampRoot_paid t k
  | shifted x hx f =>
    obtain ⟨hf, H⟩ := hu
    have hoff (v : Option Nat.Primes) (σ : K →+* completedAt v) :
        ((shifted x hx f).targetCost e hρ n).b v σ = |log ‖σ x‖| + infinity v / n := by
      simp only [targetCost, GrowthBudget.puff_b, scalarBudget, Finset.sum_singleton, infinity]
      split <;> simp
    constructor
    · intro v σ
      refine (centre_bill hx f hf (H v σ)).1.mono_b ?_
      rw [hoff]
      exact add_le_add (le_abs_self _) le_rfl
    · intro v σ
      refine (centre_bill hx f hf (H v σ)).2.mono_b ?_
      rw [hoff, map_inv₀, norm_inv, Real.log_inv]
      exact add_le_add (neg_le_abs _) le_rfl

/-- Price the relative action and both changes of mode coordinates. -/
def fare (N : ℕ) (u : Source L K) : GrowthBudget K e :=
  price D N (u.cost e D hρ N) 0 (u.targetCost e hρ N)

variable {y : S.Q → ℂˣ} (P : TorusActions.Endpoint n y) (s : Finset S.Q)

/-- One of the actual steps entering the coordinates of the start of the ramp. -/
def piece (u : Source L K) : Piece K e (Fin D × Λ) :=
  let A := enter P s i
  ⟨u.fare e D hρ n, ofRelative D pc A A.left A.right 1 (u.targetRoot n) (u.unit pc i e D hζ)⟩

theorem piece_reads (φ : K →+* qbar) (p : Port L K .arch)
    (ν : AbsoluteValue ℂ ℝ) (hi : i ∉ s) (hv : Radicals.Tame n ν) (hg : p.σ ζ = P.ζ)
    {h : L → ℝ} (hz : ∀ j, ‖p.z j‖ < rad e h j)
    {u : Source L K} (ha : u.Priced e n ρ)
    (hu : u.Reaches (v := none) i e p.σ p.z (RingHom.id ℂ) P h) :
    let A := enter P s i
    (u.piece pc i e D hζ hρ P s).Reads p (A.port pc ν 0 D A.left A.right).val := by
  intro A
  have read := (additive_reads pc i e D hζ p P s ν hi hv hg hz hu).1
  refine ⟨?_, read.1, read.2⟩
  exact ofRelative_paid D pc A A.left A.right 1 (u.targetRoot n) (u.unit pc i e D hζ)
    (stored pc i e D hζ hρ φ ha) one_paid (target_paid e hρ ha)

end
end SectionConjecture.LogBound.InitialMotions.Source
