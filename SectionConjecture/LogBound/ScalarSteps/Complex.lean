import OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction.BidirectionalTransport
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.CauchyBoundsProof
import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Approximation
import OAI.NumberTheory.Transcendence.Schanuel.Proof

/-!
# One additive scalar step on the finite cells

Apply the Cauchy estimates in both directions to the same Fourier
action and the same return menus. Keep the displacement on the model
before passing to its finite representatives. Only the model must
have a product with a cold mode (trcal 449–495).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit ShiftedLattice CAT Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames FlagConstruction TorusPaths

variable {ι : Type} {w : ThermalScale ι} {s : Shape} {N : ℕ} [NeZero N]
  {c : s.Code} {i : s.Q} {η H t T B ζ τ : ℝ}

section

variable {V : ThermalReg w} {D : ι → ℕ} [∀ j, NeZero (D j)]
  {x : Bool → ι → s.Q → ℂ} {m : Bool → Bool → Finset (s.Label c i N)}
  {E : ThermalSystem w} [E.Kit]

/-- The additive transport acts on the actual Fourier labels. It can
be selected before the choice of the two approximating cells. -/
theorem model_leg (p : Action s N V) (hH : 100 ≤ H) (tune : Tuned w D η H)
    (size : ∀ a, ∀ᶠ j in w.U, ‖spin (x a j i)‖ ≤ Real.exp H)
    (fetch : ∀ a b, ∃ B', ∀ᶠ j in w.U, HasLogDisks H B' (m a b) (x a j) (x b j))
    (X : Bool → StateLimit E V) (q : ErrorBudget η t T (B * 2) ζ τ τ)
    (short : ∀ a, tailNorm (StateLimit.cold E V) (X a) t ≤ η / 2)
    (deep : ∀ a, tailNorm (StateLimit.cold E V) (X a) T ≤ ζ / 2)
    (lifts : ∀ a b, ∀ l ∈ masks p (m a b), l.LiftSuccess (X a) (X b) B (τ / 2) τ) :
    ∃ d : JetRegister V D ⇝ JetRegister V D,
      (∀ j, evalGL j d = torusTransport c i (D j) (p j) (x false j) (x true j)) ∧
      dist (run d (StateLimit.cold E (mode w D) ⊠ X false))
        (StateLimit.cold E (mode w D) ⊠ X true) ≤ 3 * 10^6 * η := by
  let := CauchyBound.holds
  let := ShearLaws.holds
  obtain ⟨d, data, matrix⟩ := exists_bidirectional_transport CauchyTransportEstimates.holds
    c i V p D x m η H hH tune size fetch
  exact ⟨d, matrix, data.dist_run_le X tune q short deep lifts⟩

end

variable [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
  {W : Env ι} [Disk.AtHeat W] {E : ThermalSystem W.thermalScale}
  {seat : Pairing.Seat W E} {δ : Bool → ℝ}

/-- Transfer a displacement along the given gate, allowing two
distinct endpoint errors. This works on the whole register. -/
theorem finite_displacement {R : ThermalReg W.thermalScale} {d : R ⇝ R}
    {x : Bool → StateLimit E R} {z : Bool → Cell W R} {e : ℝ}
    (bound : dist (run d (x false)) (x true) ≤ e)
    (hz : ∀ a, seat.On (δ a) (x a) (Stable.pure (z a))) :
    dist (run d (z false)) (z true) ≤ δ false + δ true + e := by
  have h := ((hz false).run d).right_le (hz true)
  rw [← Stable.pure_run, Stable.dist_pure] at h
  exact h.trans (by gcongr)

variable {V : ThermalReg W.thermalScale} {D : ι → ℕ} [∀ j, NeZero (D j)]
  {x : Bool → ι → s.Q → ℂ} {m : Bool → Bool → Finset (s.Label c i N)} [E.Kit]

/-- The analytic Fourier gate moves the sampled initial representative
to within the model fee and both sampling errors of the final one. -/
theorem scalar_additive_leg (p : Action s N V)
    (hH : 100 ≤ H) (tune : Tuned W.thermalScale D η H)
    (size : ∀ a, ∀ᶠ j in W.U, ‖spin (x a j i)‖ ≤ Real.exp H)
    (fetch : ∀ a b, ∃ B', ∀ᶠ j in W.U, HasLogDisks H B' (m a b) (x a j) (x b j))
    (X : Bool → StateLimit E V) (q : ErrorBudget η t T (B * 2) ζ τ τ)
    (short : ∀ a, tailNorm (StateLimit.cold E V) (X a) t ≤ η / 2)
    (deep : ∀ a, tailNorm (StateLimit.cold E V) (X a) T ≤ ζ / 2)
    (lifts : ∀ a b, ∀ l ∈ masks p (m a b), l.LiftSuccess (X a) (X b) B (τ / 2) τ)
    (z : Bool → Cell W (JetRegister V D))
    (hz : ∀ a, seat.On (δ a) (StateLimit.cold E (mode W.thermalScale D) ⊠ X a)
      (Stable.pure (z a))) :
    ∃ d : JetRegister V D ⇝ JetRegister V D,
      (∀ j, evalGL j d = torusTransport c i (D j) (p j) (x false j) (x true j)) ∧
      dist (run d (z false)) (z true) ≤ δ false + δ true + 3 * 10^6 * η := by
  obtain ⟨d, matrix, bound⟩ := model_leg p hH tune size fetch X q short deep lifts
  exact ⟨d, matrix, finite_displacement (d := d)
    (x := fun a => StateLimit.cold E (mode W.thermalScale D) ⊠ X a) (z := z) bound hz⟩

end

end SectionConjecture.LogBound.ScalarSteps
