import SectionConjecture.LogBound.ReceiverRamp.Steps

/-!
# One factor from the shared ramp

Proof-OrdinaryRun §9.2. Each pure visit preserves the number
of labels. The ramp alone introduces a factor of D.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverSize

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm TorusActions TorusCovariance TerminalFrames LocalWeights
open LocalWeights.UltrametricAbsoluteValue MarkedWires EndpointFlags ReceiverRamp
open Schanuel Schanuel.Presentation Filter PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped Classical ValuedScan
attribute [local instance] TorusCovariance.Run.fin

variable {S : Polylogarithm.Shape} {Z : Systems} {I : Type} [Fintype I] [DecidableEq I]
  {d₀ : ℕ} {b : RegisterMatch.Layout Z S I d₀} {G : Region} [HasFullValueGroup]
  {i : S.Q} {c : b.shape.Code} (w : ScalarRun.Toward b G c i)

theorem length : w.q = Fintype.card b.shape.Q := by
  simpa using Fintype.card_congr w.e

theorem product :
    (∏ k ∈ Finset.range w.run.n, (w.run.D k : ℕ)) = w.D := by
  have h : (∏ k ∈ Finset.range w.q, (w.run.D k : ℕ)) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    exact congrArg PNat.val (pure_step w ⟨k, Finset.mem_range.mp hk⟩).2.2
  rw [show w.run.n = w.q + 1 from rfl, Finset.prod_range_succ, h, one_mul, (last_step w).2.2]

/-- Size of the shared list at any page set, independently of both
terminal cutoffs. -/
theorem labels (J : FI) :
    Fintype.card (w.run.shared J).run.labels =
      w.D * Fintype.card (Ambient b J.α G) := by
  rw [w.run.card_shared, product]

variable {W : ValuedEnvironment ℕ} (T : ℕ → ScalarRun.Toward b G c i) (τ : ℕ → ℕ) (l : ℕ)
  (first second : ℕ → ℕ+)

/-- The cloud has the same shared count at every choice of the two
terminal cutoffs. -/
theorem cloud_labels (k : ℕ) :
    Fintype.card ((ScalarRun.cloud (fun k => (T k).run) τ l first second).data k).run.labels =
      (T k).D * Fintype.card (Ambient b (Fin (pageLen (fun j => (τ j).succ) l k)) G) :=
  labels (T k) (FI.of _)

/-- The sole remaining prices are a scaled ramp cutoff and a
bound on logarithmic coordinate sizes. -/
theorem fits {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : ∀ᶠ k in W.U, W.t k * ((T k).D : ℝ) ≤ A)
    (hy : ∀ᶠ k in W.U, (∀ a, |Real.log (ν ((T k).final.start a).val)| ≤ B) ∧
      |Real.log (ν (T k).u₀.val)| ≤ B) :
    OrderedBounds.Fits W (ScalarRun.cloud (fun k => (T k).run) τ l first second).cost := by
  refine ScalarRun.Toward.fits T τ l first second (N := Fintype.card b.shape.Q + 1)
    hA hB ?_ hD hy
  exact Eventually.of_forall fun k => le_of_eq (congrArg Nat.succ (length (T k)))

end
end SectionConjecture.LogBound.ReceiverSize
