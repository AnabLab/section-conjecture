import SectionConjecture.LogBound.ReceiverPath.Chain
import SectionConjecture.LogBound.ReceiverRamp.Steps

/-!
# Identification of the ordered pure prefix

Proof-OrdinaryRun §§9.2–9.3. The common and arc products have
the same label action after each prefix.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverPath

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm TorusActions TorusCovariance TerminalFrames LocalWeights
open LocalWeights.UltrametricAbsoluteValue MarkedWires EndpointFlags ReceiverRamp InitialMotions
open Equiv (Perm)
open scoped Classical

variable {S : Polylogarithm.Shape} {Z : Systems} {I : Type} [Fintype I] [DecidableEq I]
  {d₀ : ℕ} {b : RegisterMatch.Layout Z S I d₀} {G : Region} [HasFullValueGroup]
  {i : S.Q} {c : b.shape.Code} (w : ScalarRun.Toward b G c i)
  {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : GL b.shape.Wire (ZMod (2 ^ G.len)) →* Perm Λ)

/-- Target of the pure visits, with the two roots at the deep end. -/
def source : Vertex b.shape (2 ^ G.len) :=
  before w.common w.final.reference.left w.a₀ w.u₀ w.ρ₁ w.ρ₂ w.h₁ w.h₂

theorem prefix_vertex {j : ℕ} (hj : j ≤ w.q) :
    w.run.x j = vertex (source w) (visits w.e j).toFinset :=
  path_visits w.e w.common w.final.reference.left w.a₀ w.u₀ w.ρ₁ w.ρ₂
    w.h₁ w.h₂ w.c w.D w.hζ w.hz₁ w.hz₂ hj

theorem source_vertex : w.run.x w.q = source w := by
  rw [prefix_vertex w le_rfl, visits_all, finish_vertex]

theorem steps_succ (r : ScalarRun b G c i) (j : ℕ) (h : j < r.n) :
    r.stepsTo (j + 1) h =
      (r.stepsTo j (Nat.le_of_succ_le h)).step (r.x (j + 1)) (r.axis j) (r.code j)
        (r.D j) (r.fixed j h) (r.left j h) (r.right j h) := rfl

/-- Equality of the actual ordered products with those obtained from
the prefix of the prescribed list of coordinates. -/
theorem prefix_products {j : ℕ} (hj : j ≤ w.q) :
    (w.run.stepsTo j (Nat.le_succ_of_le hj)).relProducts pc =
      (chain (source w) ν (fun _ => 1) (visits w.e j)).relProducts pc := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let k : Fin w.q := ⟨j, hj⟩
    obtain ⟨ha, hc, hd⟩ := pure_step w k
    have hz : w.run.x (j + 1) =
        vertex (source w) (insert (w.e k) (visits w.e j).toFinset) := by
      rw [prefix_vertex w hj, visits_succ w.e hj, List.toFinset_cons]
    erw [steps_succ w.run j, visits_succ w.e hj, chain_succ,
      step pc _ _ _ _ (enter (source w).first (visits w.e j).toFinset (w.e k))
        (enter (source w).second (visits w.e j).toFinset (w.e k))
        rfl rfl rfl rfl (prefix_vertex w (Nat.le_of_succ_le hj)) hz ha hc
        (congrArg PNat.val hd), ih (Nat.le_of_succ_le hj)]
    rfl

/-- The pure product feeding the ramp, at its prescribed initial label action. -/
def pureProduct : Run b.shape (2 ^ G.len) :=
  (chain (source w) ν (fun _ => 1) (visits w.e w.q)).relProducts pc

theorem pure_product :
    (w.run.stepsTo w.q (Nat.le_succ w.q)).relProducts pc = pureProduct w pc := by
  exact prefix_products w pc le_rfl

end
end SectionConjecture.LogBound.ReceiverPath
