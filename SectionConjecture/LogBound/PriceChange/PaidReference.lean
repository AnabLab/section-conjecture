import SectionConjecture.LogBound.PriceChange.ReferenceFees

/-!
# Paid scalar paths with the original endpoint coordinates

Trcal 449–495 and pojunction 146–201. The two ordered products use
one list of plays. Restore the original coordinates without any
additional step, error, or matrix allowance.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit CAT ShiftedLattice Leakage
open PeriodBounds HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open SurfaceEnergy.JetCost RecoveryOrders Matrix
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames FlagConstruction TorusPaths
open TorusActions TorusCovariance
open ScalarSteps PriceBounds
open scoped Alphabet Topology

open TerminalBudget TerminalBudget.Schedule

variable [OriginalSpaceLaws] [Digit]
  {k : ℝ} (g : GateScale k) [g.fuel.Policy]
  {X : Type} [PeriodBounds.Alphabet X]
  {s : Shape} {N : ℕ} [NeZero N] {n : ℕ}
  {P : ℕ}

attribute [local instance] Run.fin Run.dec

/-- At a tame absolute value the two schedules in a scalar path
payment give a single action. Both retain the same stepwise allowances
and the final payments, for the original cells at the two ends. -/
theorem ScalarPathPayment.reference {ε : ℝ} {w : Fin (n + 1) → s.Code} {i : Fin (n + 1) → s.Q}
    {pc : GL s.Wire (ZMod N) →* Equiv.Perm X} {v : Fin (n + 2) → ℕ → s.Q → ℂ}
    {orders : SharedOrders k P} {μ : AbsoluteValue ℂ ℝ} {t : ℕ}
    {y : Fin (n + 2) → Dome g.fuel.C g.fuel.Bin (g.fuel.page t X)}
    (paid : ScalarPathPayment g ε w i pc v orders μ t y) (hv : Radicals.Tame N μ)
    (m : ℕ) (ht : t = m + 3) {price : ∀ j, ThermalPrice.Thermal (g.pod.W.t j)}
    (hp : ∀ᶠ j in g.pod.W.U, g.pod.W.price j = price j) (sys : GHZ.System (modify g.pod.W price))
    (b r : ∀ a j, Endpoint N (point (v a j))) :
    let act := pageAction g.fuel t pc
    let Y := (g.fuel.page t X).post
    let V := (transportModes g orders m 0).post
    let B := (transportModes g orders m n).post
    ∃ raw : Bool → Fin (n + 1) → (V ◇ Y ⇝ V ◇ Y),
      (∀ arc l, ArchDecay.Within (W := g.pod.W) (raw arc l)
        (ε / ((n + 1 : ℕ) : ℝ) * signal k m)) ∧
      (∀ arc, let G := referenceGate g orders m Y act v b r raw arc
        dist (run G (basePt B ⊠ (y (Fin.last (n + 1))).val.cell))
            (basePt B ⊠ (y 0).val.cell) ≤ ε * signal k m ∧
        ArchDecay.Within (W := g.pod.W) G (ε * signal k m)) ∧
      (∀ x : Stable (Cell g.pod.W) (B ◇ Y),
        run (referenceGate g orders m Y act v b r raw true) x =
          run (referenceGate g orders m Y act v b r raw false) x) ∧
      ∀ᶠ j in g.pod.W.thermalScale.U,
        ∃ h : ∀ l : Fin (n + 1), Admissible μ
            (vertex v b r j l.succ) (vertex v b r j l.castSucc) (i l) (w l),
        ∀ arc, Marked g orders m j Y (act j) (raw arc) arc
          (ofSteps (Calendar.width orders m j) (vertex v b r j) i w h id).2 := by
  intro act Y V B
  obtain ⟨raw, steps, cost, marked⟩ := paid m ht hp sys b r
  have both : ∀ᶠ j in g.pod.W.thermalScale.U,
      ∃ h : ∀ l : Fin (n + 1), Admissible μ
          (vertex v b r j l.succ) (vertex v b r j l.castSucc) (i l) (w l),
      ∀ arc, Marked g orders m j Y (act j) (raw arc) arc
        (ofSteps (Calendar.width orders m j) (vertex v b r j) i w h id).2 := by
    filter_upwards [marked] with j hj
    obtain ⟨h, hh⟩ := hj
    exact ⟨h, fun arc => (hh arc).1⟩
  refine ⟨raw, fun a l => (steps a l).2, ?_,
    referenceGate_run g orders m Y act v b r raw i w hv both, both⟩
  intro arc G
  refine ⟨?_, referenceGate_within g orders m Y act v b r raw arc (cost arc).2⟩
  dsimp only [G]
  rw [referenceGate_dist]
  exact (cost arc).1

end
end SectionConjecture.LogBound.PriceChange
