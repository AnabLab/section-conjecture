import SectionConjecture.LogBound.CatalogueLevels.IssuedCharts
import SectionConjecture.LogBound.MarkedWindows.Order

/-!
# Read the actual receiver order on the issued slots

Trmark 269–273 and trchoice 371–425. With one issued alternative
per request the positive window count is common to all five tests.
Read the marking and the window after the inverse position change
at H, with the other four positions left fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Plant.Readings

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Schanuel.ThermalPrice Construction JointPlan Flags BoundaryCosts
open ProductDisks PriceBounds PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds

variable {h d : ℕ} {w : Regime} {n : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ}

local notation "A" => Request h d × Test

open Volume SectionConjecture.LogBound.Sampling Planning RowLaws Hubs RecoveredTables JointInputs

variable {Bm : Model} {q N i p : ℕ} [Fact p.Prime] {v : RowLaws.Batch Bm h N q}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {k : ℕ → ℕ} {σ B : ℝ}
  {X : Request h d → Test → Γ i → ℝ}
  {T : ∀ l, Thermal (VolumeComparison.tick ((sel ∘ u.index) l))}
  {a : ThermalSamples.Sample (((k i) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) T}
  [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]

open MeasuredFlags

variable {m : ℕ} {Y : Type} [Fintype Y]
  (alt : Request h d → Y) (len : ℕ → Request h d → Y → ℕ)

variable {alt len}
  (s : Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u) (e := e) m alt len)

omit [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)] [Fintype Y] in
/-- The conjugate of a single matching works at each test for both
coordinates in the product, including the window ordinal. -/
theorem Positions.receiver_order (ν : Request h d)
    {M P : ℕ} (hm : 0 < M)
    (marks : ∀ j, M = count (Γ i) n (ν, j))
    (window : P = (a.priceBoard (s.V (ν, .F)) m).board.P)
    (ρ : Equiv.Perm (Fin (s.L ν (alt ν)))) :
    ∃ (length : s.L ν (alt ν) = M * P)
      (wide : ∀ j, (a.priceBoard (s.V (ν, j)) m).board.P = P)
      (e : Equiv.Perm (Fin (M * P))),
      (∀ l, e (Fin.cast length l) = Fin.cast length (ρ l)) ∧
      ∀ j l,
        let z := MarkedWindows.order finProdFinEquiv.symm e j (Fin.cast length l)
        let x := s.order (ν, j) (FlagReceivers.slot ρ j l)
        finCongr (marks j) z.1 = x.1 ∧ z.2 = finCongr (wide j) x.2 := by
  have length : s.L ν (alt ν) = M * P := by
    rw [marks .F, window]
    exact s.size (ν, .F)
  have wide (j : Test) : (a.priceBoard (s.V (ν, j)) m).board.P = P := by
    apply Nat.mul_left_cancel hm
    rw [← length, s.size (ν, j), ← marks j]
  let c := finCongr length
  let e := c.symm.trans (ρ.trans c)
  have pos (j : Test) (l : Fin (s.L ν (alt ν))) :
      FlagReceivers.slot e j (c l) = c (FlagReceivers.slot ρ j l) := by
    by_cases h : j = .H <;> simp [FlagReceivers.slot, h, e]
  refine ⟨length, wide, e, fun l => ?_, fun j l => ?_⟩
  · change e (c l) = c (ρ l)
    simp [e]
  · let v := FlagReceivers.slot ρ j l
    change finCongr (marks j) (finProdFinEquiv.symm (FlagReceivers.slot e j (c l))).1 =
        (s.order (ν, j) v).1 ∧
      (finProdFinEquiv.symm (FlagReceivers.slot e j (c l))).2 =
        finCongr (wide j) (s.order (ν, j) v).2
    rw [pos]
    constructor
    · apply Fin.ext
      change v.val / P = v.val / (a.priceBoard (s.V (ν, j)) m).board.P
      rw [wide]
    · apply Fin.ext
      change v.val % P = v.val % (a.priceBoard (s.V (ν, j)) m).board.P
      rw [wide]

end
end SectionConjecture.LogBound.Plant.Readings
