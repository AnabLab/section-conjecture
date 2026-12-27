import SectionConjecture.LogBound.CatalogueLevels.IssuedCharts

/-!
# Prescribed expressions at the selected cast

Trcal 171–189, 449–477 and Proof-PrescribedRows §§5–8. Keep the
sample and the transported scalar, choose the reference expressions
before taking the common cast and intersect the other estimates
on the same season. No control of arbitrary representatives is used.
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
  {p₀ : Plant a.c w (Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d)) (Γ i) n}

open MeasuredFlags


variable {Y : Type} [Fintype Y]
  (R : Readings a p₀ e X (allowance σ B))
  (tests : ∀ ν j x y, {t : Physical.CentreTest (p₀.seed ν j x y) (allowance σ B) (X ν j x) //
    t.y = R.target ν j x y})

/-- Choose the expression with its original scalar endpoint and the
same distance to the full probe. -/
def usingTests : Readings a p₀ e X (allowance σ B) :=
  { R with comparison := tests }

variable {alt : Request h d → Y} {len : ℕ → ℕ → Request h d → Y → ℕ}
  (place : Reverse.Place p) (r : Reports v) (P : ℕ → Flags.Presentation) (t : ℝ)
  (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
  (price : ℕ → ℕ → Request h d → Test → ℝ)

local notation "position" => Positions (w := w) (k := k) (Γ := Γ) (n := n)
  (a := a) (u := u) (e := e)

/-- Use just the casts on which the extra estimates and the
reference calculations hold together. On success the observations
are required on the same paid book at this particular cast. -/
theorem issue_selected
    {extra : (fest p₀.I p₀.M).Cast → Prop}
    (he : ∀ᶠ b in p₀.I.season.L, extra b)
    {ok : ∀ m, position m alt (len m) → Prop}
    (hs : ∀ m, ∃ s, ok m s)
    (menus :
      ∀ᶠ m in atTop, u.success m → ∀ (s : position m alt (len m))
        (b : Charts (p₀ := p₀) (m := m)), ok m s → extra b.cast →
        Prepared (R.usingTests tests) s b →
        ∃ (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d)
          (receivers : Hubs.Lists p h d u.cloud (u.ok m)),
          PricedMenu (k := k) (i := i) (v := v) (u := u) (sel := sel)
            place r P t G x m σ B (fun ν => WindowCopies.length (s.L ν))
              (price m) (copied R s b φ) receivers) :
    ∀ᶠ m in atTop, u.success m → IssuedReplica (Γ := Γ) (i := i) (k := k)
      R place r P t G x m alt (len m) (price m) := by
  have chosen := prepare (Y := Y) (Γ := Γ) (i := i) (k := k)
    (a := a) (u := u) (R.usingTests tests) he
  filter_upwards [chosen, menus] with m ⟨b, hex, paid⟩ hm
  intro success
  obtain ⟨s, ho⟩ := hs m
  obtain ⟨φ, receivers, h⟩ := hm success s b ho hex (paid alt _ s)
  exact Prepared.issue (R.usingTests tests) s b φ (paid alt _ s)
    place r P t G x (price m) receivers h

end
end SectionConjecture.LogBound.Plant.Readings
