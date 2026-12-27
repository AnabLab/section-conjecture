import SectionConjecture.LogBound.BoundaryCosts.Plant

/-!
# One cast for all five readings on the marked lift population

In trmark 269–273 and trcal 153–189, take one seed for each lift and
marking, before repeating that entry over its windows. Index the readings
by the request and the test. The cast also meets any prescribed eventual
condition on the issued programs. Keep all four endpoint identities for
the later comparison with the templates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Plant

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests BoundaryCosts
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks PriceBounds Schanuel.ThermalPrice
open PassiveWindows FinitePanels
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full Sampling.full Arena.Facts.holds

variable {Γ : Type} [Fintype Γ]

/-- The lift followed by its marking, in the order of
`MarkedWindows.LeafRows.index` and `TorusCharts.MarkingOrder.index`. -/
def index (Γ : Type) [Fintype Γ] (n : ℕ+) :
    Fin (Fintype.card Γ * n) ≃ Γ × Fin n :=
  finProdFinEquiv.symm.trans ((Fintype.equivFin Γ).symm.prodCongr (Equiv.refl _))

open scoped Classical in
/-- Equal multiplicities before taking any calendars. -/
theorem index_card (n : ℕ+) (x : Γ) :
    (Finset.univ.filter fun i => (index Γ n i).1 = x).card = n := by
  classical
  calc
    _ = (({x} : Finset Γ) ×ˢ (Finset.univ : Finset (Fin n))).card :=
      Finset.card_equiv (index Γ n) fun i => by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
          Finset.mem_univ, true_and, and_true]
    _ = n := by simp

variable {k ε α : ℝ} {w : Regime}
  {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {h d : ℕ} {m : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ} {X : Request h d → Test → Γ → ℝ}
  {p : Plant a.c w α Γ m}

/-- The two certificates for each entry of this exact seed array.
The reading is the same for all markings of one lift. -/
structure Readings (a : ThermalSamples.Sample k U τ T) [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)] (p : Plant a.c w α Γ m)
    (e : Request h d → Test → ℝ) (X : Request h d → Test → Γ → ℝ) (ε : ℝ) where
  inhabited : Nonempty Γ
  tolerance : 0 < ε
  sample : ∀ ν j x b, Physical.SamplingData (a := a) (p.seed ν j x b) (e ν j)
  target : ∀ ν j x b, a.c.fuel.A (p.seed ν j x b).Y'
  comparison : ∀ ν j x b, {t : Physical.CentreTest (p.seed ν j x b) ε (X ν j x) //
    t.y = target ν j x b}

namespace Readings

local notation "A" => Request h d × Test

/-- Number of markings for one request and test, still before windows. -/
def count (Γ : Type) [Fintype Γ] (m : Request h d → Test → ℕ+) (i : A) : ℕ :=
  Fintype.card Γ * m i.1 i.2

/-- All markings occur once and the projection is independent of the calendar. -/
def entry (Γ : Type) [Fintype Γ] (m : Request h d → Test → ℕ+) (i : A) :
    Fin (count Γ m i) ≃ Γ × Fin (m i.1 i.2) :=
  index Γ (m i.1 i.2)

variable [Nonempty Γ]

theorem count_pos (Γ : Type) [Fintype Γ] [Nonempty Γ] (m : Request h d → Test → ℕ+) (i : A) :
    0 < count Γ m i :=
  Nat.mul_pos Fintype.card_pos (m i.1 i.2).pos

variable (R : Readings a p e X ε)

/-- Read at the nominated scalar endpoint on the specified seed. -/
def test (ν : Request h d) (j : Test) (x : Γ) (b : Fin (m ν j)) :
    Physical.CentreTest (p.seed ν j x b) ε (X ν j x) :=
  (R.comparison ν j x b).1

omit [Fintype Γ] [Nonempty Γ] in
theorem test_y (ν : Request h d) (j : Test) (x : Γ) (b : Fin (m ν j)) :
    (R.test ν j x b).y = R.target ν j x b :=
  (R.comparison ν j x b).2

/-- The installed charts for this particular cast, with the original
seed, reference, split scalar, transported scalar and reading. The phase
array and window order may still be chosen after the cast. -/
def AtCast (r : ℕ) (b : (fest p.I p.M).Cast) (hb : b.n = r + 3) : Prop :=
  let s i (j : Fin (count Γ m i)) :=
    p.seed i.1 i.2 (entry Γ m i j).1 (entry Γ m i j).2
  let t i (j : Fin (count Γ m i)) :=
    R.test i.1 i.2 (entry Γ m i j).1 (entry Γ m i j).2
  let read i (j : Fin (count Γ m i)) :=
    R.sample i.1 i.2 (entry Γ m i j).1 (entry Γ m i j).2
  ∃ disks : ∀ i j, (s i j).Disk b,
    ∀ (v : ∀ i : A, WindowCalendar w k (e i.1 i.2)) (n : ℕ)
      (φ : ∀ i, Fin (count Γ m i) → Physical.Phases n) (N : A → ℕ)
      (order : ∀ i, Fin (N i) ≃ Fin (count Γ m i) × Fin (a.priceBoard (v i) r).board.P),
      let Q i := Seeds.grouped (fun j => (read i j).sample (v i) r b hb (φ i j))
        (disks i) (count_pos Γ m i) (N i) (order i)
      ∀ i j, ((Q i).v j).R = signal k (r + 3) ∧ Cost.Paid ((Q i).v j) α ∧
        ∃ z : Physical.Installed ((Q i).v j) r ε (X i.1 i.2 (entry Γ m i j).1),
          let u := s i j
          z.ref = JointCast.warm (fest p.I p.M) (fest p.I u.M') u.d u.d' b.n (t i j).expr ∧
          z.x = (fest p.I p.M).target u.d u.J b (u.y 0) ∧
          z.y = (fest p.I u.M').target u.d' u.J b (t i j).y ∧
          z.z = (fest p.I u.M').target u.d' u.J' b u.y'

omit [Nonempty Γ] in
/-- One cast works for every marking of every lift and all five tests.
Intersect the additional requirements before choosing the common cast. -/
theorem paid {extra : (fest p.I p.M).Cast → Prop}
    (he : ∀ᶠ b in p.I.season.L, extra b) :
    letI := R.inhabited
    ∀ᶠ r : ℕ in atTop, ∃ (b : (fest p.I p.M).Cast) (hb : b.n = r + 3),
      extra b ∧ R.AtCast r b hb :=
  let := R.inhabited
  Physical.paid_groups (a := a) (e := fun i : A => e i.1 i.2) (count_pos Γ m)
    (fun i j => p.seed i.1 i.2 (entry Γ m i j).1 (entry Γ m i j).2)
    (fun i j => R.sample i.1 i.2 (entry Γ m i j).1 (entry Γ m i j).2)
    (fun i j => X i.1 i.2 (entry Γ m i j).1)
    (fun i j => R.test i.1 i.2 (entry Γ m i j).1 (entry Γ m i j).2) R.tolerance he

end Readings
end
end SectionConjecture.LogBound.Plant
