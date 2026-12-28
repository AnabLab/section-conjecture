import SectionConjecture.LogBound.CatalogueLevels.IssuedBook
import SectionConjecture.LogBound.CatalogueLevels.PhysicalOrders

/-!
# Paying the charts before any receiver or angle is chosen

Trchoice 348–405 and trsync 100–164. Use the product order on each
unpadded alternative and one cast for the whole array. Keep all four
endpoint identities on the original charts when passing to the copies.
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

variable (R : Readings a p₀ e X (allowance σ B)) (m : ℕ) {Y : Type} [Fintype Y]
  (alt : Request h d → Y) (len : ℕ → Request h d → Y → ℕ)

/-- The stable lengths of all alternatives and the factorization
at the chosen alternative. These do not use a successful cell. -/
structure Positions where
  L : Request h d → Y → ℕ
  positive : ∀ ν y, 0 < L ν y
  stable : ∀ᶠ l in u.cloud, len (sel (u.index l)) = L
  V : ∀ c : A, WindowCalendar w (((k i) ^ 2 : ℕ) : ℝ) (e c.1 c.2)
  size : ∀ c : A, L c.1 (alt c.1) = count (Γ i) n c * (a.priceBoard (V c) m).board.P

variable {m alt len}
  (s : Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u) (e := e) m alt len)

/-- Use the ordinary order of the raw positions, also on the arc. -/
def Positions.order (c : A) :=
  physicalOrder (Γ i) n c (s.size c)

/-- One chart for each unpadded marking, at a single common cast.
The disks are data, so retain the exact choices made by the estimate. -/
structure Charts where
  cast : (fest p₀.I p₀.M).Cast
  height : cast.n = m + 3
  disks : ∀ c (j : Fin (count (Γ i) n c)),
    (p₀.seed c.1 c.2 (entry (Γ i) n c j).1 (entry (Γ i) n c j).2).Disk cast

variable (b : Charts (p₀ := p₀) (m := m))
  (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d)

/-- The groups on the original markings, with the fixed product order. -/
def groups :=
  R.physicalBook b.cast b.height b.disks s.V φ (fun ν => s.L ν (alt ν)) s.order

/-- The groups after copying to the actual common length. -/
def copied (c : A) :=
  (groups R s b φ c).pad (WindowCopies.common (s.positive c.1) (alt c.1))

/-- All endpoint identities before copying. Both the phase assignment
and the receiver choice can still be made after this step. -/
def Prepared : Prop :=
  ∀ φ c j,
    let Q := groups R s b φ c
    let x := entry (Γ i) n c j
    let seed := p₀.seed c.1 c.2 x.1 x.2
    let test := R.test c.1 c.2 x.1 x.2
    (Q.v j).R = signal (((k i) ^ 2 : ℕ) : ℝ) (m + 3) ∧
      BoundaryCosts.Cost.Paid (Q.v j)
        (Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d)) ∧
      ∃ z : Physical.Installed (Q.v j) m (allowance σ B) (X c.1 c.2 x.1),
        z.ref = JointCast.warm (fest p₀.I p₀.M) (fest p₀.I seed.M')
          seed.d seed.d' b.cast.n test.expr ∧
        z.x = (fest p₀.I p₀.M).target seed.d seed.J b.cast (seed.y 0) ∧
        z.y = (fest p₀.I seed.M').target seed.d' seed.J b.cast (R.target c.1 c.2 x.1 x.2) ∧
        z.z = (fest p₀.I seed.M').target seed.d' seed.J' b.cast seed.y'

omit [Fintype Y] in
/-- The cast is common even to different alternatives and order data,
provided they use this array of seeds. -/
theorem prepare {extra : (fest p₀.I p₀.M).Cast → Prop}
    (he : ∀ᶠ b in p₀.I.season.L, extra b) :
    ∀ᶠ m in atTop, ∃ b : Charts (p₀ := p₀) (m := m), extra b.cast ∧
      ∀ (alt : Request h d → Y) (len : ℕ → Request h d → Y → ℕ)
        (s : Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u) (e := e) m alt len),
        Prepared R s b := by
  let := R.inhabited
  filter_upwards [R.paid he] with m ⟨b, hb, hex, disks, installed⟩
  refine ⟨⟨b, hb, disks⟩, hex, ?_⟩
  intro alt len s φ c j
  obtain ⟨hs, hp, z, href, hx, hy, hz⟩ :=
    installed s.V v.stage.B.d φ (fun c => s.L c.1 (alt c.1)) s.order c j
  refine ⟨hs, hp, z, href, hx, ?_, hz⟩
  rw [← R.test_y c.1 c.2 (entry (Γ i) n c j).1 (entry (Γ i) n c j).2]
  exact hy

/-- The phase test suffices on the paid copies of this very book. -/
theorem Prepared.issue (paid : Prepared R s b)
    (place : Reverse.Place p) (r : Reports v) (P : ℕ → Flags.Presentation) (t : ℝ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
    (price : ℕ → Request h d → Test → ℝ)
    (receivers : Hubs.Lists p h d u.cloud (u.ok m))
    (tests : PricedMenu (i := i) (k := k) place r P t G x m σ B
      (fun ν => WindowCopies.length (s.L ν)) price (copied R s b φ) receivers) :
    IssuedReplica (i := i) (k := k) R place r P t G x m alt len price := by
  let := R.inhabited
  refine ⟨s.L, s.positive, s.stable, s.V, s.order, ?_, b.cast, b.height, b.disks,
    φ, ?_, receivers, tests⟩
  · exact fun ν j l => physicalOrder_lift (Γ i) n (s.size (ν, j)) (s.size (ν, .F)) l
  · exact fun c => (groups R s b φ c).paid_pad _ fun j => (paid φ c j).2.1

/-- Forget only the copy coordinate, recovering the original lift
and marking of a padded chart. -/
def copiedSlot (c : A) (j : Fin (copied R s b φ c).m) :
    Γ i × Fin (n c.1 c.2) :=
  entry (Γ i) n c ((groups R s b φ c).original
    (WindowCopies.common (s.positive c.1) (alt c.1)) j)

/-- Project the actual padded order all the way to the issued slot.
No assumption about the order chosen by WindowCopies.common is used. -/
theorem copiedSlot_order (c : A) (l : Fin (WindowCopies.length (s.L c.1))) :
    copiedSlot R s b φ c ((copied R s b φ c).order l).1 =
      entry (Γ i) n c
        (s.order c ((WindowCopies.common (s.positive c.1) (alt c.1)).index l)).1 := by
  let copy := WindowCopies.common (s.positive c.1) (alt c.1)
  apply congrArg (entry (Γ i) n c)
  exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply
    ((copy.order l).2, (s.order c (copy.index l)).1))

/-- The same lift at every common position after copying, and also
on the arc before its receiver permutation. -/
theorem copiedSlot_lift (ν : Request h d) (j : Test) (l : Fin (WindowCopies.length (s.L ν))) :
    (copiedSlot R s b φ (ν, j) ((copied R s b φ (ν, j)).order l).1).1 =
      (copiedSlot R s b φ (ν, .F) ((copied R s b φ (ν, .F)).order l).1).1 := by
  let := R.inhabited
  rw [copiedSlot_order, copiedSlot_order]
  exact physicalOrder_lift (Γ i) n (s.size (ν, j)) (s.size (ν, .F)) _

/-- Copying multiplies every lift's marking count by the very same
factor, even on the lifts discarded by the later rank comparison. -/
theorem copiedSlot_count (c : A) (x : Γ i) :
    (Finset.univ.filter fun j => (copiedSlot R s b φ c j).1 = x).card =
      (WindowCopies.common (s.positive c.1) (alt c.1)).count * (n c.1 c.2 : ℕ) := by
  let copy := WindowCopies.common (s.positive c.1) (alt c.1)
  exact ((groups R s b φ c).card_original copy (fun j => (entry (Γ i) n c j).1) x).trans
    (congrArg (copy.count * ·) (Plant.index_card (n c.1 c.2) x))

/-- On every paid copy the comparison is with the actual reading of
the original lift. This applies to the full population before taking
a good set or a private angle. -/
theorem Prepared.on_copy (paid : Prepared R s b) (c : A) (j : Fin (copied R s b φ c).m) :
    let x := copiedSlot R s b φ c j
    let seed := p₀.seed c.1 c.2 x.1 x.2
    let test := R.test c.1 c.2 x.1 x.2
    let chart := (copied R s b φ c).v j
    chart.R = signal (((k i) ^ 2 : ℕ) : ℝ) (m + 3) ∧
      BoundaryCosts.Cost.Paid chart
        (Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d)) ∧
      ∃ z : Physical.Installed chart m (allowance σ B) (X c.1 c.2 x.1),
        z.ref = JointCast.warm (fest p₀.I p₀.M) (fest p₀.I seed.M')
          seed.d seed.d' b.cast.n test.expr ∧
        z.x = (fest p₀.I p₀.M).target seed.d seed.J b.cast (seed.y 0) ∧
        z.y = (fest p₀.I seed.M').target seed.d' seed.J b.cast (R.target c.1 c.2 x.1 x.2) ∧
        z.z = (fest p₀.I seed.M').target seed.d' seed.J' b.cast seed.y' :=
  paid φ c ((groups R s b φ c).original (WindowCopies.common (s.positive c.1) (alt c.1)) j)

omit [Fintype Y] in
/-- Pay for the common cast on a prescribed family of positions,
retaining the identification of the calendar. -/
theorem prepare_series {len : ℕ → ℕ → Request h d → Y → ℕ}
    {ok : ∀ m, Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u)
      (e := e) m alt (len m) → Prop}
    (hs : ∀ m, ∃ s, ok m s) :
    ∀ᶠ m in atTop, ∃ (s : Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u)
        (e := e) m alt (len m)) (b : Charts (p₀ := p₀) (m := m)),
      ok m s ∧ Prepared R s b := by
  have paid := prepare (Y := Y) (Γ := Γ) (i := i) (k := k)
    (a := a) (u := u) (extra := fun _ => True) R (Eventually.of_forall fun _ => trivial)
  filter_upwards [paid] with m ⟨b, _, hb⟩
  obtain ⟨s, h⟩ := hs m
  exact ⟨s, b, h, hb alt _ s⟩


section Phase

variable {length : ℕ → ℕ → Request h d → Y → ℕ}
  (ok : ∀ m, Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u)
    (e := e) m alt (length m) → Prop)
  (place : Reverse.Place p) (r : Reports v) (P : ℕ → Flags.Presentation) (t : ℝ)
  (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
  (price : ℕ → ℕ → Request h d → Test → ℝ)

/-- It suffices to supply the receiver comparison for the paid
books with the given calendar identification. -/
def PhaseTest : Prop :=
  ∀ᶠ m in atTop, u.success m → ∀ (s : Positions (w := w) (k := k) (Γ := Γ) (n := n)
      (a := a) (u := u) (e := e) m alt (length m))
      (b : Charts (p₀ := p₀) (m := m)), ok m s → Prepared R s b →
    ∃ (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d)
      (receivers : Hubs.Lists p h d u.cloud (u.ok m)),
      PricedMenu (k := k) (i := i) (v := v) (u := u) (sel := sel)
        place r P t G x m σ B (fun ν => WindowCopies.length (s.L ν))
          (price m) (copied R s b φ) receivers

/-- Use the specified books on a tail of successes at this height. -/
theorem PhaseTest.replicas
    (tests : PhaseTest R ok place r P t G x price)
    (paid : ∀ᶠ m in atTop, ∃ (s : Positions (w := w) (k := k) (Γ := Γ) (n := n)
        (a := a) (u := u) (e := e) m alt (length m)) (b : Charts (p₀ := p₀) (m := m)),
      ok m s ∧ Prepared R s b) :
    ∀ᶠ m in atTop, u.success m → IssuedReplica (Γ := Γ) (i := i) (k := k)
      R place r P t G x m alt (length m) (price m) := by
  filter_upwards [paid, tests] with m ⟨s, b, hv, hp⟩ hm
  intro hs
  obtain ⟨φ, receivers, test⟩ := hm hs s b hv hp
  exact Prepared.issue R s b φ hp place r P t G x (price m) receivers test

end Phase

end
end SectionConjecture.LogBound.Plant.Readings
