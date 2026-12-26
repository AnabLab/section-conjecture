import SectionConjecture.LogBound.BoundaryCosts.PaidMarkings
import SectionConjecture.LogBound.CatalogueLevels.PhysicalReplica
import SectionConjecture.LogBound.RecoveredTables.FixedLengths

/-!
# A paid physical replica from one cast of the planted array

Trmark 269–273, trcal 153–189 and Proof-PrescribedRows §§7–9.
The board and the issued programmes use replica m. The chart scale
is read on the cast at m + 3. Use one unpadded alternative per request,
retaining the given order on its markings and windows.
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

section Book

variable {Γ : Type} [Fintype Γ] {k ε α : ℝ}
  {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {X : Request h d → Test → Γ → ℝ} {p : Plant a.c w α Γ n}
  (R : Readings a p e X ε)

/-- The ordinary order when the issued count is the product of the
number of lifts, the marking degree and the physical window count. -/
def physicalOrder (Γ : Type) [Fintype Γ] (n : Request h d → Test → ℕ+) (c : A)
    {N P : ℕ} (eq : N = Fintype.card Γ * (n c.1 c.2 : ℕ) * P) :
    Fin N ≃ Fin (count Γ n c) × Fin P :=
  (finCongr eq).trans finProdFinEquiv.symm

/-- The actual unpadded groups. Both the length of the selected
alternative and the number of angular coordinates are explicit. -/
def physicalBook {m D : ℕ} (b : (fest p.I p.M).Cast) (hb : b.n = m + 3)
    (disks : ∀ i (j : Fin (count Γ n i)),
      (p.seed i.1 i.2 (entry Γ n i j).1 (entry Γ n i j).2).Disk b)
    (V : ∀ i : A, WindowCalendar w k (e i.1 i.2))
    (φ : ∀ i, Fin (count Γ n i) → Physical.Phases D) (N : Request h d → ℕ)
    (order : ∀ i : A, Fin (N i.1) ≃ Fin (count Γ n i) × Fin (a.priceBoard (V i) m).board.P) :
    A → Grouped w k D :=
  let := R.inhabited
  fun i => Seeds.grouped (fun j =>
    (R.sample i.1 i.2 (entry Γ n i j).1 (entry Γ n i j).2).sample (V i) m b hb (φ i j))
    (disks i) (count_pos Γ n i) (N i.1) (order i)

end Book

open Volume SectionConjecture.LogBound.Sampling Planning RowLaws Hubs RecoveredTables JointInputs

variable {Bm : Model} {q N i p : ℕ} [Fact p.Prime] {v : RowLaws.Batch Bm h N q}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome}
  {Γ : ℕ → Type} [Fintype (Γ i)] {k : ℕ → ℕ} {σ B : ℝ}
  {X : Request h d → Test → Γ i → ℝ}

variable {T : ∀ l, Thermal (VolumeComparison.tick (sel (u.index l)))}
  {a : ThermalSamples.Sample (((k i) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {p₀ : Plant a.c w (Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d)) (Γ i) n}

/-- At a successful replica choose the original lengths, calendars
and chart order. One alternative is used for all tests of a request.
Supply the receiver comparisons on these charts at any cast satisfying
the extra conditions. The order carries the same cardinality as the
physical windows, before copying the five tests together. -/
def Compare (R : Readings a p₀ e X (allowance σ B))
    (place : Reverse.Place p) (r : Reports v) (P : ℕ → Flags.Presentation) (t : ℝ)
    {Y : ℕ → Type} [∀ m, Fintype (Y m)] (len : ℕ → ∀ m, Request h d → Y m → ℕ)
    (extra : (fest p₀.I p₀.M).Cast → Prop) : Prop :=
    (∀ᶠ b in p₀.I.season.L, extra b) ∧
    ∀ᶠ m in atTop, u.success m →
      ∃ (L : Request h d → Y m → ℕ) (alt : Request h d → Y m)
        (V : ∀ c : A, WindowCalendar w (((k i) ^ 2 : ℕ) : ℝ) (e c.1 c.2))
        (order : ∀ c : A, Fin (L c.1 (alt c.1)) ≃
          Fin (count (Γ i) n c) × Fin (a.priceBoard (V c) m).board.P),
      (∀ ν y, 0 < L ν y) ∧ (∀ᶠ l in u.cloud, len (sel (u.index l)) m = L) ∧
      ∀ (b : (fest p₀.I p₀.M).Cast) (hb : b.n = m + 3), extra b →
      ∀ disks : ∀ c (j : Fin (count (Γ i) n c)),
          (p₀.seed c.1 c.2 (entry (Γ i) n c j).1 (entry (Γ i) n c j).2).Disk b,
        ∃ φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d,
        let Q := R.physicalBook b hb disks V φ (fun ν => L ν (alt ν)) order
        (∀ c j, ((Q c).v j).R = signal (((k i) ^ 2 : ℕ) : ℝ) (m + 3) ∧
          let x := entry (Γ i) n c j
          let s := p₀.seed c.1 c.2 x.1 x.2
          let test := R.test c.1 c.2 x.1 x.2
          ∃ z : Physical.Installed ((Q c).v j) m (allowance σ B) (X c.1 c.2 x.1),
            z.ref = JointCast.warm (fest p₀.I p₀.M) (fest p₀.I s.M') s.d s.d' b.n test.expr ∧
            z.x = (fest p₀.I p₀.M).target s.d s.J b (s.y 0) ∧
            z.y = (fest p₀.I s.M').target s.d' s.J b (R.target c.1 c.2 x.1 x.2) ∧
            z.z = (fest p₀.I s.M').target s.d' s.J' b s.y') →
        ∃ receivers : Lists p h d u.cloud (u.ok m),
          ∀ j, (∀ c, Flags.rms ((Q c).read (angle v.stage.setup sel u j)) < (allowance σ B) / 4 / 2) →
          (∀ᶠ l in u.cloud, u.ok m l j) →
          let _ := place.valuation
          ∃ M : Menu r sel u d m j σ,
            (∀ ν f, M.Rp ν f = signal ((k i : ℝ) ^ 2) m) ∧
            (∀ᶠ l in u.cloud, u.ok m l j → ∀ ν,
              M.length l ν = WindowCopies.length (len (sel (u.index l)) m ν)) ∧
            ∀ c : M.Cell, ∀ v₀, receivers.Chosen j v₀ → ∀ ν,
              PhysicalTests (r := r) (Γ := Γ) (i := i) P k t X B receivers v₀ ν (c.pair ν) Q

/-- Supply the original lengths on the cloud, the selected alternative
and its board order. For this exact book it remains to choose the
receivers and check the physical tests. The payment, endpoint identities,
copy counts and the lengths on all issued cells follow here. -/
theorem eventually_physical (R : Readings a p₀ e X (allowance σ B))
    (place : Reverse.Place p) (r : Reports v) (P : ℕ → Flags.Presentation) (t : ℝ)
    {Y : ℕ → Type} [∀ m, Fintype (Y m)] (len : ℕ → ∀ m, Request h d → Y m → ℕ)
    {extra : (fest p₀.I p₀.M).Cast → Prop}
    (step : Compare R place r P t len extra) :
    ∀ᶠ m in atTop, u.success m → PhysicalReplica (Γ := Γ) place r sel u m P k t i X σ B w := by
  let := R.inhabited
  obtain ⟨he, step⟩ := step
  filter_upwards [R.paid he, step] with m hm hs hsuccess
  obtain ⟨b, hb, hex, disks, installed⟩ := hm
  obtain ⟨L, alt, V, order, hp, hL, compare⟩ := hs hsuccess
  obtain ⟨φ, tests⟩ := compare b hb hex disks
  let Q := R.physicalBook b hb disks V φ (fun ν => L ν (alt ν)) order
  have hi := installed V v.stage.B.d φ (fun c => L c.1 (alt c.1)) order
  refine ⟨Q, fun c j => (hi c j).2.1, fun ν => WindowCopies.length (L ν),
    fun ν _ => ⟨WindowCopies.common (hp ν) (alt ν)⟩, ?_⟩
  obtain ⟨receivers, hr⟩ := tests (by
    intro c j
    obtain ⟨hscale, _, z, href, hx, hy, hz⟩ := hi c j
    refine ⟨hscale, z, href, hx, ?_, hz⟩
    rw [← R.test_y c.1 c.2 (entry (Γ i) n c j).1 (entry (Γ i) n c j).2]
    exact hy)
  refine ⟨receivers, ?_⟩
  intro j hj hok
  let _ := place.valuation
  obtain ⟨M, hM, hlen, htest⟩ := hr j hj hok
  refine ⟨M, hM, fun c => ⟨fun ν => ?_, htest c⟩⟩
  exact (congrFun (c.fixed_length (len := fun l => len (sel (u.index l)) m) hL hlen) ν).symm

/-- A single comparison package on the issued readings. The seed
array and its tests are chosen together for this sample. Any extra
condition on the cast stays local to those two programs. -/
def Supplied (a : ThermalSamples.Sample (((k i) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) T)
    (place : Reverse.Place p) (r : Reports v) (P : ℕ → Flags.Presentation) (t : ℝ)
    (X : Request h d → Test → Γ i → ℝ) (σ B : ℝ) (w : Regime) : Prop :=
    letI := a.c.fuel.regular
    letI := a.laws
    ∃ (n : Request h d → Test → ℕ+) (e : Request h d → Test → ℝ)
      (p₀ : Plant a.c w (Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d)) (Γ i) n)
      (R : Readings a p₀ e X (allowance σ B))
      (Y : ℕ → Type) (fy : ∀ m, Fintype (Y m))
      (len : ℕ → ∀ m, Request h d → Y m → ℕ)
      (extra : (fest p₀.I p₀.M).Cast → Prop),
      letI := fy
      Compare (i := i) (Γ := Γ) (k := k) (σ := σ) (B := B) R place r P t len extra

/-- The replica tail starts after the seed array. -/
theorem supplied_physical
    (a : ThermalSamples.Sample (((k i) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) T)
    (place : Reverse.Place p) (r : Reports v)
    (P : ℕ → Flags.Presentation) (t : ℝ)
    (hr : Supplied (i := i) (Γ := Γ) (k := k) a place r P t X σ B w) :
    ∀ᶠ m in atTop, u.success m → PhysicalReplica (Γ := Γ) place r sel u m P k t i X σ B w := by
  let := a.c.fuel.regular
  let := a.laws
  obtain ⟨n, e, p₀, R, Y, fy, len, extra, h⟩ := hr
  exact eventually_physical R place r P t len h

end
end SectionConjecture.LogBound.Plant.Readings
