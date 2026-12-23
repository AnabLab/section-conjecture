import SectionConjecture.LogBound.GridInputs.Walk

/-!
# The three remaining steps in the thermal grid

[A, §§G.6–8], Theorem G.9 and Corollary G.11, with the
bottom row of [S, §9.5]. All bounds are chosen before the
arithmetic schedule, its ultrafilter, and the interior cut.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric Vec
open Flags RetainedTests

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds
local instance : Vec.Meter := Vec.Meter.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

/-- The sliced path through the two original activations. This
specializes the conclusion of [A, §G.6] to the canonical gauge. -/
def Paths : Prop :=
  ∃ b : Bond, ∃ c : ℝ, 0 ≤ c ∧
    ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
      a.TracedActivation Z.K CuspComparison.bound →
      (∃ R : LevelThreeModel, a.Theta Z.K R.p) →
      ∀ t : Therm, 0 < t.width → 0 < t.l → t.u < 1 →
        ∃ x, Grid.Path Vec.gauge Z.K (a.N t) (a.P t) b c x

/-- Extension by the meet and join comparators, through the core
of Theorem G.9. The pointwise estimates include the bottom row. -/
def Extension : Prop :=
  ∀ (r : Grid.GridRateBounds) (N : ℕ), 1 ≤ N →
    ∀ (b : Bond) (c : ℝ), 0 ≤ c → ∃ v : Grid.Rates,
    ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
      ∀ (t : Therm), 0 < t.width → 0 < t.l → t.u < 1 →
      Grid.Across Vec.gauge Z.B t r → Grid.Conserves Z.B Vec.gauge Z.K →
      Grid.Center (Z.B.MC t) (a.RC t) (a.P t) (a.N t) →
      ∀ x, Grid.Path Vec.gauge Z.K (a.N t) (a.P t) b c x →
      ∃ W : Square Z.B t, a.Mark W ∧ Grid.Core Vec.gauge Z.K N v.speed W ∧
        Grid.All Z.K N v.speed v.bond W ∧ Grid.Clear Vec.gauge N W v.bound

/-- The two length profiles and the resolution on the full
interval in Corollary G.11. -/
structure Resolved (Z : ThermalSequence ℕ) (N : ℕ) {t : Therm}
    (W : Square Z.B t) : Prop where
  zero ⦃i⦄ : Grid.In N i → i.1 + i.2 = 0 → (W.node i).Profile 0
  two ⦃i⦄ : Grid.In N i → i.1 + i.2 = 2 → (W.node i).Profile (-1)
  whole ⦃J l u⦄ : Z.B.Box J l u → l ≤ -Grid.radius N → Grid.radius N ≤ u →
    (W.node (-(N : ℤ), -(N : ℤ))).Resolved (W.node (N, N)) J

/-- Resolution of a marked grid using the rank-two transport
from [A, Lemma G.10]. -/
def Resolution : Prop :=
  ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
    Grid.RankTwo Z.B Vec.gauge Z.K →
    ∀ (t : Therm), 0 < t.width → 0 < t.l → t.u < 1 →
    Grid.Center (Z.B.MC t) (a.RC t) (a.P t) (a.N t) →
    ∀ (N : ℕ) (s : ℕ → ℝ) (W : Square Z.B t),
    a.Mark W → Grid.Core Vec.gauge Z.K N s W → Resolved Z N W

/-- A single system of rates, and one square marked for every
activated seed, at all interior cuts of a batch. The square can
depend on the cut. -/
def Supply : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ v : Grid.Rates,
    ∀ (Z : ThermalSequence ℕ) (t : Therm), 0 < t.width → 0 < t.l → t.u < 1 →
      ∃ W : Square Z.B t, Grid.HodgeGridData Vec.gauge Z.K N v.speed W ∧
        Grid.All Z.K N v.speed v.bond W ∧ Grid.Clear Vec.gauge N W v.bound ∧
        ∀ a : Activation Z.B, a.ActivatedSeed Z.K → a.Mark W

/-- Assemble the full thermal input to §23.8. The theta test and
the path refer to the same activation. Only after the square has
been constructed do we vary the activation in the marking. -/
theorem supply (path : Paths) (build : Extension) (resolve : Resolution) : Supply := by
  intro N hn
  obtain ⟨r, hr⟩ := rates.across 1
  obtain ⟨b, c, hc, hp⟩ := path
  obtain ⟨v, hv⟩ := build r N hn b c hc
  refine ⟨v, ?_⟩
  intro Z t hw hl hu
  let _ : ∀ i, (Z.B.arena i).Spry := fun i => inferInstanceAs (Z.fuel i).A.Spry
  obtain ⟨a, ha⟩ := SeedGrid.actual Z
  have seed := SeedGrid.projection Z ha
  have traced := Clipping.traced seed
  have center := (traced.diamond t hw).center
  obtain ⟨R⟩ := modular
  obtain ⟨x, hx⟩ := hp Z a ha traced ⟨R, heat.theta Z seed R⟩ t hw hl hu
  have hcons := conserved.conserves Vec.Meter.canonical Z.B Z.trace
  have across : Grid.Across Vec.gauge Z.B t r :=
    hr Z.B Vec.Meter.canonical (by unfold Therm.width; linarith)
  obtain ⟨W, mark, core, all, clear⟩ := hv Z a ha t hw hl hu across hcons center x hx
  have h := resolve Z a ha (rank Z Vec.Meter.canonical) t hw hl hu center N v.speed W mark core
  have built : Grid.Built Vec.gauge Z.K N v.speed W :=
    ⟨core, h.zero, h.two, h.whole, fun _ _ _ _ p q z hz => transport Z.trace core hcons p q z hz⟩
  exact ⟨W, ⟨built, fun j hj hj' => ⟨v.bound, .of_forall (clear j hj hj')⟩⟩,
    all, clear, fun a' ha' => (SeedGrid.mark seed ha' hw W).mp mark⟩

/-- The interior interval of [A, lines 12229–12259], also
`Therm.front` in the pinned Schwarz comparison. -/
def cap : Therm := ⟨1 / 4, 3 / 4, by norm_num⟩

/-- Macroscopic width used with the calibrated distances. -/
theorem width : cap.width = 1 / 2 := by norm_num [cap, Therm.width]

variable {w : Survey} {r : w.Schedule} {N : ℕ} {v : Grid.Rates}

/-- Fixing the actual thermal data before choosing any activation. -/
structure Input (r : w.Schedule) where
  Z : ThermalSequence ℕ
  free : Z.U.toFilter ≤ atTop
  height (i) : Z.K.height i = ((r.scale i ^ 2 : ℕ) : ℝ)

/-- A marked square and its estimates on the fixed schedule. -/
structure Layer (q : Input r) (N : ℕ) (v : Grid.Rates) where
  W : Square q.Z.B cap
  data : Grid.HodgeGridData Vec.gauge q.Z.K N v.speed W
  all : Grid.All q.Z.K N v.speed v.bond W
  clear : Grid.Clear Vec.gauge N W v.bound
  marks (a : Activation q.Z.B) : a.ActivatedSeed q.Z.K → a.Mark W

/-- The representatives and their height function pass unchanged
to the estimates of Proposition A.1. -/
def Layer.frame {q : Input r} (g : Layer q N v) : ScheduleFields.Frame r N where
  Z := q.Z
  free := q.free
  height := q.height
  t := cap
  W := g.W
  speed := v.speed
  bond := v.bond
  core := g.data.toBuilt.toCore
  all := g.all

/-- The same rates for both lists, for any admissible inputs at
the schedule's arithmetic scales. -/
theorem layers (h : Supply) (hn : 1 ≤ N) :
    ∃ u : Grid.Rates, ∀ {w : Survey} {r : w.Schedule} (q : Input r), Nonempty (Layer q N u) := by
  obtain ⟨u, hu⟩ := h N hn
  refine ⟨u, ?_⟩
  intro w r q
  obtain ⟨W, hd, ha, hc, hm⟩ := hu q.Z cap (by rw [width]; norm_num)
    (by norm_num [cap]) (by norm_num [cap])
  exact ⟨⟨W, hd, ha, hc, hm⟩⟩

end
end SectionConjecture.LogBound.GridInputs
