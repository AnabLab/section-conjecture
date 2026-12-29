import SectionConjecture.LogBound.MovingGates.AllMarkings
import SectionConjecture.LogBound.TorusLevels.UniformFares
import SectionConjecture.LogBound.TorusLevels.FareModes

/-!
# Finite choices of prices before the replica

Trchoice 34–60 and 89–97. A moving table contains the markings of a finite
alphabet. All walks up to the prescribed length, with all changes of marking
at every occurrence, are included. The stationary table uses the Tate marks
with the label permutations erased. Neither table involves a field of storage,
a degree, a representation on labels, a shear or a bank.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MarkedCharts MovingGates FullRows TateSeeds
open TraceCharts PriceRows RowLaws Scales PriceBounds Filter
open scoped Classical

variable {Z : Type} [Fintype Z]

/-- Algebraic data at one lift and block. The alphabet consists of the
vertices with all their possible changes of frame. -/
structure MovingTable (Z : Type) [Fintype Z] where
  S : Bottom
  M : MarkedChart S
  W : Coords S
  V : Type
  [finite : Finite V]
  γ : V → M.F.A →+* Puiseux W.Var qbar
  w : Ink W.Var
  lit : ∀ v, Lights (M := M) w (rootOrders M W) none (fun _ : Fin 1 => γ v)
  s : Subst W.Var Z qbar
  e : Z → ℕ+
  w' : Ink Z
  fits : s.Fits (rootOrders M W) e none w w'
  T : Option Nat.Primes → Finset Z
  zero : ∀ v : Emb qbar, ∀ j ∈ T v.base, w'.h v j = 0
  kept : ∀ p, s.ι none ∉ T p

attribute [instance] MovingTable.finite

namespace MovingTable

variable (a : MovingTable Z) {l : ℕ} (u : Fin (l + 1) → a.V) (r : ℕ)

theorem lights : Lights (M := a.M) a.w (rootOrders a.M a.W) none (fun i => a.γ (u i)) :=
  fun i => a.lit (u i) 0

local notation "choice₀" => CuspFare.moving_uniform (a.lights u) a.fits r a.T a.zero a.kept

/-- One price for every later realization of this walk. -/
def price : CuspFare Z := (choice₀).choose

theorem zeros : (a.price u r).zeros = a.T := (choice₀).choose_spec.1
theorem ink : (a.price u r).ink = a.w' := (choice₀).choose_spec.2.1

theorem stored {L : Type} [Fintype L] [DecidableEq L] (ρ : a.M.G → Equiv.Perm L)
    (sh : Fin (l + 1) → Equiv.Perm L) (d : ℕ)
    {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
    (hγ : ∀ i y j, (a.γ (u i) y).coeff j ∈ Set.range φ)
    (hU : ∀ j ∈ a.s.moved, ∀ t, (a.s.U j).coeff t ∈ Set.range φ) :
    Stored φ ((a.price u r).budget φ a.e (a.s.ι none) l r d)
      (gate (M := a.M) HahnSeries.C ρ d (r * d) sh fun i =>
        substMarking a.s (a.γ (u i)) ((a.lights u i).2.rooted a.s a.fits.kept)) :=
  (choice₀).choose_spec.2.2 ρ sh d φ hγ hU

end MovingTable

/-- Reference chart and fitted route of one Tate seed, before markings,
label permutations or degree. -/
structure SeedBase where
  S : Bottom
  M : MarkedChart S
  W : Coords S
  route : Route S Unit
  fit : route.Fit M

/-- The actual markings survive removal of the shear. -/
structure SeedTable extends SeedBase where
  γ : route.Markings M W

namespace SeedBase

variable (a : SeedBase)

/-- The full finite family of markings at the reference centre. -/
def atMark (g : Fin (a.route.n + 1) → a.M.G) : SeedTable :=
  ⟨a, a.fit.allMarkings a.W g⟩

theorem covers (s : SeedTable) (h : a = s.toSeedBase) :
    ∃ g, a.atMark g = s := by
  subst a
  exact ⟨(s.fit.allMarkings s.W).symm s.γ, by
    unfold atMark
    rw [Equiv.apply_symm_apply]⟩

end SeedBase

namespace SeedTable

variable (a : SeedTable) (r : ℕ)

local notation "choice₁" => CuspFare.seed_uniform a.W a.route a.fit a.γ r

def price : CuspFare Unit := (choice₁).choose

theorem zeros (p : Option Nat.Primes) : (a.price r).zeros p = ∅ :=
  (choice₁).choose_spec.1 p

theorem slope :
    ∃ (K : ℝ) (T : Finset a.S.A), 1 ≤ K ∧ ∀ o, (a.price r).ink.s o =
      K * (start T a.M.q o + ∑ i, chord a.S.C (a.route.centre i) a.M.q o +
        fee o ((Nat.card a.M.G : qbar)⁻¹) + wild o.base a.M.e +
        CompositeHeights.arcSlope a.route.arc o) :=
  (choice₁).choose_spec.2.1

theorem stored {L : Type} [Fintype L] [DecidableEq L] (ρ : a.M.G → Equiv.Perm L)
    (sh : Fin (a.route.n + 1) → Equiv.Perm L) (d : ℕ)
    (ha : ∀ i y, (a.γ i).1 y ∈ (fibre a.W).Rooted)
    {F : Type} [Field F] [NumberField F] (φ : F →+* qbar) (e : Unit → ℕ+)
    (he : e () = a.M.e) (hc : ∀ i y j, ((a.γ i).1 y).coeff j ∈ Set.range φ) :
    Stored φ ((a.price r).budget φ e () a.route.n r d)
      (seedGate ρ d (r * d) (a.route.withShear sh) a.γ ha) :=
  (choice₁).choose_spec.2.2 ρ sh d ha φ e he hc

end SeedTable

namespace CuspFare

/-- At any degree these bounds control both the fixed part of the pole
and the whole summable offset of the resulting budget. -/
structure Capped {Y : Type} (x : CuspFare Y) (F : ℝ) : Prop where
  pole : (x.fare.1 : ℝ) ≤ F
  each : ∀ p, x.fare.2.envelope.choose p ≤ F
  total : (∑' p, x.fare.2.envelope.choose p) ≤ F

theorem Capped.mono {Y : Type} {x : CuspFare Y} {F B : ℝ}
    (h : x.Capped F) (hF : F ≤ B) : x.Capped B :=
  ⟨h.pole.trans hF, fun p => (h.each p).trans hF, h.total.trans hF⟩

theorem Capped.wage {Y K : Type} [Field K] [NumberField K] {x : CuspFare Y}
    {F : ℝ} (h : x.Capped F) (φ : K →+* qbar)
    (p : Option Nat.Primes) (σ : K →+* completedAt p) :
    (x.wage φ).b p σ ≤ F := h.each p

theorem Capped.offset {Y K : Type} [DecidableEq Y] [Field K] [NumberField K]
    {x : CuspFare Y} {F : ℝ} (h : x.Capped F) (φ : K →+* qbar)
    (e : Y → ℕ+) (c : Y) (l r d : ℕ) :
    (x.budget φ e c l r d).offset ≤ F := (x.offset φ e c l r d).trans_le h.total

theorem cap_all {ι : Type} [Finite ι] {Y : ι → Type} (x : ∀ i, CuspFare (Y i)) :
    ∃ F : ℝ, ∀ i, (x i).Capped F := by
  obtain ⟨C, hC⟩ := fixed_cap x
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i => ∑' p, (x i).fare.2.envelope.choose p)).bddAbove
  exact ⟨max C B, fun i =>
    ⟨(hC i).1.trans (le_max_left _ _), fun p => ((hC i).2 p).trans (le_max_left _ _),
      (hB (Set.mem_range_self i)).trans (le_max_right _ _)⟩⟩

end CuspFare

/-- The two finite families may be indexed independently. In particular
a single stationary table can accompany many different marked lifts. -/
structure FareMenu (Z : Type) [Fintype Z] where
  A : Type
  B : Type
  [finA : Finite A]
  [finB : Finite B]
  moving : A → MovingTable Z
  seed : B → SeedBase

attribute [instance] FareMenu.finA FareMenu.finB

namespace FareMenu

variable (m : FareMenu Z) (c₀ l₀ : ℕ) (F : ℝ)

/-- The table membership tests are independent of the later orders and labels. -/
structure Capped : Prop where
  moving : ∀ a ∈ Set.range m.moving, ∀ {l : ℕ}, l ≤ l₀ →
    ∀ (u : Fin (l + 1) → a.V) (r : ℕ), r ≤ c₀ → (a.price u r).Capped F
  seed : ∀ a : SeedTable, a.toSeedBase ∈ Set.range m.seed →
    ∀ r ≤ c₀, (a.price r).Capped F

/-- Bound both tables at every allowed walk length and jet multiplier.
No cardinality of a later label set or order of the lifts enters the cap. -/
theorem exists_cap : ∃ B : ℝ, m.Capped c₀ l₀ B := by
  let I := Σ i : m.A, Σ l : Fin (l₀ + 1),
    (Fin (l.val + 1) → (m.moving i).V) × Fin (c₀ + 1)
  let J := Σ i : m.B,
    (Fin ((m.seed i).route.n + 1) → (m.seed i).M.G) × Fin (c₀ + 1)
  let x : I → CuspFare Z := fun t => (m.moving t.1).price t.2.2.1 t.2.2.2.val
  let y : J → CuspFare Unit := fun t => ((m.seed t.1).atMark t.2.1).price t.2.2.val
  obtain ⟨B, hx⟩ := CuspFare.cap_all (Y := fun _ : I => Z) x
  obtain ⟨C, hy⟩ := CuspFare.cap_all (Y := fun _ : J => Unit) y
  refine ⟨max B C, ?_, ?_⟩
  · rintro a ⟨i, rfl⟩ l hl u r hr
    exact (hx ⟨i, ⟨l, Nat.lt_succ_of_le hl⟩, u, ⟨r, Nat.lt_succ_of_le hr⟩⟩).mono
      (le_max_left B C)
  · rintro a ⟨i, hi⟩ r hr
    obtain ⟨g, rfl⟩ := (m.seed i).covers a hi
    exact (hy ⟨i, g, ⟨r, Nat.lt_succ_of_le hr⟩⟩).mono (le_max_right B C)

/-- Common cutoff for every later mode, replica, order and alphabet. -/
def Ready (k b : ℕ) (C : ℝ) : Prop :=
  m.Capped c₀ l₀ F ∧ 0 ≤ C ∧
    ∀ {v : Parameters} {band : Band} {N : ℕ} (P : ProgramModes v band N k)
      (x : band.ProgramMode N) (hb : P.orders.start ≤ b) (j : ℕ)
      {Y : Type} (f : CuspFare Y) (l r d : ℕ) (S : ℝ),
      r ≤ c₀ → l ≤ l₀ → (f.fare.1 : ℝ) ≤ F → S ≤ C * k →
      d = 2 ^ (P.cutoffs x hb j).moving →
      tick b * (5 * (S * (f.count l r d : ℝ))) ≤ signal k j * (5 * seedRate C c₀ l₀)

theorem eventual_ready {k : ℕ} (hk : 2 ≤ (k : ℝ)) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, ∀ᶠ b in atTop, m.Ready c₀ l₀ B k b C := by
  obtain ⟨B, hB⟩ := m.exists_cap c₀ l₀
  refine ⟨B, ?_⟩
  filter_upwards [CuspFare.mode_pit hk hC c₀ l₀ B] with b hb
  exact ⟨hB, hC, hb⟩

end FareMenu
end SectionConjecture.LogBound.OperandSheets.HSlots
end
