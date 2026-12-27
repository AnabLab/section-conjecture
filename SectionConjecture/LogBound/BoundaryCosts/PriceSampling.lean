import SectionConjecture.LogBound.ThermalSamples.PriceBoards
import SectionConjecture.LogBound.BoundaryCosts.Angles
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ScheduleProof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformJets

/-!
# The two seed registers on the actual price board

Proof-NativePanel §4 and addendum Proposition 15. Keep the original
thermal pod, use its full supply separately for each factor, and
sample at the same translated private root as the boundary estimate.
The array is determined on the full belt before taking any window.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks PriceBounds Schanuel.ThermalPrice

local instance : InterpolationSystem := recovery.sky

open HodgeBounds
open scoped Alphabet

variable {n m : ℕ}

/-- Only continuity of the translation in the used slot is needed. -/
theorem continuous_angles (u : Roots n m) (j : Fin m)
    (h : Continuous fun θ => u.shift θ j) : Continuous (angles u j) := by
  apply continuous_pi
  rintro (_ | _)
  · have h₀ : Continuous fun x : UnitAddTorus (Fin n) × Circle =>
        AddCircle.toCircle (x.1 (u.slot j)) :=
      AddCircle.continuous_toCircle.comp ((continuous_apply (u.slot j)).comp continuous_fst)
    exact (h.comp continuous_snd).mul (h₀.pow (u.wind j : ℕ))
  · exact continuous_snd

/-- On the constant factor the sampling angle is fixed. Measurability
of the translation suffices. -/
theorem continuous_fixed (u : Roots n m) (j : Fin m) (θ : Circle) :
    Continuous fun x => angles u j (x, θ) := by
  apply continuous_pi
  rintro (_ | _)
  · have h₀ : Continuous fun x : UnitAddTorus (Fin n) => AddCircle.toCircle (x (u.slot j)) :=
      AddCircle.continuous_toCircle.comp (continuous_apply (u.slot j))
    exact (continuous_const (y := u.shift θ j)).mul (h₀.pow (u.wind j : ℕ))
  · exact continuous_const

namespace Physical

section Supplies

variable [Digit] {k : ℝ} {c : GateScale k}
  [c.fuel.Policy]

/-- Use the thermal mask itself as the full catalogue of slot types. -/
abbrev pitch (c : GateScale k) [c.fuel.Policy] : Pitch c.pod :=
  ⟨c.fuel.Bin, Nook.full _ _⟩

theorem axes (c : GateScale k) [c.fuel.Policy] :
    HasAxes (pitch c).l.Radius := axes_full c.fuel.Bin

/-- Both factors have a supply of fresh slots of every type. -/
def stock (c : GateScale k) [c.fuel.Policy] : (pitch c).Stock :=
  ⟨fun _ => ULift.{1} ℕ, fun _ => inferInstance⟩

/-- Disjoint copies of those slots in the product. -/
def total (c : GateScale k) [c.fuel.Policy] : (pitch c).Stock :=
  ⟨fun d => (stock c).I d ⊕ (stock c).I d, fun _ => inferInstance⟩

def couple (c : GateScale k) [c.fuel.Policy] : Couple (stock c) (stock c) (total c) :=
  ⟨fun _ => ⟨Sum.inl, Sum.inl_injective⟩, fun _ => ⟨Sum.inr, Sum.inr_injective⟩,
    fun _ _ _ => Sum.inl_ne_inr⟩

/-- Put the two seed outputs on the base register, before attachment. -/
abbrev put (c : GateScale k) [c.fuel.Policy] {X : Safe c.pod.C.mood} :
    AuxiliaryCompletion c.fuel.C c.fuel.Bin X → (stock c).P X :=
  (table c.pod.C (pitch c).l).base (stock c).I

theorem mask_full (c : GateScale k) [c.fuel.Policy] : Mask.Full (pitch c).m :=
  inferInstanceAs (Mask.Full c.fuel.Bin)

attribute [local instance] mask_full

theorem wmap {X : Safe c.pod.C.mood} : WMap (put c (X := X)) :=
  (table c.pod.C (pitch c).l).w_base

theorem bills {X : Safe c.pod.C.mood} : Supply.Bills (put c (X := X)) 0 :=
  (table c.pod.C (pitch c).l).bills_base

end Supplies

variable {k e : ℝ} {w : Regime}
  {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  (a : ThermalSamples.Sample k U τ T) (v : WindowCalendar w k e)

theorem cheap (m : ℕ) :
    Batch.Cheap a.c.pod.W.toPace (a.priceBoard v m).board.all :=
  (a.priceBoard v m).speed.cheap
    ⟨a.c.tick, a.c.step, a.c.free, a.east, a.laws.out⟩

variable {ι : Type} {F : Pod ι} {p : Pitch F} {s : p.Stock} {X : Safe F.C.mood}
  {board : Board ι} {ρ : ι → Circle} {f : Circle → s.P X}

/-- Choose the array in the completed register. The terminal case of
`Built` can use the exact array at every requested accuracy. -/
theorem exists_array (hc : Batch.Cheap F.W.toPace board.all) (hf : Continuous f) :
    ∃ A, Built s X board ρ f A := by
  obtain ⟨A, hA⟩ := (compactArrayLaws (s := s) (A := board.Belt F) (X := X)
    (fun i j => ρ i * Schanuel.Window.sample j) hc).exists_array _ hf
  exact ⟨A, .gate fun _ h => ⟨f, A, hf, hA, fun z => by simpa using h.le,
    by simpa using h.le⟩⟩

/-- To identify the full moving operand in the program it suffices
to compute its columns with these exact rotations. -/
theorem eq_of_columns (hc : Batch.Cheap F.W.toPace board.all)
    (hn : Tendsto board.N F.b.U atTop) {A B : s.P (board.Belt F ◇ X)}
    (hA : Built s X board ρ f A)
    (hB : ArrayOf (board.Belt F) (pick F.b.U board.all
      (fun i j => ρ i * Schanuel.Window.sample j) f) B) : A = B :=
  (arrayLaws _ _ _ hc).unique (hA.captures hc hn).2 hB

/-- The complete array agrees with the program's finite presentation
up to the worst column error. The tray can include the auxiliary
registers used by the actual operand. -/
theorem dist_of_spool (hc : Batch.Cheap F.W.toPace board.all)
    (hn : Tendsto board.N F.b.U atTop) {A : s.P (board.Belt F ◇ X)}
    (hA : Built s X board ρ f A) (t : s.Tray)
    {x : Batch.Index board.all → Hall F.C (X ◇ t.reg)}
    {y : Hall F.C (board.Belt F ◇ X ◇ t.reg)}
    (hy : StageSpool (board.Belt F) x y)
    {ε : ℝ} (h : ∀ j, dist (s.place t (x j)) (pick F.b.U board.all
      (fun i l => ρ i * Schanuel.Window.sample l) f j) ≤ ε) :
    dist (s.bends t y) A ≤ ε := by
  have strict : Strict (board.Belt F) (fun j => s.place t (x j)) (s.bends t y) :=
    ⟨t, x, y, hy, rfl, rfl⟩
  exact (arrayLaws _ _ _ hc).dist_le (Hull.of strict) (hA.captures hc hn).2 h

/-- Any independent rounding in the arithmetic list gives exactly
this count and these widths on the original days. -/
theorem counts (m p : ℕ) (l : ℕ → ℕ)
    (h : ∀ᶠ i in U, Pick k (k ^ e) (signal k (m + 3)) w.lo w.hi
      (VolumeComparison.tick (τ i)) p (l i)) :
    p = (a.priceBoard v m).board.P ∧
      ∀ᶠ i in U, l i = (a.priceBoard v m).board.m (τ i) := by
  have hc := (h.and (a.exact_counts v m)).mono fun i hi => hi.2.2 p (l i) hi.1
  obtain ⟨_, hp, _⟩ := hc.exists
  exact ⟨hp, hc.mono fun _ hi => hi.2⟩

end Physical
end
end SectionConjecture.LogBound.BoundaryCosts
