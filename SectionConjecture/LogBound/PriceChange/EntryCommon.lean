import SectionConjecture.LogBound.PriceChange.ResetEntry
import SectionConjecture.LogBound.PriceChange.ScheduledFare
import SectionConjecture.LogBound.PriceChange.TerminalOffsets

/-!
# The ordinary test on the issued reset banks

Trmean 190–222, trchoice 65–107 and addendum Proposition 44. The issued reset bank of a
family of entries (`ResetEntry.banks`) carries the scalar cutback price of the two programs
of each entry. That price splits as a point charge, a seed charge and the terminal fare,
exactly as `chartPrice` does for the chart banks. With a shared terminal fare (one ramp and
the regular steps) the four slope payments give the ordinary test, with the fixed frame of
the ramp added to the seed offset.

Everything here is computed from the entries, before any sample is drawn.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance entryCommonSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds TerminalBudget OperandCosts
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {k J α η : ℝ} {n : ℕ} {M : Reg ℕ} {i : ℕ} {m m' : Menu} {R : Type}
    {r : R → List ℝ} {Y L : Type} [Fintype Y] [Field L] [NumberField L]
    {A : Type} [Fintype A] (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {t C ζ : ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (φ : L →+* qbar) {depth : Y → ℕ+} (S : Y → ℝ) {o : ℕ} (slot : Y ↪ Fin o)
    (wind : Y → ℕ+) (shift : Y → Circle) {N : ℕ} (order : Fin N ≃ A × Fin P)
    (x : A → ResetEntry k J α η n M i m m' r Y L)

private theorem fold_max_nonneg {I : Type} (s : Finset I) (f : I → ℝ) :
    0 ≤ s.fold max 0 f := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.fold_empty]
  | insert j t hj ih =>
    rw [Finset.fold_insert hj]
    exact le_max_of_le_right ih

private theorem fold_max_le_of {I : Type} (s : Finset I) (f : I → ℝ) {c : ℝ} (h₀ : 0 ≤ c)
    (h : ∀ j ∈ s, f j ≤ c) : s.fold max 0 f ≤ c := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.fold_empty]; exact h₀
  | insert j t hj ih =>
    rw [Finset.fold_insert hj]
    exact max_le (h j (Finset.mem_insert_self j t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

namespace EntryPrograms

variable (e : EntryPrograms k J α)

/-- The point fare of the moving program at a place: the most expensive gate fare, once
for each factor of its pile, as `Paired.pointAt`. -/
def pointAt (v : Option Nat.Primes) : ℝ :=
  (factors e.moving.prep.pile : ℝ) *
    Finset.univ.fold max 0 fun j => (e.moving.r j).gateFare.2.envelope.choose v

/-- The pool fare of the scalar program at a place, as `Paired.seedAt`. -/
def seedAt (v : Option Nat.Primes) : ℝ :=
  (factors e.scalar.prep.pile : ℝ) *
    (e.scalar.P.fare e.scalar.o e.scalar.d).2.envelope.choose v

/-- The point offset of one pair of programs. -/
def pointOffset : ℝ := ∑' v, e.pointAt v

/-- The seed offset of one pair of programs. -/
def seedOffset : ℝ := ∑' v, e.seedAt v

theorem pointAt_nonneg (v : Option Nat.Primes) : 0 ≤ e.pointAt v :=
  mul_nonneg (Nat.cast_nonneg _) (fold_max_nonneg _ _)

theorem seedAt_nonneg (v : Option Nat.Primes) : 0 ≤ e.seedAt v :=
  mul_nonneg (Nat.cast_nonneg _)
    ((e.scalar.P.fare e.scalar.o e.scalar.d).2.envelope.choose_spec.1 v)

theorem pointAt_summable : Summable e.pointAt := by
  refine Summable.mul_left _ ?_
  have hs : Summable fun v => ∑ j, (e.moving.r j).gateFare.2.envelope.choose v :=
    summable_sum fun j _ => (e.moving.r j).gateFare.2.envelope.choose_spec.2.1
  refine Summable.of_nonneg_of_le (fun v => fold_max_nonneg _ _)
    (fun v => ?_) hs
  refine fold_max_le_of _ _ (Finset.sum_nonneg fun j _ =>
    (e.moving.r j).gateFare.2.envelope.choose_spec.1 v) fun j _ => ?_
  exact Finset.single_le_sum (f := fun j => (e.moving.r j).gateFare.2.envelope.choose v)
    (fun j _ => (e.moving.r j).gateFare.2.envelope.choose_spec.1 v) (Finset.mem_univ j)

theorem seedAt_summable : Summable e.seedAt :=
  Summable.mul_left _ (e.scalar.P.fare e.scalar.o e.scalar.d).2.envelope.choose_spec.2.1

end EntryPrograms

namespace ResetEntry

/-- The moving part of the issued price: the largest chart budget of the moving programs
of the entries. -/
def pointCharge : GrowthBudget L depth :=
  Finset.univ.sup fun j =>
    ((x j).data.moving.chartBudget η (x j).chart φ n i).rename (Function.Embedding.refl _) depth

/-- The scalar part of the issued price: the largest budget of the scalar programs at
their own cutbacks, placed on the axes of each entry. -/
def seedCharge : GrowthBudget L depth :=
  Finset.univ.sup fun j =>
    ((x j).data.scalar.scalarBudget φ n i ((x j).data.scalar.P.cutback (x j).data.scalar.d)).rename
      (x j).axes depth

/-- The issued price is the scalar cutback price, which splits into the point charge, the
seed charge and the terminal fare. -/
theorem banks_price (last : GrowthBudget L depth) :
    (ResetEntry.banks P d fit F q hc K hz φ S last slot wind shift order x).s =
      (pointCharge φ x).merge ((seedCharge φ x).merge last) := rfl

local notation "point₀" => (pointCharge φ x : GrowthBudget L depth)
local notation "seed₀" => (seedCharge φ x : GrowthBudget L depth)

variable {κ : ℝ} {m₀ b₀ j₀ : ℕ} (c : Cutoffs κ (Flags.Amplitude.dyadic m₀) b₀ j₀)
    {F' H g C₀ C₁ C₂ Cr : ℝ}

omit [Fintype Y] in
/-- A regular fare that pays the Taylor allowance at the rate `Cr` still pays it after
`extra` repetitions when `extra * Cr ≤ g`. -/
theorem dilate_taylor (extra : ℕ) (regular : GrowthBudget L depth) (hκ : 2 ≤ κ)
    (hreg : regular.offset ≤ Cr * ((1 + 2 ^ c.taylor) * κ)) (hprice : (extra : ℝ) * Cr ≤ g) :
    (regular.dilate extra).offset ≤ g * ((1 + 2 ^ c.taylor) * κ) := by
  rw [dilate_offset]
  refine (mul_le_mul_of_nonneg_left hreg (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  have hκ₀ : 0 ≤ κ := zero_le_two.trans hκ
  exact mul_le_mul_of_nonneg_right hprice (by positivity)

set_option maxHeartbeats 400000 in
/-- **The four charges of an issued reset bank** with a shared terminal fare: the point
and seed charges of the entries, the fixed frame of the ramp added to the seed allowance,
and the slope payments on each axis from four independent slope hypotheses. -/
theorem banks_shared_charges (extra : ℕ) (ramp regular : GrowthBudget L depth)
    (hκ : 2 ≤ κ) (hcount : (Fintype.card Y : ℝ) ≤ F')
    (hp : (point₀).offset ≤ C₁) (hs : (seed₀).offset ≤ C₂)
    (hsplit : ∃ fixed moving : GrowthBudget L depth, ramp = fixed.merge moving ∧
      fixed.h = 0 ∧ moving.h = ramp.h ∧ fixed.offset ≤ C₀ ∧
      moving.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)))
    (hreg : regular.offset ≤ Cr * ((1 + 2 ^ c.taylor) * κ)) (hprice : (extra : ℝ) * Cr ≤ g) :
    ∃ ch : Charges (ResetEntry.banks P d fit F q hc K hz φ S (sharedFare extra ramp regular)
        slot wind shift order x) F' H g C₁ (C₂ + C₀) c,
      ∀ (y : Y) (X₁ X₂ : ℝ),
        AxisCharge g X₁ X₂ ((point₀).slope y) (S y) →
        AxisCharge g X₁ X₂ ((seed₀).slope y) (S y) →
        AxisCharge g X₁ X₂ (ramp.slope y) (S y) →
        AxisCharge g X₁ X₂ (regular.slope y) (S y) → ch.Pays y X₁ X₂ := by
  obtain ⟨fixed, moving, eq, hf, hm, hfixed, hmoving⟩ := hsplit
  have ht := dilate_taylor c extra regular hκ hreg hprice
  let B := ResetEntry.banks P d fit F q hc K hz φ S (sharedFare extra ramp regular)
    slot wind shift order x
  have he : B.s = (point₀).merge ((seed₀).merge
      (ramp.merge (regular.dilate extra))) := rfl
  refine ⟨Charges.of_split (A := B) (c := c) point₀ seed₀ ramp fixed
    moving (regular.dilate extra) hcount he eq hp hs hfixed hmoving ht, ?_⟩
  intro y X₁ X₂ h₁ h₂ h₃ h₄
  exact Charges.pays_of_split (A := B) (c := c) point₀ seed₀ ramp fixed
    moving (regular.dilate extra) hcount he eq hp hs hfixed hmoving ht hf hm y h₁ h₂ h₃ h₄

set_option maxHeartbeats 400000 in
/-- **The ordinary test on an issued reset bank** at the point offset and the seed offset
plus the fixed ramp frame, from the four slope payments at the common height on every
axis. -/
theorem banks_common (extra : ℕ) (ramp regular : GrowthBudget L depth) {s' : ℝ}
    (hκ : 2 ≤ κ) (hg : 0 < g) (hH : 0 < H) (hcount : (Fintype.card Y : ℝ) ≤ F')
    (hp : (point₀).offset ≤ C₁) (hs : (seed₀).offset ≤ C₂)
    (hsplit : ∃ fixed moving : GrowthBudget L depth, ramp = fixed.merge moving ∧
      fixed.h = 0 ∧ moving.h = ramp.h ∧ fixed.offset ≤ C₀ ∧
      moving.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)))
    (hreg : regular.offset ≤ Cr * ((1 + 2 ^ c.taylor) * κ)) (hprice : (extra : ℝ) * Cr ≤ g)
    (pays : ∀ y : Y,
      AxisCharge g H (κ ^ s') ((point₀).slope y) (S y) ∧
      AxisCharge g H (κ ^ s') ((seed₀).slope y) (S y) ∧
      AxisCharge g H (κ ^ s') (ramp.slope y) (S y) ∧
      AxisCharge g H (κ ^ s') (regular.slope y) (S y)) :
    Common (ResetEntry.banks P d fit F q hc K hz φ S (sharedFare extra ramp regular)
      slot wind shift order x) F' H s' g C₁ (C₂ + C₀) c := by
  obtain ⟨ch, hp⟩ := banks_shared_charges P d fit F q hc K hz φ S slot wind shift order x c
    extra ramp regular hκ hcount hp hs hsplit hreg hprice
  exact ch.common hκ hg hH fun y =>
    hp y H (κ ^ s') (pays y).1 (pays y).2.1 (pays y).2.2.1 (pays y).2.2.2

set_option maxHeartbeats 400000 in
/-- **The ordinary test on an issued reset bank with the monomial ramp.** The split of the
ramp comes from the local cost formula (`rampPrice_split`); its fixed frame is charged to
the seed offset and only the slope of `w₀` has to be paid on each axis. -/
theorem banks_ramp_common [DecidableEq Y] (extra : ℕ) (y₁ y₂ : Y) (j R₀ : ℕ) [NeZero R₀]
    (A₀ : Type) [Fintype A₀] (w₀ regular : GrowthBudget L depth) {s' g₀ : ℝ}
    (hκ : 2 ≤ κ) (hm : (2 : ℝ) ^ m₀ ≤ κ) (hcount : (Fintype.card Y : ℝ) ≤ F')
    (hp : (point₀).offset ≤ C₁) (hs : (seed₀).offset ≤ C₂)
    (h₁ : R₀ * j = (depth y₁ : ℕ)) (h₂ : R₀ * j = (depth y₂ : ℕ))
    (hw : ∀ v σ, w₀.b v σ =
      ScalarGates.unitCost v R₀ A₀ (2 ^ c.taylor) (depth y₁) (depth y₂) j j)
    (hg₀ : 0 ≤ g₀) (hg : g₀ + 4 ≤ g) (hH : 1 ≤ H)
    (hmesh : 2 * (1 + Real.log (depth y₁ : ℕ)) + 2 * (1 + Real.log (depth y₂ : ℕ)) +
      Real.log 2 + 7 ≤ g₀ * H)
    (hframe : frameBound R₀ A₀ ≤ C₀)
    (hreg : regular.offset ≤ Cr * ((1 + 2 ^ c.taylor) * κ)) (hprice : (extra : ℝ) * Cr ≤ g)
    (pays : ∀ y : Y,
      AxisCharge g H (κ ^ s') ((point₀).slope y) (S y) ∧
      AxisCharge g H (κ ^ s') ((seed₀).slope y) (S y) ∧
      AxisCharge g H (κ ^ s') (w₀.slope y) (S y) ∧
      AxisCharge g H (κ ^ s') (regular.slope y) (S y)) :
    Common (ResetEntry.banks P d fit F q hc K hz φ S
      (sharedFare extra (rampPrice (2 ^ c.taylor) y₁ y₂ j R₀ w₀) regular)
      slot wind shift order x) F' H s' g C₁ (C₂ + C₀) c := by
  obtain ⟨fixed, moving, he, hf, hh, hfixed, hmov⟩ :=
    rampPrice_split c hκ hm y₁ y₂ j R₀ A₀ w₀ h₁ h₂ hw hg₀ hH hmesh
  have hlog : 0 ≤ Real.log (2 * (2 : ℝ) ^ c.moving) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ one_le_two))
  have hcost : moving.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)) :=
    hmov.trans (mul_le_mul_of_nonneg_right hg (by positivity))
  have slope : ∀ y, (rampPrice (2 ^ c.taylor) y₁ y₂ j R₀ w₀).slope y = w₀.slope y := by
    intro y
    rw [GrowthBudget.slope, rampPrice_h]
    rfl
  refine banks_common P d fit F q hc K hz φ S slot wind shift order x c extra _ regular hκ
    (by linarith only [hg₀, hg]) (zero_lt_one.trans_le hH) hcount hp hs
    ⟨fixed, moving, he, hf, hh, hfixed.trans hframe, hcost⟩ hreg hprice fun y => ?_
  obtain ⟨p₁, p₂, p₃, p₄⟩ := pays y
  exact ⟨p₁, p₂, (slope y).symm ▸ p₃, p₄⟩

omit [Fintype Y] in
private theorem sup_fold_b {I : Type} (u : I → GrowthBudget L depth) (v : Option Nat.Primes)
    (σ : L →+* Arith.completedAt v) (t : Finset I) :
    (t.sup u).b v σ = t.fold max 0 (fun j => (u j).b v σ) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [Finset.sup_insert, GrowthBudget.sup_b, Pi.sup_apply, Pi.sup_apply,
      Finset.fold_insert hj, ih]

/-- The coefficient part of the point charge depends only on the moving programs. -/
theorem pointCharge_b (v : Option Nat.Primes) (σ : L →+* Arith.completedAt v) :
    (pointCharge φ x : GrowthBudget L depth).b v σ =
      Finset.univ.fold max 0 fun j => (x j).data.pointAt v := by
  rw [pointCharge, sup_fold_b]
  congr 1
  funext j
  rw [GrowthBudget.rename_b, Moving.chartBudget, Moving.Chart.budget, GrowthBudget.dilate_b,
    sup_fold_b]
  rfl

/-- The coefficient part of the seed charge depends only on the scalar programs, not on
the cutback. -/
theorem seedCharge_b (v : Option Nat.Primes) (σ : L →+* Arith.completedAt v) :
    (seedCharge φ x : GrowthBudget L depth).b v σ =
      Finset.univ.fold max 0 fun j => (x j).data.seedAt v := by
  rw [seedCharge, sup_fold_b]
  rfl

variable {ι₀ : Type} [Fintype ι₀] (T : ι₀ → EntryPrograms k J α)

/-- **The point offset from a finite table.** If the programs of every entry occur in a
finite table fixed at issue, the point charge has offset at most the sum of the point
offsets of the table, whatever the day, chart and terminal data. -/
theorem pointCharge_offset_le (hx : ∀ j, ∃ t, (x j).data = T t) :
    (pointCharge φ x : GrowthBudget L depth).offset ≤ ∑ t, (T t).pointOffset := by
  have hb := pointCharge_b φ x (depth := depth)
  have hl : Summable fun v => Finset.univ.fold max 0 fun j => (x j).data.pointAt v := by
    have h := (pointCharge φ x : GrowthBudget L depth).b_summable
    simpa only [hb, Finset.expect_const Finset.univ_nonempty] using h
  simp only [GrowthBudget.offset, hb, Finset.expect_const Finset.univ_nonempty,
    EntryPrograms.pointOffset]
  rw [← Summable.tsum_finsetSum fun t _ => (T t).pointAt_summable]
  refine hl.tsum_le_tsum (fun v => ?_) (summable_sum fun t _ => (T t).pointAt_summable)
  refine fold_max_le_of _ _ (Finset.sum_nonneg fun t _ => (T t).pointAt_nonneg v) fun j _ => ?_
  obtain ⟨t, ht⟩ := hx j
  rw [ht]
  exact Finset.single_le_sum (f := fun t => (T t).pointAt v)
    (fun t _ => (T t).pointAt_nonneg v) (Finset.mem_univ t)

/-- **The seed offset from a finite table**, as `pointCharge_offset_le`. -/
theorem seedCharge_offset_le (hx : ∀ j, ∃ t, (x j).data = T t) :
    (seedCharge φ x : GrowthBudget L depth).offset ≤ ∑ t, (T t).seedOffset := by
  have hb := seedCharge_b φ x (depth := depth)
  have hl : Summable fun v => Finset.univ.fold max 0 fun j => (x j).data.seedAt v := by
    have h := (seedCharge φ x : GrowthBudget L depth).b_summable
    simpa only [hb, Finset.expect_const Finset.univ_nonempty] using h
  simp only [GrowthBudget.offset, hb, Finset.expect_const Finset.univ_nonempty,
    EntryPrograms.seedOffset]
  rw [← Summable.tsum_finsetSum fun t _ => (T t).seedAt_summable]
  refine hl.tsum_le_tsum (fun v => ?_) (summable_sum fun t _ => (T t).seedAt_summable)
  refine fold_max_le_of _ _ (Finset.sum_nonneg fun t _ => (T t).seedAt_nonneg v) fun j _ => ?_
  obtain ⟨t, ht⟩ := hx j
  rw [ht]
  exact Finset.single_le_sum (f := fun t => (T t).seedAt v)
    (fun t _ => (T t).seedAt_nonneg v) (Finset.mem_univ t)

end ResetEntry

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
