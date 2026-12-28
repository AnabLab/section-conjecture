import SectionConjecture.LogBound.PriceChange.Installation
import SectionConjecture.LogBound.PriceChange.PrescribedTerms
import SectionConjecture.LogBound.TorusCharts.MarkingOrder

/-!
# Prescribed terms and counts at a physical installation

Proof-PrescribedRows §§3–5, 8 and trchoice 351–360. Price the
specified design using both terms in their original order.
Markings count lifts and copies. Positions count their windows too.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance installedTermsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance termsRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}

open Plant.Readings (count count_pos)
open WindowErrors Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open OperandLetters PriceRows

variable (s : Installation v i r n N X β ξ)
    {Y : Type} [Fintype Y] (P : Prescriptions h d Y)
    (delay : ℕ → ℕ) (hk : 1 < k) (b : ℕ) (y : Y)
    (hd : s.design = (P.five i.1 y).reading i.2)

local notation "terms₀" => Instructions.terms (P.instructions delay) hk

include hd in
/-- Use this equality directly in `Banks.Fits.issue` for a bank
on the physical design, without transporting its rows. -/
theorem issue_pair :
    (terms₀).pair b r i.1 y i.2 =
      ⟨s.design.α, s.design.pair.term (PeriodBounds.signal k r) false,
        s.design.pair.term (PeriodBounds.signal k r) true⟩ := by
  rw [hd]
  exact P.terms_pair delay hk b r i.1 y i.2

include hd in
/-- The format and exact registered row count of the installed design. -/
theorem issue_format :
    s.design.pair.letters ≤ (terms₀).limit ∧
      s.design.pair.rowCount = ((terms₀).rows b r i.1 y i.2 : ℕ) := by
  rw [hd]
  exact ⟨P.letters_le i.1 y i.2, P.rows delay hk b r i.1 y i.2⟩

variable {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)

local notation "src₀" => Subtype.val (s.source perm hn he)

include hd in
/-- The same registered terms are the actual terms of the marked
source, including its alphabet. -/
theorem source_pair :
    (terms₀).pair b r i.1 y i.2 = ⟨(src₀).α, (src₀).u, (src₀).v⟩ := by
  have h := s.issue_pair P delay hk b y hd
  rw [s.design_eq] at h
  exact h.trans (s.source perm hn he).property.2.2.symm

include hd in
/-- Count the source rows in either order at the registered price. -/
theorem source_rows :
    Fintype.card (FullRows.Rows (src₀).u (src₀).v) = ((terms₀).rows b r i.1 y i.2 : ℕ) ∧
    Fintype.card (FullRows.Rows (src₀).v (src₀).u) = ((terms₀).rows b r i.1 y i.2 : ℕ) := by
  have h := s.source_pair P delay hk b y hd perm hn he
  refine ⟨(congrArg (fun t : Σ α : Type, Term α × Term α =>
    Fintype.card (FullRows.Rows t.2.1 t.2.2)) h).symm, ?_⟩
  exact ((terms₀).reverse b r i.1 y i.2 |>.trans (congrArg
    (fun t : Σ α : Type, Term α × Term α => Fintype.card (FullRows.Rows t.2.2 t.2.1)) h)).symm

include hd in
/-- The signed prices use the actual window count and the actual
source terms, with no extra factor for lifts or copies. -/
theorem source_weight (w₀ : ℕ) :
    let q := ((((terms₀).rows b r i.1 y i.2 : ℕ) * w₀ : ℕ) : ℝ)
    q = Output.Family.weight (src₀).u (src₀).v w₀ ∧
      q = Output.Family.weight (src₀).v (src₀).u w₀ := by
  have h := (terms₀).weight b r i.1 y i.2 w₀
  dsimp only at h
  rw [s.source_pair P delay hk b y hd perm hn he] at h
  exact h

variable (hl : (P.lifts : ℕ) = Fintype.card Γ) (hc : P.copies r i.1 y = m i.1 i.2)

omit [Fintype Y] in
include hc in
/-- Frequency of each lift before taking windows. -/
theorem source_copies (x : Γ) :
    (Finset.univ.filter (fun j => (src₀).lift j = x)).card = (P.copies r i.1 y : ℕ) := by
  rw [hc]
  exact (s.source perm hn he).property.1 x

omit [Fintype Y] in
include hc in
/-- Every marking at a given lift contributes its full block of
windows, independently of the permutation to arithmetic positions. -/
theorem source_frequency (x : Γ) :
    (Finset.univ.filter (fun l => (src₀).index l = x)).card =
      (P.copies r i.1 y : ℕ) * s.group.P := by
  calc
    _ = ((Finset.univ.filter (fun j => (src₀).lift j = x)) ×ˢ
        (Finset.univ : Finset (Fin s.group.P))).card :=
      Finset.card_equiv (src₀).order fun l => by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, and_true, MarkedSource.index]
    _ = _ := by
      rw [Finset.card_product, s.source_copies P y perm hn he hc, Finset.card_univ,
        Fintype.card_fin]

include hl hc in
/-- The marked grouping in the physical installation has precisely
the registered number of markings. -/
theorem issue_marks : ((terms₀).marks r i.1 y : ℕ) = s.group.m :=
  PairPlan.marks_count P delay hk r i.1 y i.2 Γ m hl hc

include hl hc in
/-- Compare the raw length with the number of physical positions
before permuting to arithmetic order. -/
theorem issue_length {W : ℕ} (hw : W = s.group.P) :
    ((terms₀).marks r i.1 y : ℕ) * W = N :=
  PairPlan.marks_windows P delay hk r i.1 y i.2 Γ m hl hc hw s.order

include hl hc perm in
/-- The same calculation at the length of the permuted source. -/
theorem source_length {W : ℕ} (hw : W = s.group.P) :
    ((terms₀).marks r i.1 y : ℕ) * W = N' := by
  refine (s.issue_length P delay hk y hl hc hw).trans ?_
  simpa only [Fintype.card_fin] using (Fintype.card_congr perm).symm

include hd hl hc in
/-- On the retained days, the raw length is the actual source
length. The price of the raw row count at the raw window count
equals the price of each order at the installed board. -/
theorem source_issued :
    ∀ᶠ l in U,
      let W := ((s.cal.raw r).window (τ l) : ℕ)
      let q := ((((terms₀).rows (τ l) r i.1 y i.2 : ℕ) * W : ℕ) : ℝ)
      ((terms₀).marks r i.1 y : ℕ) * W = N' ∧
        q = Output.Family.weight (src₀).u (src₀).v s.group.P ∧
        q = Output.Family.weight (src₀).v (src₀).u s.group.P := by
  filter_upwards [a.all_counts r (s := fun _ : Unit => e i.1 i.2) (fun _ => s.cal)] with l h
  have hw : ((s.cal.raw r).window (τ l) : ℕ) = s.group.P :=
    congrArg (fun u : ℕ+ => (u : ℕ)) (h ()).1
  dsimp only
  rw [hw]
  exact ⟨s.source_length P delay hk y perm hl hc rfl,
    s.source_weight P delay hk (τ l) y hd perm hn he s.group.P⟩

open TorusCharts

private def liftOrder (Γ : Type) (c : ℕ+) : MarkingOrder Γ (fun _ : Γ => Fin c) where
  base := Equiv.refl Γ
  c := c
  frame _ := Equiv.refl _

variable {c₀ : ℕ+} {W₀ : ℕ}
    (ref : Fin N' ≃ Fin (Fintype.card Γ * c₀) × Fin W₀) (hN : N' = N)

private theorem physical_length :
    N = Fintype.card Γ * m i.1 i.2 * s.group.P := by
  have h := Fintype.card_congr s.order
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- Order the installation by the lifts of another reading of the
same length. Its numbers of markings and windows may differ. -/
def align :
    Fin N' ≃ Fin N :=
  ((liftOrder Γ c₀).align W₀ (liftOrder Γ (m i.1 i.2)) ref
    (hN.trans s.physical_length)).trans s.order.symm

/-- The reference order may be the F order composed with its
permutation to arithmetic positions. -/
theorem align_index (l : Fin N') :
    (s.source (s.align ref hN) hn he).val.index l = (Plant.index Γ c₀ (ref l).1).1 := by
  refine ((s.source (s.align ref hN) hn he).property.2.1 l).trans ?_
  let o : Fin N' ≃ Fin (count Γ m i) × Fin (a.priceBoard s.cal r).board.P :=
    (liftOrder Γ c₀).align W₀ (liftOrder Γ (m i.1 i.2)) ref (hN.trans s.physical_length)
  refine (congrArg (fun z => (Plant.Readings.entry Γ m i z.1).1)
    (s.order.apply_symm_apply (o l))).trans ?_
  exact (liftOrder Γ c₀).align_lift W₀ (liftOrder Γ (m i.1 i.2)) ref
    (hN.trans s.physical_length) l

/-- Match the arithmetic positions of a chosen installed reference,
as required for the ordinary readings of the native table. -/
theorem source_align {i₀ : Request h d × Test} {N₀ : ℕ} {X₀ : Γ → ℝ}
    (f : Installation v i₀ r n N₀ X₀ β ξ) (perm₀ : Fin N' ≃ Fin N₀)
    (he₀ : Flags.rms f.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)
    (l : Fin N') :
    (s.source (s.align (c₀ := m i₀.1 i₀.2) (perm₀.trans f.order) hN) hn he).val.index l =
      (f.source perm₀ hn he₀).val.index l :=
  (s.align_index hn he (c₀ := m i₀.1 i₀.2) (perm₀.trans f.order) hN l).trans
    ((f.source perm₀ hn he₀).property.2.1 l).symm

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
