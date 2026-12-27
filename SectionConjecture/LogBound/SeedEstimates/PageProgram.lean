import SectionConjecture.LogBound.SeedEstimates.RecipeSeats
import SectionConjecture.LogBound.SeedEstimates.GridSamples
import SectionConjecture.LogBound.GridInputs.Assembly

/-!
# Moving preparation on the root page of a generation tree

Trcal 97–112 and trmark 7–64. Use the supplied subquotient in the
order of the root page. Restore the central band only after the
subquotient. The measurement of the resulting sample uses the very
same wires, roster and invoice as the price computation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups
open scoped Grid Alphabet

universe u

variable {B : Type} [Fintype B] {I : B → Type} [∀ b, Finite (I b)]
    {R : B → ℕ → Type} {n : ℕ} {J ε : ℝ}
    (budget : Budget I n GridInputs.cap.width J (wireAmplitude I n J GridInputs.cap) ε)
    (b : CentralBand) (w : ℕ) (D : FI)
    {S : BlockShape} {A : PairedData} (p : BlockPage I R S A)
    (q : Plan R n) (φ : Pattern A.X (Band.regionWire (b.preimage w) D).X)
    (probe : Probe (Band.regionWire (b.band w) D).X) (t : ℝ)
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (wires : ArchSlice.Family I q ℓ σ)

namespace ArchSlice.Moving

/-- The only chart changes are the order of the original page and the
common shift after applying the chosen pre-specialization pattern. -/
def ofPage : Moving I (w ^ 2 : ℕ) J ε where
  R := R
  N := n
  p := q
  Y := (Band.regionWire (b.band w) D).X
  m := SamplePages.moving b w D p.blocks (φ.pre p.order)
  q := probe
  t := t
  temp := GridInputs.cap
  A := wireAmplitude I n J GridInputs.cap
  budget := budget
  amplitude := le_rfl
  ℓ := ℓ
  σ := σ
  r := wires

local notation "v" => ofPage budget b w D p q φ probe t wires

/-- The number of seats, temperature, defect and bill are those of the
format before choosing the height, page, pattern, probe or embedding. -/
theorem ofPage_cost (l : ℕ) (u : ℝ) (M : ℕ) :
    (v).N = n ∧ (v).temp = GridInputs.cap ∧ (v).budget.η = budget.η ∧
      (v).bill l u M = budget.wireCost (T := GridInputs.cap) le_rfl l u M :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Evaluate the full root page in its specified order on the supplied
song. In particular this holds for every angle of the moving disk. -/
theorem ofPage_sample [Arena.Facts] {a : Arena} (song : BlockStates I R a) :
    (v).m.sample GridInputs.cap.width song =
      run (SamplePages.restore b w D).toEquiv (φ.eval (p.value GridInputs.cap.width song)) := by
  exact (SamplePages.moving_sample b w D GridInputs.cap.width song p.blocks
    (φ.pre p.order)).trans (congrArg _ (φ.eval_pre p.order _))

end ArchSlice.Moving

namespace CircleSeed.SourceRecipe

open ArchSlice

variable {Leaf : Type u} {sh : Leaf → BlockShape} {pages : Leaf → PairedData}
    (r : SourceRecipe Leaf) (v : ∀ l, BlockPage I R (sh l) (pages l))

local notation "root" => r.page (b.preimage w) v
local notation "reg" => r.stdWire (b.preimage w) pages

/-- The same pattern may be tested at the prescribed finite root or on
the actual moving program. The hot and cold anchors use the reset cap,
while the plan itself is priced on the original grid. -/
theorem moving_value [Arena.Facts]
    (pattern : Pattern (reg).X (Band.regionWire (b.preimage w) D).X)
    {a : Arena} (song : BlockStates I R a) {T : Therm} (ht : T.l = 0)
    (hw : T.width = GridInputs.cap.width) (x : ∀ l, a (pages l).X)
    (read : r.All fun l => x l = (v l).value T.width song) :
    let m := Moving.ofPage budget b w D (root) q pattern probe t wires
    m.m.sample m.temp.width song = run (SamplePages.restore b w D).toEquiv
      (pattern.eval (r.stdSrc a T (b.preimage w) pages x)) := by
  intro m
  rw [r.stdSrc_eq ht _ v song x read, hw]
  exact Moving.ofPage_sample budget b w D (root) q pattern probe t wires song

variable {b w}

/-- From one entry of `reserve`, seat a marked tree at its own arithmetic
size. Every family issued on that plan, at every embedding, has the same
recipe, width bound and bill. In particular the moving inputs share the
price used in the common event, even across different patterns. -/
theorem issue {L : ℝ} (seats : SamplePages.Seats L (r.shape sh).W n)
    (hw : 2 ≤ w ^ 2) (hb : b.width / Real.log 2 ≤ L) (hR : ∀ x, Nonempty (R x 0))
    (hv : r.All fun l => ∀ j, (((v l).regions j).len : ℝ) ≤ L * Real.log (w ^ 2 : ℕ)) :
    ∃ q : Plan R n, ∀ (D : FI) (pattern : Pattern (reg).X (Band.regionWire (b.preimage w) D).X)
      (probe : Probe (Band.regionWire (b.band w) D).X) (t : ℝ)
      {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (wires : Family I q ℓ σ),
      let m := Moving.ofPage budget b w D (root) q pattern probe t wires
      Ready (w ^ 2 : ℕ) m.m m.p ∧
      m.prep.recipe = budget.invoice.recipe ∧
      width (m.Y × m.prep.W) ≤ budget.invoice.budget * Real.log (w ^ 2 : ℕ) ∧
      ∀ l u M, m.bill l u M = budget.wireCost (T := GridInputs.cap) le_rfl l u M := by
  obtain ⟨q, hq⟩ := r.seat_page v seats hw hb hR hv
  refine ⟨q, ?_⟩
  intro D pattern probe t ℓ σ wires m
  have ready : Ready (w ^ 2 : ℕ) m.m m.p :=
    hq ((pattern.pre (root).order).post (SamplePages.restore b w D))
  have sign := budget.issued.sign _ _ _ ready
  exact ⟨ready, sign.1, sign.2, fun _ _ _ => rfl⟩

end CircleSeed.SourceRecipe
end
end SectionConjecture.LogBound.SeedEstimates
