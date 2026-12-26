import SectionConjecture.LogBound.OperandTests.Means
import SectionConjecture.LogBound.ProductDisks.Book
import SectionConjecture.LogBound.Realization.Replication
import SectionConjecture.LogBound.ScoredTrace.Values

/-!
# Common lengths for the alternatives of one request

Section 23.8 and Proof-PrescribedRows §§1, 5, 8–9. Copy every entry of
one list equally many times. This repeats whole markings, including
their windows, and keeps the window count in the program weight.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter Flags

/-- Number the common list of length `N` by the original list and a copy number. -/
structure WindowCopies (N h : ℕ) where
  count : ℕ
  pos : 0 < N
  order : Fin N ≃ Fin h × Fin count

namespace WindowCopies

variable {N h : ℕ} {A : Type} [Fintype A]

/-- One common length at a fixed request and replica. -/
def length (len : A → ℕ) : ℕ := ∏ a, len a

theorem positive {len : A → ℕ} (hp : ∀ a, 0 < len a) : 0 < length len :=
  Finset.prod_pos fun a _ => hp a

/-- A numbering for each alternative, even when their window counts differ. -/
def common {len : A → ℕ} (hp : ∀ a, 0 < len a) (a : A) : WindowCopies (length len) (len a) where
  count := length len / len a
  pos := positive hp
  order := Fintype.equivOfCardEq (by
    have hd : len a ∣ length len := Finset.dvd_prod_of_mem len (Finset.mem_univ a)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_div_cancel' hd])

/-- Bounded lengths on the cloud remain bounded. Only the finite
collection at this replica is used in the bound. -/
theorem bounded {I : Type} {l : Filter I} {len : I → A → ℕ}
    (h : ∀ a, ∃ B, ∀ᶠ i in l, len i a ≤ B) :
    ∃ B, ∀ᶠ i in l, length (len i) ≤ B := by
  choose b hb using h
  refine ⟨length b, ?_⟩
  filter_upwards [eventually_all.mpr hb] with i hi
  exact Finset.prod_le_prod fun a _ => hi a

variable (c : WindowCopies N h)

/-- The original index of each copy. -/
def index (i : Fin N) : Fin h := (c.order i).1

theorem card (a : Fin h) :
    (Finset.univ.filter fun i => c.index i = a).card = c.count := by
  calc
    _ = (({a} : Finset (Fin h)) ×ˢ (Finset.univ : Finset (Fin c.count))).card :=
      Finset.card_equiv c.order fun i => by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
        simp [index]
    _ = _ := by simp

/-- Use the same numbering to transport the phase tests. -/
def repetition : OperandTests.Repetition N h := OperandTests.copies c.pos c.index c.card

/-- Every permutation of the original sheets transports to the
new sheets, keeping the copy number. -/
def lift (e : Equiv.Perm (Fin h)) : Equiv.Perm (Fin N) :=
  (c.order.trans (e.prodCongr (Equiv.refl _))).trans c.order.symm

@[simp] theorem index_lift (e : Equiv.Perm (Fin h)) (i : Fin N) :
    c.index (c.lift e i) = e (c.index i) := by simp [index, lift]

theorem mean (u : Fin h → ℝ) :
    ∑ i, (N : ℝ)⁻¹ * u (c.index i) = ∑ i, (h : ℝ)⁻¹ * u i := by
  rw [← Finset.sum_fiberwise _ c.index]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i => c.index i = a), (N : ℝ)⁻¹ * u a :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      exact congrArg (· * u a) (c.repetition.weight a)

theorem rms_eq (u : Fin h → ℝ) : rms (u ∘ c.index) = rms u :=
  congrArg Real.sqrt (c.mean fun i => u i ^ 2)

theorem score (u : Fin h → ℝ) (R : ℝ) :
    Volume.score R (u ∘ c.index) = Volume.score R u :=
  c.mean fun i => u i / R

/-- Both negative terms use the very same repetitions. -/
def readings {Ω : Type} (d : ScoredTrace.Readings Ω h) : ScoredTrace.Readings Ω N where
  active := d.active
  arc z := d.arc z ∘ c.index
  common z := d.common z ∘ c.index

theorem loss {Ω : Type} (d : ScoredTrace.Readings Ω h) (R : ℝ) :
    (c.readings d).loss R = d.loss R := by
  simp only [ScoredTrace.Readings.loss, readings, c.score]

end WindowCopies
namespace Realization.Lifts

open scoped Classical
attribute [local instance] Lifts.finite

variable {N h d i n : ℕ} {D : Lifts h d}

/-- The full lift law is unchanged, including discarded lifts. -/
def Repetition.pad (b : D.Repetition i n) (c : WindowCopies N n) : D.Repetition i N where
  index := b.index ∘ c.index
  frequency a := by
    have hc : (Finset.univ.filter fun j => b.index (c.index j) = a).card =
        (Finset.univ.filter fun j => b.index j = a).card * c.count := by
      calc
        _ = ((Finset.univ.filter fun j => b.index j = a) ×ˢ
            (Finset.univ : Finset (Fin c.count))).card := by
          apply Finset.card_equiv c.order
          intro j
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
          simp [WindowCopies.index]
        _ = _ := by rw [Finset.card_product, Finset.card_fin]
    have hw : (c.count : ℝ) * (N : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
      let j := c.index ⟨0, c.pos⟩
      rw [← c.card j]
      exact c.repetition.weight j
    simp only [Function.comp_apply, hc, Nat.cast_mul, mul_assoc, hw]
    exact b.frequency a

end Realization.Lifts

namespace ProductDisks.Grouped

open OAI.NumberTheory.Transcendence PeriodBounds
local instance : InterpolationSystem := Construction.recovery.sky

variable {N d : ℕ} {r : Construction.Regime} {k : ℝ} (q : Grouped r k d)
  (c : WindowCopies N q.n)

/-- Copy entire markings. The original `P` windows remain together. -/
def pad : Grouped r k d where
  P := q.P
  m := c.count * q.m
  pos := by
    have h : 0 < c.count := Nat.zero_lt_of_lt (c.order ⟨0, c.pos⟩).2.isLt
    exact Nat.mul_pos h q.pos
  v i := q.v (finProdFinEquiv.symm i).2
  n := N
  order := c.order.trans <| (Equiv.prodComm _ _).trans <|
    ((Equiv.refl _).prodCongr q.order).trans <| (Equiv.prodAssoc _ _ _).symm.trans <|
      finProdFinEquiv.prodCongr (Equiv.refl _)

theorem read_pad (z : UnitAddTorus (Fin d)) (i : Fin N) :
    (q.pad c).read z i = q.read z (c.index i) := by
  let f : Fin q.m → ℝ := fun j =>
    let a := q.v j
    dist (a.w.I (a.window (q.order (c.index i)).2) (a.join.attach (a.A z) (a.scalar z)))
      (a.u.copies _ (a.join.tensor a.target a.split)) / (a.R / √2)
  exact congrArg f (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply
    ((c.order i).2, (q.order (c.index i)).1)))

theorem rms_pad (z : UnitAddTorus (Fin d)) :
    rms ((q.pad c).read z) = rms (q.read z) := by
  rw [show (q.pad c).read z = q.read z ∘ c.index from funext (q.read_pad c z)]
  exact c.rms_eq _

end ProductDisks.Grouped
end
end SectionConjecture.LogBound
