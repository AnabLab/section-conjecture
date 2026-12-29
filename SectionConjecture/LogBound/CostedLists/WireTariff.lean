import SectionConjecture.LogBound.CostedLists.MenuCommon
import SectionConjecture.LogBound.CostedLists.PacketPitch

/-!
# Pay both lists of a physical issue from the same table

Trchoice 34–107. The two inverse bounds are those of the origin and
of the moved common lifts. The pool with the original scalar order
and the finite family of actual schedule shapes are common.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CostedLists

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Arith HodgeBounds VolumeComparison Puiseux
open MarkedSystems PuiseuxBounds MovingGates Transport Adapter SeedEstimates
open PadicSchanuel.Polylogarithm Real
open CompositeHeights (Airy)

/-- The entries used by `ModelCert.table`, independent of the two
varying position counts of this day. -/
structure WireTariff where
  prime : Nat.Primes
  coeff : ℕ
  L : ℝ
  hL : 0 ≤ L
  paths : Type
  [steps : Fintype paths]
  shape : paths → Shape
  ramp : paths → ℕ
  register : paths → Type
  [width : ∀ j, Fintype (register j)]
  lifts : Type
  [labels : Fintype lifts]
  amount : lifts → ℝ
  nonneg : ∀ z, 0 ≤ amount z
  cusp : ℝ
  delta : ℝ
  time : ℝ
  hc : 0 < cusp
  hd : 0 < delta
  ht : 0 < time
  bands : ℝ
  pool : ℕ
  inverse : ℝ
  geom : ℝ

attribute [instance] WireTariff.steps WireTariff.width WireTariff.labels

namespace WireTariff

variable (t : WireTariff)

/-- Leading entries are zero here, since both terminal charges
use the shared ramp and regular gates. -/
def table : PacketTable Unit t.paths (Option (t.paths ⊕ Option Empty)) :=
  PacketTable.wireMenu t.prime t.coeff t.L t.shape t.ramp t.register t.amount
    t.cusp t.delta t.time t.hc t.hd t.ht 0 t.bands t.pool t.inverse t.geom
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)

variable (k : ℕ) (P : Pool)

/-- Majorize the arc substitutions at their original truncation order. -/
def ArcBound (B A : Airy qbar) : Prop :=
  ∀ {X Y : Type} [Fintype Y] (w : Ink X) (U D : Airy qbar),
    geo (fun _ : Y => 1) (fun _ => 1) ≤ t.geom →
    (∀ v, U v ≤ B v) → (∀ v, w.s v ≤ P.w.z v) →
    (∀ v, D v ≤ Radial.slope t.prime t.coeff t.hL (k ^ 2) v) →
    ∀ v, newRate Y w U D (k ^ 2) v ≤ A v

/-- Use the index of each moved lift even when several lifts
project to the same ordered seed. -/
def InsideBound (B : t.lifts → Airy qbar) (A : Airy qbar) : Prop :=
  ∀ {X Y : Type} [Fintype Y] (w : Ink X) (U D : Airy qbar) (n : ℕ) (z : t.lifts),
    geo (fun _ : Y => 1) (fun _ => 1) ≤ t.geom → (n : ℝ) ≤ (k : ℝ) ^ 2 →
    (∀ v, U v ≤ B z v) → (∀ v, w.s v ≤ P.w.z v) →
    (∀ v, D v ≤ Radial.slope t.prime t.coeff t.hL (k ^ 2) v) →
    ∀ v, newRate Y w U D n v ≤ A v

/-- At a common lift the ink can differ from the origin ink.
Charge it beside the inverse at that lift. The additional ink below
is any original wire in the joint pool, for instance the wire of this
same seed at its arc origin. -/
theorem InsideBound.combined {t : WireTariff} {k : ℕ} {P : Pool}
    {B : t.lifts → Airy qbar} {A : Airy qbar} (inside : t.InsideBound k P B A)
    {X X₀ Y : Type} [Fintype Y] (anchor : Ink X₀)
    (ha : ∀ v, anchor.s v ≤ P.w.z v) (w : Ink X) (V D : Airy qbar)
    (n : ℕ) (z : t.lifts) (hg : geo (fun _ : Y => 1) (fun _ => 1) ≤ t.geom)
    (hn : (n : ℝ) ≤ (k : ℝ) ^ 2)
    (hv : ∀ v, V v + w.s v ≤ B z v)
    (hd : ∀ v, D v ≤ Radial.slope t.prime t.coeff t.hL (k ^ 2) v) :
    ∀ v, newRate Y w V D n v ≤ A v := by
  intro v
  refine le_trans ?_ (inside anchor (B z) D n z hg hn (fun _ => le_rfl) ha hd v)
  simp only [newRate, displacementSlope]
  linarith only [hv v, anchor.s.nonneg v]

/-- The two pointwise hypotheses on issued rows are provided by
`SeedLines.arc_axes` and `SeedLines.common_axes`. -/
theorem on_lists (hk : 0 < k) (hg : 0 ≤ t.geom) (hi : 0 ≤ t.inverse)
    (depth : ℕ) (charged : P.Charged depth (1 + log k) t.pool)
    (inv : Airy qbar) (ho : Emb.Budget inv.val t.inverse)
    {H : ℝ} (hH : 1 ≤ H) (U : t.lifts → ℝ) (hU : ∀ z, 0 ≤ U z)
    (cost : ∀ z, U z + t.pool + (Radial.archRate t.prime t.coeff t.L + 4) + t.geom + 4 ≤
      t.amount z)
    (B : t.lifts → Airy qbar)
    (hb : ∀ z, Emb.Budget (B z).val (U z * (1 + log k) * H)) :
    ∃ A A' : Airy qbar, t.table.rates.Covers k ((Emb.mean qbar A.val + 1) / 1) ∧
      t.table.rates.Covers k ((Emb.mean qbar A'.val + 1) / H) ∧
      t.ArcBound k P inv A ∧ t.InsideBound k P B A' := by
  obtain ⟨A, hA, arc⟩ := PacketTable.wire_clock t.prime t.coeff t.L t.hL t.shape
    t.ramp t.register t.amount t.cusp t.delta t.time t.hc t.hd t.ht 0 t.bands t.pool
    t.inverse t.geom (fun _ => 0) (fun _ => 0) (fun _ : Empty => 0) (fun _ => 0)
    hk hg hi inv ho P depth charged
  obtain ⟨A', hA', inside⟩ := PacketTable.wire_common t.prime t.coeff t.L t.hL t.shape
    t.ramp t.register t.amount t.cusp t.delta t.time t.hc t.hd t.ht 0 t.bands t.pool
    t.inverse t.geom (fun _ => 0) (fun _ => 0) (fun _ : Empty => 0) (fun _ => 0)
    hk hg hH U hU cost B hb P depth charged
  exact ⟨A, A', hA, hA', arc, inside⟩

/-- The same tariff pays for both lists with the actual slot depths. -/
theorem pitch {κ α : ℝ} (hκ : 0 < κ) :
    let D := PriceChange.RoleSlots.Depths.atPitch t.cusp t.delta t.time κ α
      t.hc t.hd t.ht hκ
    t.table.rates.floor ≤ D.pitchFloor t.cusp ∧
      t.table.rates.floor ≤ D.error.val ∧ t.table.rates.floor ≤ D.time.val ∧
      D.pitchCeiling t.cusp ≤ t.table.rates.ceiling :=
  PacketTable.pitch_bounds t.cusp t.delta t.time κ α t.hc t.hd t.ht hκ t.table

/-- Use the same cardinality in the step count and the offset. -/
theorem regular (j : t.paths) :
    t.table.extra j = Fintype.card (t.shape j).Q ∧
      70 * (Fintype.card (t.shape j).Q + 1 : ℝ) ≤
        t.table.regular j * (1 + log k) ^ t.table.regDegree j := by
  refine ⟨rfl, ?_⟩
  change _ ≤ 70 * (Fintype.card (t.shape j).Q + 1 : ℝ) * (1 + log k) ^ (0 : ℕ)
  rw [pow_zero, mul_one]

/-- The charge on the time coordinate uses only the displacement,
with the same allowance as the origin wire. -/
theorem clock_axis (A : Airy qbar) {v : ℝ} (hv : 0 ≤ v) (h : v ≤ Emb.mean qbar A.val)
    (price : t.table.rates.Covers k ((Emb.mean qbar A.val + 1) / 1)) :
    t.table.rates.Covers k ((v + 1) / 1) ∧ t.table.rates.Covers k ((0 + 1) / 1) := by
  obtain ⟨x, bound⟩ := price
  have zero : 0 ≤ Emb.mean qbar A.val := hv.trans h
  simp only [div_one] at *
  exact ⟨⟨x, (add_le_add h (le_refl 1)).trans bound⟩,
    ⟨x, (add_le_add zero (le_refl 1)).trans bound⟩⟩

/-- The sum of displacement slopes per physical register is paid
at its fixed degree on the non-time coordinates. -/
def motion (j : t.paths) : ℝ :=
  (Fintype.card (t.register j) : ℝ) * ((∑ z, t.amount z) + 1) *
    (1 + log k) ^ (Finset.univ.sup (fun _ : t.lifts => (2 : ℕ)))

theorem moving_axis (j : t.paths) {H v : ℝ} (hk : 1 ≤ (k : ℝ)) (hH : 1 ≤ H)
    (axis : (v + 1) / H ≤ PacketTable.stationary t.shape t.ramp j t.table.rates.mesh +
      t.motion k j) :
    t.table.rates.Covers k ((v + 1) / H) ∧ t.table.rates.Covers k ((0 + 1) / H) := by
  have hm : 0 ≤ t.motion k j := by
    have hs := Finset.sum_nonneg (s := Finset.univ) (fun z _ => t.nonneg z)
    have hl := log_nonneg hk
    unfold motion
    positivity
  let base := PacketTable.rows t.prime t.coeff t.L t.shape t.cusp t.delta t.time t.hc t.hd
    t.ht 0 t.bands t.pool t.inverse t.geom (fun _ => 0) (fun _ => 0) (fun _ : Empty => 0)
    (fun _ => 0)
  exact base.scheduled_ramp t.shape t.ramp
    (fun a => (Fintype.card (t.register a) : ℝ) * ((∑ z, t.amount z) + 1))
    (fun _ => Finset.univ.sup (fun _ : t.lifts => (2 : ℕ))) t.amount (fun _ => 2) j hk hH
    hm le_rfl axis

end WireTariff
end SectionConjecture.LogBound.CostedLists
