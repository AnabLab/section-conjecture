import SectionConjecture.LogBound.PriceChange.WireBudget
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rate

/-!
# Pole allowances of the moving leaves

Trchoice 6–9 and trwindow 209–221. In arbitrary depths the supremum
costs at most the sum of the pole charges for nonnegative depths.
For moving gates all poles are at the same cusp after renaming, so a
uniform bound on each wire already controls the supremum. The pile
multiplicity remains in both bounds.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MovingGates
open LeafGates
open scoped Grid Alphabet Classical Topology

variable {F : Type} [Field F] [NumberField F]

section Sup

variable {I J : Type} [Fintype J] {e : J → ℕ+} {S : J → ℝ}
    (s : I → GrowthBudget F e)

private theorem pit_sup_le_sum (hS : 0 ≤ S) (t : Finset I) :
    (t.sup s).pit S ≤ ∑ i ∈ t, (s i).pit S := by
  induction t using Finset.induction_on with
  | empty => simp [GrowthBudget.pit]
  | @insert i t hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have h : s i ⊔ t.sup s ≤ (s i).merge (t.sup s) :=
      sup_le (GrowthBudget.left_le_merge ..) (GrowthBudget.right_le_merge ..)
    refine (show (s i ⊔ t.sup s).pit S ≤ ((s i).merge (t.sup s)).pit S from
      depth_mono_right e hS h.1).trans ?_
    rw [GrowthBudget.pit_merge]
    exact add_le_add le_rfl ih

/-- When all poles are at one coordinate, the pole part of the supremum
is attained by a single budget, or is zero for the empty family. -/
theorem pit_sup_one_axis (x : J) (h : ∀ i y, y ≠ x → (s i).m y = 0)
    {a C : ℝ} (hC : 0 ≤ C) (hp : ∀ i, a * (s i).pit S ≤ C) (t : Finset I) :
    a * (t.sup s).pit S ≤ C := by
  suffices (∀ y, y ≠ x → (t.sup s).m y = 0) ∧ a * (t.sup s).pit S ≤ C from this.2
  induction t using Finset.induction_on with
  | empty => simp [GrowthBudget.pit, hC]
  | @insert i t hi ih =>
    rw [Finset.sup_insert]
    have cmp (y : J) (hy : y ≠ x) : (s i).m y = (t.sup s).m y :=
      (h i y hy).trans (ih.1 y hy).symm
    constructor
    · intro y hy
      simp [h i y hy, ih.1 y hy]
    · rw [GrowthBudget.pit, GrowthBudget.sup_m]
      rcases le_total ((s i).m x) ((t.sup s).m x) with hi | hi
      · rw [sup_eq_right.mpr (show (s i).m ≤ (t.sup s).m from
          fun y => if hy : y = x then hy.symm ▸ hi else (cmp y hy).le)]
        exact ih.2
      · rw [sup_eq_left.mpr (show (t.sup s).m ≤ (s i).m from
          fun y => if hy : y = x then hy.symm ▸ hi else (cmp y hy).symm.le)]
        exact hp i

end Sup

/-- Charge a wire's pole separately for its fixed fare and the sampled tone.
This pointwise estimate also applies before passing to the thermal filter. -/
theorem Wire.pole_of_tone {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (p : Wire L ℓ σ) {k η G : ℝ} {n i : ℕ} (hk : 0 < k) (hG : 0 ≤ G)
    (u : GrowthBudget F p.e) (f : ℕ)
    (hm : u.m = pin p.e (p.s.ι none)
      (2 * (30 * p.r.n * ((p.C + 1) * TensorBand.tone k η n i)) + f))
    (pay : ((30 * p.r.n * (p.C + 1) : ℕ) : ℝ) * ℓ.S false ≤ G * k)
    (hi : VolumeComparison.tick i * (ℓ.S false * f) ≤ η * signal k n)
    (hu : VolumeComparison.tick i * (TensorBand.tone k η n i : ℝ) ≤ 2 * η * (signal k n / k)) :
    VolumeComparison.tick i * u.pit p.W ≤ (1 + 4 * G) * η * signal k n := by
  rw [GrowthBudget.pit, hm, depth_pin, ← p.cusp, p.scale]
  let r := 30 * p.r.n * (p.C + 1)
  let D := TensorBand.tone k η n i
  have hz := VolumeComparison.tick_pos i
  calc
    _ = VolumeComparison.tick i * (ℓ.S false * f) +
        2 * ((r * ℓ.S false) * (VolumeComparison.tick i * D)) := by
      dsimp [r, D]
      push_cast
      ring
    _ ≤ η * signal k n + 2 * (G * k * (2 * η * (signal k n / k))) :=
      add_le_add hi (mul_le_mul_of_nonneg_left
        (mul_le_mul pay hu (by positivity) (by positivity)) (by positivity))
    _ = _ := by field_simp; ring

namespace Moving

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k T ε : ℝ} (v : Moving ι k T ε)

/-- The two shared depths are needed even if the family has no wires. -/
theorem commonDepths_pos (ha : ∀ b, 0 < v.ℓ.S b) (hw : ∀ j x, 0 < (v.r j).W x) :
    ∀ x, 0 < v.commonDepths x
  | .inl b => ha b
  | .inr ⟨j, x⟩ => hw j x.val

theorem commonDepths_pos_of_room (ha : ∀ b, 0 < v.ℓ.S b) (hr : ∀ j, (v.r j).Room) :
    ∀ x, 0 < v.commonDepths x :=
  v.commonDepths_pos ha fun j x => ((v.r j).v.h_nonneg _ _).trans_lt (hr j x)

theorem commonDepths_pos_of_priced {G : ℝ} {M : ℕ} (h : Priced v.r k G M)
    (j : B × Fin v.N) : ∀ x, 0 < v.commonDepths x := by
  apply v.commonDepths_pos_of_room _ h.room
  intro b
  rw [← (v.r j).scale b]
  exact ((v.r j).v.h_nonneg _ _).trans_lt (h.room j _)

variable (s : ∀ j, GrowthBudget F (v.r j).e) (d : Pile)

/-- No change in the charge on renaming. Unused axes contribute zero. -/
theorem pit_renamedBudget (j : B × Fin v.N) :
    (v.renamedBudget s j).pit v.commonDepths = (s j).pit (v.r j).W := by
  rw [renamedBudget, GrowthBudget.pit, GrowthBudget.rename_m, depth_pad,
    commonOrders_wire, commonDepths_wire]
  rfl

theorem pit_commonBudget_nonneg (hS : ∀ x, 0 < v.commonDepths x) :
    0 ≤ (v.commonBudget s d).pit v.commonDepths :=
  depth_nonneg _ (fun x => (hS x).le) (v.commonBudget s d).m_nonneg

theorem pit_commonBudget_le_sum (hS : ∀ x, 0 < v.commonDepths x) :
    (v.commonBudget s d).pit v.commonDepths ≤
      DiagramBounds.size d * ∑ j, (s j).pit (v.r j).W := by
  rw [commonBudget, GrowthBudget.pit_dilate, factors_cast]
  refine mul_le_mul_of_nonneg_left ?_ (factors_cast d ▸ Nat.cast_nonneg (factors d))
  simpa only [pit_renamedBudget] using
    pit_sup_le_sum (v.renamedBudget s) (S := v.commonDepths) (fun x => (hS x).le) Finset.univ

/-- Uniform bound on scaled wire charges for arbitrary pole supports. -/
theorem pit_commonBudget_le (hS : ∀ x, 0 < v.commonDepths x) {a C : ℝ}
    (ha : 0 ≤ a) (hp : ∀ j, a * (s j).pit (v.r j).W ≤ C) :
    a * (v.commonBudget s d).pit v.commonDepths ≤
      DiagramBounds.size d * ((Fintype.card B * v.N : ℕ) * C) := by
  refine (mul_le_mul_of_nonneg_left (v.pit_commonBudget_le_sum s d hS) ha).trans ?_
  rw [mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (factors_cast d ▸ Nat.cast_nonneg (factors d))
  simpa [Fintype.card_prod] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)

/-- The moving case, with all poles on the cusp. Sharing this axis
avoids a factor equal to the number of wires. -/
theorem pit_commonBudget_cusp (h : ∀ j y, y ≠ (v.r j).axis false → (s j).m y = 0)
    {a C : ℝ} (hC : 0 ≤ C) (hp : ∀ j, a * (s j).pit (v.r j).W ≤ C) :
    a * (v.commonBudget s d).pit v.commonDepths ≤ DiagramBounds.size d * C := by
  rw [commonBudget, GrowthBudget.pit_dilate, mul_left_comm, ← factors_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine pit_sup_one_axis _ (.inl false) ?_ hC ?_ _
  · intro j y hy
    rw [renamedBudget, GrowthBudget.rename_m]
    by_cases he : y ∈ Set.range (v.wireEmbedding j)
    · obtain ⟨x, rfl⟩ := he
      rw [pad_apply]
      exact h j x (fun hx => hy (hx ▸ v.wireEmbedding_axis j false))
    · exact pad_off _ _ he
  · intro j
    rw [pit_renamedBudget]
    exact hp j

/-- For the pole count in `paid` and `paidZero`, the fixed part of
each wire's allowance vanishes after scaling. The part proportional
to the tone is bounded by the tariff of the same wire. -/
theorem pit_commonBudget_eventually {G η : ℝ} {M : ℕ} (h : Priced v.r k G M)
    (a : ThermalData k) (he : 0 < η) (n : ℕ) (f : B × Fin v.N → ℕ)
    (u : ℕ → ∀ j, GrowthBudget F (v.r j).e)
    (hm : ∀ i j, (u i j).m = pin (v.r j).e ((v.r j).s.ι none)
      (2 * (30 * (v.r j).r.n * (((v.r j).C + 1) * TensorBand.tone k η n i)) + f j)) :
    ∀ᶠ i in a.c.pod.b.U, a.c.pod.b.t i * (v.commonBudget (u i) d).pit v.commonDepths ≤
      DiagramBounds.size d * ((1 + 4 * G) * η * signal k n) := by
  have hk := zero_lt_one.trans h.large
  have hG := h.nonneg
  have hn := signal_pos h.large n
  have fixed : ∀ᶠ i in atTop, ∀ j,
      VolumeComparison.tick i * (v.ℓ.S false * f j) ≤ η * signal k n := by
    refine eventually_all.mpr fun j => ?_
    have ht := VolumeComparison.tick_tendsto.mul_const (v.ℓ.S false * f j)
    rw [zero_mul] at ht
    exact ht.eventually (ge_mem_nhds (mul_pos he hn))
  filter_upwards [a.c.free fixed, a.c.free (ModeEstimates.tones_step h.large he n)] with i hi ht
  rw [a.c.tick]
  refine v.pit_commonBudget_cusp (u i) d ?_ (by positivity) ?_
  · intro j y hy
    rw [hm, ← (v.r j).cusp, pin, Pi.single_eq_of_ne hy]
  intro j
  refine (v.r j).pole_of_tone hk hG (u i j) (f j) (hm i j) ?_ (hi j) ht.2.le
  exact (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ((v.r j).v.s.nonneg (Transport.Port.arch v.σ)))
    (Nat.cast_nonneg _)).trans (h.pay j)

end Moving

/-- Convert from the actual cast index to the signal of the request. -/
theorem Wire.point_cap {k η G : ℝ} (hk : 1 < k) (he : 0 < η)
    (charge : Wire.charge G η ≤ 1) (j : ℕ) :
    (1 + 4 * G) * η * signal k (j + 3) ≤ 4 * signal k j := by
  calc
    _ ≤ 2 * ((1 + 2 * G) * η) * signal k (j + 3) := by
      apply mul_le_mul_of_nonneg_right _ (signal_pos hk _).le
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) he.le
    _ = 2 * (Wire.charge G η * uMac k (j + 3)) := by
      rw [Wire.charge, uMac, mul_assoc ((1 + 2 * G) * η),
        mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0), mul_assoc]
    _ ≤ 2 * uMac k (j + 3) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (uMac_pos hk _).le charge) zero_le_two
    _ = _ := by rw [PassiveWindows.JointCast.native_scale]; ring

namespace Paired

open ShiftedLattice Construction BoundaryCosts Schanuel.ThermalPrice

local instance wirePitSky : InterpolationSystem := recovery.sky

variable [OriginalSpaceLaws] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {H : ℝ} {M : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M)

/-- Moving contribution to the five-fold pole charge in the bank.
The coefficient on the right depends only on the preparation pile. -/
theorem moving_pit {r n : ℕ} (hn : n = r + 3) (f : B × Fin v.moving.N → ℕ)
    (u : ℕ → ∀ j, GrowthBudget F (v.moving.r j).e)
    (hm : ∀ i j, (u i j).m = pin (v.moving.r j).e ((v.moving.r j).s.ι none)
      (2 * (30 * (v.moving.r j).r.n * (((v.moving.r j).C + 1) *
        TensorBand.tone k η n i)) + f j)) :
    ∀ᶠ i in a.c.pod.b.U, VolumeComparison.tick i *
      (5 * (v.moving.commonBudget (u i) v.moving.prep.pile).pit v.moving.commonDepths) ≤
      signal k r * (20 * DiagramBounds.size v.moving.prep.pile) := by
  let p := v.move.price
  have he := v.move.paid.pos
  have h₁ :=
    (v.moving.budget.calibration (Real.sqrt_le_iff.mp v.moving.amplitude).1).choose_spec.2.1
  have hc : Wire.charge H η ≤ 1 :=
    (p.charge η he).trans ((v.move.paid.cost.trans (min_le_left ..)).trans h₁)
  have hcost : (1 + 4 * H) * η * signal k n ≤ 4 * signal k r := by
    rw [hn]
    exact Wire.point_cap p.large he hc r
  filter_upwards [v.moving.pit_commonBudget_eventually v.moving.prep.pile p
    (retained a) he n f u hm] with i hi
  rw [(retained a).c.tick] at hi
  have hz : 0 ≤ DiagramBounds.size v.moving.prep.pile := by
    rw [← factors_cast]
    positivity
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hcost hz))
    (by norm_num : (0 : ℝ) ≤ 5)).trans_eq (by ring)

end Paired

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
