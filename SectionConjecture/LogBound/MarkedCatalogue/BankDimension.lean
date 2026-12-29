import SectionConjecture.LogBound.FlagReceivers.Size
import SectionConjecture.LogBound.PriceBounds.Cutoffs
import SectionConjecture.LogBound.Scored.Bank
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Mesh

/-!
# Counting the ports of a marked bank

Lemma 22.1 (trmean 37–88), Addendum Prop. 38, Proof-TemplateProducts §5
and Proof-UniversalPrices §3. Repeat the padded alphabet at the paired
replica count. Attach the Taylor modes and the frequency register to the
whole string. Their logarithmic cost can be paid on a tail of the raw
cloud indices at each fixed packet and replica.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open HodgeBounds.FourierGates PriceBounds PriceRows

namespace MarkedCatalogue

variable {k D ε S H θ : ℝ} {b j : ℕ} {X : Type} [Fintype X]

/-- The alphabet includes padding by extra temperature slots. The last
factor includes all the modes, once, and no marking multiplicity. -/
def BankSize (k : ℝ) (b j : ℕ) (D : ℝ) (X : Type) [Fintype X] : Prop :=
  ∃ A U : ℕ, Fintype.card X ≤ A ^ (2 ^ (j + 3) * b.succ) * U ∧
    Real.log A ≤ D * Real.log k ∧ Real.log U ≤ (b.succ : ℝ)

namespace BankSize

private theorem signal_unit (hk : 2 ≤ k) (j : ℕ) :
    (signal k j / k) ^ 2 = 2 ^ j * Real.log k := by
  have hp : 0 < k := by linarith
  rw [div_pow, signal_sq (by linarith : 1 ≤ k)]
  field_simp

/-- The eight from the paired replica index is paid only on the
alphabet. A further two pays the whole auxiliary factor, even at k=2. -/
theorem dimension (z : BankSize k b j D X) (hk : 2 ≤ k) (B : Scored.Bank X) :
    (units hk b j).lam ^ 2 * Real.log (Fintype.card B.W.gen.portLayout.port) ≤
      ((units hk b j).R / (units hk b j).k) ^ 2 * (8 * D + 2) := by
  obtain ⟨A, U, hX, hA, hU⟩ := z
  have hx : 0 < Fintype.card X := B.W.card ▸ Fintype.card_pos (α := B.Leg)
  have hprod := hx.trans_le hX
  have hpos := mul_ne_zero_iff.mp hprod.ne'
  have hc := Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hX)
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hpos.1)
    (Nat.cast_ne_zero.mpr hpos.2), Nat.cast_pow, Real.log_pow, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat] at hc
  have hl : 1 ≤ 2 * ((2 : ℝ) ^ j * Real.log k) := by
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have he := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hk
    have hu := le_mul_of_one_le_left (Real.log_nonneg (by linarith : 1 ≤ k))
      (one_le_pow₀ (n := j) (by norm_num : (1 : ℝ) ≤ 2))
    linarith
  change tick b ^ 2 * Real.log (Fintype.card B.W.gen.portLayout.port) ≤
    (signal k j / k) ^ 2 * (8 * D + 2)
  rw [B.W.card, tick_sq, signal_unit hk, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < b.succ)]
  calc
    _ ≤ 2 ^ (j + 3) * b.succ * (D * Real.log k) + (b.succ : ℝ) :=
      hc.trans (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) hU)
    _ ≤ 2 ^ (j + 3) * b.succ * (D * Real.log k) +
        b.succ * (2 * (2 ^ j * Real.log k)) :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hl)
    _ = _ := by rw [pow_add]; ring

/-- The two dyadic cutoffs and the frequency count have bounded
product of temperature and *sum*, before taking any logarithms. -/
private theorem orders (c : Cutoffs k ε b j) {P m : ℕ}
    (h : Pick k S (signal k (j + 3)) H θ (tick b) P m) :
    tick b * ((2 : ℝ) ^ c.moving + 2 ^ c.taylor + ↑(P * m : ℕ)) ≤
      (2 * (ε * √(Real.log k)) + k * √(Real.log k) / k ^ 9) * (√2) ^ (j + 3) +
      2 * (H * signal k (j + 3) / S) := by
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have hc := add_le_add c.upper.le c.taylor_upper
    rw [← mul_add, temperature, div_mul_eq_mul_div] at hc
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (√2) ^ (j + 3))).mp hc
  · rw [Nat.cast_mul]
    have hv := mul_le_mul_of_nonneg_left h.upperN (tick_pos b).le
    refine hv.trans_eq ?_
    rw [mul_left_comm, div_mul_eq_div_div_swap, mul_div_cancel₀ _ (tick_pos b).ne']

/-- At fixed scale and replica any polynomial number of combinations
of the moving modes, Taylor modes and frequencies is affordable.
The threshold precedes the choices of both rounded cutoffs, the
frequency board and the actual number of auxiliary labels. -/
theorem auxiliary (k ε S H θ : ℝ) (j C q : ℕ) :
    ∀ᶠ b in atTop, ∀ (c : Cutoffs k ε b j) (P m U : ℕ),
      Pick k S (signal k (j + 3)) H θ (tick b) P m →
      U ≤ (C + (2 ^ c.moving + 2 ^ c.taylor + P * m)) ^ q →
      Real.log U ≤ (b.succ : ℝ) := by
  let L := (2 * (ε * √(Real.log k)) + k * √(Real.log k) / k ^ 9) * (√2) ^ (j + 3) +
    2 * (H * signal k (j + 3) / S)
  have ht := tick_tendsto.mul_const ((q : ℝ) * (C + L))
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one] with b hb c P m U h hu
  by_cases hz : U = 0
  · simp [hz]; positivity
  let V := C + (2 ^ c.moving + 2 ^ c.taylor + P * m)
  have hV : tick b * (V : ℝ) ≤ C + L := by
    unfold V
    rw [Nat.cast_add, mul_add, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat]
    exact add_le_add (mul_le_of_le_one_left (by positivity) (tick_le_one b)) (orders c h)
  have hu' : Real.log U ≤ q * (V : ℝ) := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) (Nat.cast_le.mpr hu)
    rw [Nat.cast_pow, Real.log_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity))
  have hp := tick_pos b
  have hl : tick b ^ 2 * Real.log U ≤ 1 := by
    rw [sq, mul_assoc]
    apply le_trans _ hb
    apply mul_le_mul_of_nonneg_left _ hp.le
    refine (mul_le_mul_of_nonneg_left hu' hp.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hV (by positivity)
  rw [tick_sq, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < b.succ), mul_one] at hl
  exact hl

/-- A bounded number of steps with the two dyadic orders, together
with the whole belt of P windows of width m. Neither the belt nor
the product of the modes is raised to the page length. -/
theorem modes_belt (k ε S H θ : ℝ) (j L q : ℕ) :
    ∀ᶠ b in atTop, ∀ (c : Cutoffs k ε b j) (P m U : ℕ),
      Pick k S (signal k (j + 3)) H θ (tick b) P m →
      U ≤ L * (2 ^ c.moving) ^ q * (2 ^ c.taylor) ^ q →
      Real.log (↑(U * (P * m) : ℕ)) ≤ (b.succ : ℝ) := by
  filter_upwards [auxiliary k ε S H θ j L (1 + q + q + 1)] with b hb c P m U hp hu
  apply hb c _ _ _ hp
  let V := L + (2 ^ c.moving + 2 ^ c.taylor + P * m)
  have hdt : 2 ^ c.moving + 2 ^ c.taylor ≤ V :=
    (Nat.le_add_right _ (P * m)).trans (Nat.le_add_left _ _)
  have hd := (Nat.le_add_right _ _).trans hdt
  have ht := (Nat.le_add_left _ _).trans hdt
  have hL : L ≤ V := Nat.le_add_right _ _
  have hw : P * m ≤ V := (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  refine (Nat.mul_le_mul_right _ hu).trans ?_
  change _ ≤ V ^ (1 + q + q + 1)
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hL (Nat.pow_le_pow_left hd _))
    (Nat.pow_le_pow_left ht _)) hw

end BankSize
end MarkedCatalogue

open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice DigitWindows Groups
open OAI.NumberTheory.Transcendence.PadicSchanuel LocalWeights
open MarkedWires EndpointFlags MarkedCatalogue JointFlags Tensor Schanuel
open Schanuel.Presentation Schanuel.ShiftedLattice PadicSchanuel.LatticeGeometry
open scoped Classical ValuedScan

namespace FlagReceivers

attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
  {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
  {r : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : r.shape.Code}
  [HasFullValueGroup] {ι : Type} (a : Cloud r K C i ι)

/-- Count the complete joint character alphabet per position. The old
modes and both terminal mode counts stay outside that power. -/
theorem page_size (v : ι) :
    Fintype.card (a.labels.prod a.sweep.modes v) = modes a v *
      Fintype.card (Ambient r (Fin 1) K) ^ Fintype.card (a.data v).positions.α := by
  rw [size]
  simp only [Ambient, JointFlags.Labels, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, pow_one, mul_pow]

/-- A padded presentation of the physical receiver. The extra
alphabet includes the repeated origin slots. The belt and other
global registers have size F. -/
theorem bankSize {X : Type} [Fintype X] {k D : ℝ} {b j : ℕ} (v : ι) (pad F : ℕ)
    (hp : Fintype.card (a.data v).positions.α = 2 ^ (j + 3) * b.succ)
    (hx : Fintype.card X ≤ Fintype.card (a.labels.prod a.sweep.modes v) *
      (pad ^ Fintype.card (a.data v).positions.α * F))
    (hA : Real.log (↑(Fintype.card (Ambient r (Fin 1) K) * pad : ℕ)) ≤ D * Real.log k)
    (hU : Real.log (↑(modes a v * F : ℕ)) ≤ (b.succ : ℝ)) :
    BankSize k b j D X := by
  refine ⟨_, _, hx.trans_eq ?_, hA, hU⟩
  rw [page_size, hp, mul_pow]
  ring

end FlagReceivers
end
end SectionConjecture.LogBound
