import SectionConjecture.LogBound.PriceChange.TerminalBudget
import SectionConjecture.LogBound.ScalarSteps.Scale
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rate

/-!
# Additive transport along a monomial ramp

Trchoice 61–88 and Proof-OrdinaryRun §§3 and 6. Each ordinary ramp
uses two series axes. Its return exchanges just these axes. The arc
time variable remains a stationary coordinate. Changing from relative
to additive coordinates costs one more Taylor order on each axis.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open PadicSchanuel FourierFrames Polylogarithm
open ScalarGates TorusActions TorusCovariance FullRows
open Equiv (Perm)

variable {J K Λ : Type} [Fintype J] [DecidableEq J] [Field K] [NumberField K]
    [Fintype Λ] [DecidableEq Λ] {e : J → ℕ+}
    (D : ℕ) (p : Port J K .arch)
    {S : Shape} {n : ℕ} [NeZero n] (pc : GL S.Wire (ZMod n) →* Perm Λ)
    {i : S.Q} {x y : S.Q → ℂˣ} (c : S.Code) (A : Route n i x y)
    (a : Endpoint n x) (b : Endpoint n y)
    (l r : J) (k : ℕ) (g : Air J K (Λ × Fin D))

/-- Monomial and inverse, paying only the pole of the latter. -/
def rootPrice (K : Type) [Field K] [NumberField K] (e : J → ℕ+) (l : J) (k : ℕ) :
    GrowthBudget K e :=
  { (0 : GrowthBudget K e) with
    m := Pi.single l (k : ℤ)
    m_nonneg := Pi.single_nonneg.mpr (Int.natCast_nonneg k) }

theorem rampRoot_paid :
    RootPaid (rootPrice K e l k) (rampRoot l k) := by
  let w : J → ℤ := Pi.single l (k : ℤ)
  have hw : 0 ≤ w := Pi.single_nonneg.mpr (Int.natCast_nonneg k)
  constructor
  · intro v σ
    change Bill e v σ 0 w 0 (HahnSeries.single w 1)
    exact bill_single (add_nonneg hw hw) (by simp)
  · intro v σ
    change Bill e v σ 0 w 0 (HahnSeries.single (-w) 1)
    exact bill_single (by simp) (by simp)

omit [NumberField K] in
private theorem rampRoot_absolute (hz : p.z l ≠ 0) :
    Absolute p.σ p.z ((rampRoot l k : (Puiseux J K)ˣ) : Puiseux J K) ∧
    Absolute p.σ p.z (↑(rampRoot l k : (Puiseux J K)ˣ)⁻¹ : Puiseux J K) := by
  have h : ∀ j, p.z j = 0 → (Pi.single l (k : ℤ) : J → ℤ) j = 0 := by
    intro j hj
    exact Pi.single_eq_of_ne (show j ≠ l from fun he => hz (he ▸ hj)) _
  exact ⟨absolute_single _ (fun j hj => by simp [h j hj]),
    absolute_single _ (fun j hj => by simp [h j hj])⟩

/-- Both the constant-time and the arc ramps use this gate with the
same pair of roots. The choice of time belongs to the relative unit. -/
def ramp : Air J K (Fin D × Λ) :=
  ofRelative D pc A a b (rampRoot l k) (rampRoot r k) g

/-- Arithmetic price of the mode-first ramp. -/
def rampPrice (n : ℕ) (s : GrowthBudget K e) : GrowthBudget K e :=
  price D n s (rootPrice K e l k) (rootPrice K e r k)

variable {s : GrowthBudget K e} {φ : K →+* qbar} (hs : Stored φ s (upU φ g))

include hs in
theorem ramp_paid :
    (rampPrice D l r k n s).Carries (ramp D pc A a b l r k g) :=
  ofRelative_paid D pc A a b _ _ g hs (rampRoot_paid l k) (rampRoot_paid r k)

/-- Original rate on each axis, expressed in bank root units. -/
def axes (e : J → ℕ+) (l r : J) (m : ℕ) : J → ℤ :=
  Pi.single l (m * (e l : ℤ)) + Pi.single r (m * (e r : ℤ))

omit [Fintype J] in
/-- Reversing the ramp changes neither the pole vector nor its depth. -/
theorem axes_swap (m : ℕ) : axes e r l m = axes e l r m :=
  add_comm _ _

omit [Fintype J] [NeZero n] in
/-- The pole formula of the unmodified ramp after choosing its two
orders. This applies definitionally to the ordinary common and arc
prices, which differ only in their coefficients. -/
theorem relative_axes (hl : n * k = (e l : ℕ)) (hr : n * k = (e r : ℕ)) :
    Pi.single l ((n : ℤ) * k + 2 * (D * (e l : ℤ))) +
      Pi.single r ((n : ℤ) * k + 2 * (D * (e r : ℤ))) = axes e l r (1 + 2 * D) := by
  have h₀ : (n : ℤ) * k = (e l : ℤ) := by exact_mod_cast hl
  have h₁ : (n : ℤ) * k = (e r : ℤ) := by exact_mod_cast hr
  unfold axes
  congr 2
  · rw [h₀]
    push_cast
    ring
  · rw [h₁]
    push_cast
    ring

omit [Fintype J] [NeZero n] in
/-- Once both axes have the prescribed root order, the extra factor
on each is exactly the Taylor order. -/
theorem rampPrice_axes (hl : n * k = (e l : ℕ)) (hr : n * k = (e r : ℕ))
    (hm : s.m = axes e l r (1 + 2 * D)) :
    (rampPrice D l r k n s).m = axes e l r (1 + 3 * D) := by
  have inc (j : J) (hj : n * k = (e j : ℕ)) :
      (modePrice D n (rootPrice K e j k)).m = Pi.single j (D * (e j : ℤ)) := by
    ext t
    by_cases ht : t = j
    · subst t
      simp [modePrice, rootPrice, ← hj]
      ring
    · simp [modePrice, rootPrice, Pi.single_eq_of_ne ht]
  rw [rampPrice, price, GrowthBudget.merge_m, GrowthBudget.merge_m,
    inc l hl, inc r hr, hm]
  unfold axes
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_mul, one_mul, ← add_assoc]
  simp only [Nat.cast_add, add_mul, Pi.single_add]
  abel

omit [DecidableEq J] in
/-- Shrink the radius to the actual norm at the pole coordinates.
This lets the archimedean bulk estimate handle a Laurent inverse
at any nonzero point of the closed polydisc. -/
private theorem gate_absolute {X : Type} [Fintype X] [DecidableEq X] {G : Air J K X}
    (hg : s.Carries G) {u : J → ℝ} (hh : s.h none p.σ ≤ u)
    (hz : ∀ j, ‖p.z j‖ ≤ rad e u j) (hn : ∀ j, 0 < s.m j → p.z j ≠ 0) :
    AbsoluteGate p.σ p.z G := by
  let v : J → ℝ := fun j =>
    if 0 < s.m j then -Real.log ‖p.z j‖ * (e j : ℕ) else u j
  have eq (j : J) (hj : 0 < s.m j) : ‖p.z j‖ = rad e v j := by
    have hne : (e j : ℝ) ≠ 0 := by positivity
    rw [rad, show v j = -Real.log ‖p.z j‖ * (e j : ℕ) from ite_eq_left hj,
      mul_div_cancel_right₀ _ hne, neg_neg, Real.exp_log (norm_pos_iff.mpr (hn j hj))]
  have hi : Inside e s.m v p.z := by
    refine ⟨fun j => ?_, eq⟩
    by_cases hj : 0 < s.m j
    · exact (eq j hj).le
    · simpa only [rad, v, ite_eq_right hj] using hz j
  have hle : s.h none p.σ ≤ v := hh.trans fun j => by
    by_cases hj : 0 < s.m j
    · have h := hz j
      rw [eq j hj, rad, rad, Real.exp_le_exp, neg_le_neg_iff,
        div_le_div_iff_of_pos_right (by positivity)] at h
      exact h
    · simp [v, hj]
  exact ⟨(hg.1.bulk none p.σ).absolute_arch rfl hg.1.pole hi hle,
    (hg.2.bulk none p.σ).absolute_arch rfl hg.2.pole hi hle⟩

include hs in
/-- Read either orientation at infinity. The two ordinary ramp
evaluations give the relative matrix. The working radii and the
two nonzero arguments give convergence in both directions. -/
theorem ramp_eval (ν : AbsoluteValue ℂ ℝ)
    (hm : s.m = axes e l r (1 + 2 * D)) {u : J → ℝ} (hh : s.h none p.σ ≤ u)
    (hz : ∀ j, ‖p.z j‖ < rad e u j) (hl : p.z l ≠ 0) (hr : p.z r ≠ 0)
    (hleft : p.z l ^ k = (A.left.r i : ℂ)) (hright : p.z r ^ k = (A.right.r i : ℂ))
    (hrel : (evalM p.σ p.z g.val).reindex (Equiv.prodComm Λ (Fin D))
      (Equiv.prodComm Λ (Fin D)) = (A.relPort pc ν c D A.left A.right).val) :
    AbsoluteGate p.σ p.z (ramp D pc A a b l r k g) ∧
      p.evalM (ramp D pc A a b l r k g).val = (A.port pc ν c D a b).val := by
  have h := hs.carries
  rw [downU_up] at h
  have habs : AbsoluteGate p.σ p.z g := by
    refine gate_absolute p h hh (fun j => (hz j).le) fun j hj => ?_
    by_cases h₀ : j = l
    · exact h₀.symm ▸ hl
    by_cases h₁ : j = r
    · exact h₁.symm ▸ hr
    simp [hm, axes, Pi.single_eq_of_ne h₀, Pi.single_eq_of_ne h₁] at hj
  obtain ⟨ha, ha'⟩ := rampRoot_absolute p l k hl
  obtain ⟨hb, hb'⟩ := rampRoot_absolute p r k hr
  exact ofRelative_eval D p pc c A a b _ _ g ν habs ha ha' hb hb'
    (by rw [eval_rampRoot, zpow_natCast]; exact hleft)
    (by rw [eval_rampRoot, zpow_natCast]; exact hright) hrel

private theorem axes_depth (W : J → ℝ) (m : ℕ) :
    depth e W (axes e l r m) = (m : ℝ) * (W l + W r) := by
  have h (j : J) : depth e W (Pi.single j (m * (e j : ℤ))) = (m : ℝ) * W j := by
    rw [depth, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
      push_cast
      field_simp
    · intro t _ ht
      simp [Pi.single_eq_of_ne ht]
    · simp
  rw [axes, depth_add_right, h l, h r, mul_add]

variable {I : Type} [Fintype I] (w : I → GrowthBudget K e)
    (hw : ∀ j, (w j).m ≤ axes e l r (1 + 3 * D))

include hw in
/-- A single budget for all ramps on a common pair of axes. A
terminal action with no poles also satisfies the same hypothesis. -/
theorem ramp_common {X : I → Type} [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] {u : ∀ j, Air J K (X j)} (hu : ∀ j, (w j).Carries (u j)) :
    (∀ j, (Finset.univ.sup w).Carries (u j)) ∧
      ∀ W : J → ℝ, 0 ≤ W →
        (Finset.univ.sup w).pit W ≤ (1 + 3 * (D : ℝ)) * (W l + W r) := by
  classical
  have h : ∀ t : Finset I, (t.sup w).m ≤ axes e l r (1 + 3 * D) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, GrowthBudget.bot_eq_zero, GrowthBudget.zero_m]
      exact add_nonneg (Pi.single_nonneg.mpr (by positivity))
        (Pi.single_nonneg.mpr (by positivity))
    | insert j t _ ih =>
      rw [Finset.sup_insert, GrowthBudget.sup_m]
      exact sup_le (hw j) ih
  refine ⟨fun j => (hu j).up (Finset.le_sup (f := w) (Finset.mem_univ j)), fun W hW => ?_⟩
  exact (depth_mono_right e hW (h Finset.univ)).trans_eq (by rw [axes_depth]; push_cast; rfl)

omit [DecidableEq J] in
/-- The terminal allowance for the pole estimate of the marking
array, on any retained day of the shared Taylor calendar. The
normalization accounts for the three extra replica levels. -/
theorem ramp_cap {κ : ℝ} {N m t : ℕ} (cal : PriceBounds.SharedOrders κ N)
    (hk : 2 ≤ κ) (ht : cal.start ≤ t) {W : J → ℝ} (hW : 0 ≤ W)
    (h : s.pit W ≤ (1 + 3 * (ScalarSteps.Calendar.width cal m t : ℝ)) * (W l + W r)) :
    VolumeComparison.tick t * (5 * s.pit W) ≤
      signal κ m * (60 * (W l + W r) / κ ^ 9) := by
  let a := cal.base t ht m
  rw [ScalarSteps.Calendar.width, dite_eq_left ht] at h
  push_cast at h
  have hκ : 0 < κ := by linarith
  have hsig := signal_pos (show 1 < κ by linarith) m
  have htr := a.taylor_upper
  rw [PriceBounds.temperature, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at htr
  have hs : (√2 : ℝ) ^ 3 ≤ 3 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hb : VolumeComparison.tick t * (2 : ℝ) ^ a.taylor ≤ 3 * signal κ m / κ ^ 9 := by
    refine htr.trans ?_
    calc
      _ = (√2) ^ 3 * signal κ m / κ ^ 9 := by rw [signal, pow_add]; ring
      _ ≤ _ := by gcongr
  have hsum := add_nonneg (hW l) (hW r)
  have h1 : (1 : ℝ) ≤ 2 ^ a.taylor := one_le_pow₀ (by norm_num)
  have hu : s.pit W ≤ 4 * (2 : ℝ) ^ a.taylor * (W l + W r) :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) hsum)
  have ht' := VolumeComparison.tick_pos t
  calc
    _ ≤ VolumeComparison.tick t * (5 * (4 * (2 : ℝ) ^ a.taylor * (W l + W r))) := by gcongr
    _ = (VolumeComparison.tick t * (2 : ℝ) ^ a.taylor) * (20 * (W l + W r)) := by ring
    _ ≤ (3 * signal κ m / κ ^ 9) * (20 * (W l + W r)) :=
      mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num) hsum)
    _ = _ := by ring

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
