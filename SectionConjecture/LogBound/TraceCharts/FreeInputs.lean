import SectionConjecture.LogBound.MovingGates.ArcChange
import SectionConjecture.LogBound.Specialize.Run

/-!
# Convergence of the chart inputs near the free origin

Trmark 124–145. The common and corrected arguments are polynomials
without constant term in the free variables. Near their origin the sum
of norms is small, regardless of the values of sigma and the cusp root.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates Specialize MarkedCharts Filter Topology
open scoped Classical

variable {J Z : Type} [Fintype J] [Fintype Z] {d : Axes J}
  {E : IntermediateField ℚ qbar}

/-- The sum of norms of every argument fits any prescribed depth near
a point where the free variables vanish. -/
theorem eventually_inputs (u : Axes.Inputs d E Z) (hf : ∀ i, (u.val i).support.Finite)
    (τ : qbar →+* ℂ) (R : ℝ) {z₀ : J → ℂ} (hz : ∀ j ∈ d.free, z₀ j = 0) :
    ∀ᶠ z in 𝓝 z₀, ∀ i, Absolute τ z (u.val i) ∧ termNorm τ z (u.val i) ≤ Real.exp (-R) := by
  refine eventually_all.mpr fun i => ?_
  let s := (hf i).toFinset
  have hs (a) : a ∈ s ↔ a ∈ (u.val i).support := (hf i).mem_toFinset
  have off (z : J → ℂ) (a) (ha : a ∉ s) : ‖term τ z (u.val i) a‖ = 0 := by
    rw [hs, HahnSeries.mem_support, not_not] at ha
    simp [term, ha]
  have hc : Continuous (fun z => ∑ a ∈ s, ‖term τ z (u.val i) a‖) := by
    refine continuous_finsetSum _ fun a ha => Continuous.norm (continuous_const.mul ?_)
    exact continuous_finsetProd _ fun j _ =>
      (continuous_apply j).zpow₀ _ fun _ => Or.inr (((u.valid i).supp a ((hs a).mp ha)).1 j)
  have h₀ : (∑ a ∈ s, ‖term τ z₀ (u.val i) a‖) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨-, hn, hfree⟩ := (u.valid i).supp a ((hs a).mp ha)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    change a j ≠ 0 at hj
    have hj' : j ∈ d.free := by_contra fun h => hj (hfree j h)
    rw [term, mon, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hz j hj', zero_zpow _ hj]),
      mul_zero, norm_zero]
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (h₀.trans_lt (Real.exp_pos (-R))))] with z hz'
  refine ⟨⟨fun a ha j _ => ((u.valid i).supp a ha).1 j,
    summable_of_ne_finset_zero (s := s) (off z)⟩, ?_⟩
  rw [termNorm, tsum_eq_sum (off z)]
  exact le_of_lt hz'

theorem finite_power (e : J → ℕ+) (r : J) : (Axes.power e r).support.Finite := by
  rw [Axes.power, MvPowerSeries.X_pow_eq, sew_monomial]
  exact (Set.finite_singleton _).subset HahnSeries.support_single_subset

omit [Fintype J] in
private theorem finite_sum (s : Finset ℕ) (f : ℕ → Puiseux J qbar)
    (hf : ∀ i, (f i).support.Finite) : (∑ i ∈ s, f i).support.Finite := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hf i).union ih).subset (HahnSeries.support_add_subset _ _)

theorem finite_corrected (e : J → ℕ+) (t r : J) (n : ℕ) (c : ℕ → qbar) :
    (Axes.corrected e t r n c).support.Finite := by
  rw [Axes.corrected, map_add, map_sum]
  refine Set.Finite.subset (Set.Finite.union ?_ (finite_power e r))
    (HahnSeries.support_add_subset _ _)
  refine finite_sum _ _ fun m => ?_
  rw [arc_term, sew_monomial]
  exact (Set.finite_singleton _).subset HahnSeries.support_single_subset

variable (E) (e : J → ℕ+) (δ : Z → J) (hd : ∀ i, δ i ∈ d.free)

/-- The powered independent increments at the common centre. -/
theorem eventually_common (τ : qbar →+* ℂ) (R : ℝ) {z₀ : J → ℂ}
    (hz : ∀ j ∈ d.free, z₀ j = 0) :
    let u := Axes.common E e δ hd
    ∀ᶠ z in 𝓝 z₀, ∀ i, Absolute τ z (u.val i) ∧ termNorm τ z (u.val i) ≤ Real.exp (-R) :=
  eventually_inputs _ (fun i => finite_power e (δ i)) τ R hz

open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Radial Ground

variable {F V D : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
  [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart φ V D a H L) (y : D → Small φ v U.t b)
  {A X : Type} [Fintype A] [Fintype X] (hE : ∀ x, φ x ∈ E)
  (eA : A → ℕ+) (t : A) (r : X → A) (n : ℕ) (slot : X → V)

omit [Fintype Z] [Fintype X] in
theorem finite_arc (i : X ⊕ Z) :
    ((Axes.arc U w c P y E eA e t r n slot δ hE hd).val i).support.Finite := by
  cases i with
  | inl i => exact finite_corrected _ _ _ _ _
  | inr i => exact finite_power _ _

/-- At the arc centre this includes the time polynomial with its
additive correction as well as the common increments. -/
theorem eventually_arc (τ : qbar →+* ℂ) (R : ℝ) {z₀ : A ⊕ J → ℂ}
    (hz : ∀ j ∈ (d.right A).free, z₀ j = 0) :
    let u := Axes.arc U w c P y E eA e t r n slot δ hE hd
    ∀ᶠ z in 𝓝 z₀, ∀ i, Absolute τ z (u.val i) ∧ termNorm τ z (u.val i) ≤ Real.exp (-R) := by
  intro u
  apply eventually_inputs u _ τ R hz
  exact finite_arc E e δ hd U w c P y hE eA t r n slot

end SectionConjecture.LogBound.TraceCharts
