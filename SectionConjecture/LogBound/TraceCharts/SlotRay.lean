import SectionConjecture.LogBound.LocalSplitting.ReceiverArguments

/-!
# The mixed chart increments on an ordinary ray

Trperiod 981–1013. On the common side the left variables are frozen.
On the arc they read the designated truncations with their errors,
relative to the centre. Both right slots use the same powered variables.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Radial Ground LocalSplitting.Receiver
open scoped Classical

variable {J : Type} [Fintype J] (τ : qbar →+* ℂ)

section Power

variable (x : J → ℂ) (e : J → ℕ+)

/-- Scaling the roots by a common parameter raises it separately
to the winding of each slot. -/
theorem power_ray (z : ℂ) (j : J) :
    eval τ (z • x) (Axes.power e j) = z ^ (e j : ℕ) * x j ^ (e j : ℕ) := by
  rw [Axes.power, MvPowerSeries.X_pow_eq, sew_monomial, eval_single,
    Sew.mon_extend_single, map_one, one_mul, Pi.smul_apply, smul_eq_mul, mul_pow]

/-- The corrected argument as a polynomial of the ray parameter. -/
theorem corrected_ray (t r : J) (n : ℕ) (a : ℕ → qbar) (z : ℂ) :
    eval τ (z • x) (Axes.corrected e t r n a) =
      (∑ m ∈ Finset.range (n + 1), τ (a m) * (z ^ (e t : ℕ) * x t ^ (e t : ℕ)) ^ m) +
        z ^ (e r : ℕ) * x r ^ (e r : ℕ) := by
  have h (j : J) : (z • x) (Function.Embedding.refl J j) ^ (e j : ℕ) =
      z ^ (e j : ℕ) * x j ^ (e j : ℕ) := mul_pow _ _ _
  have he := eval_arc (Function.Embedding.refl J) τ (z • x) t r (e t) (e r) n a (h t) (h r)
  rw [rename_refl] at he
  exact he

theorem analyticAt_corrected_ray (t r : J) (n : ℕ) (a : ℕ → qbar) (z : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => eval τ (s • x) (Axes.corrected e t r n a)) z := by
  simp_rw [corrected_ray]
  refine AnalyticAt.add (Finset.analyticAt_fun_sum _ fun m _ => ?_)
    ((analyticAt_id.pow _).mul analyticAt_const)
  exact analyticAt_const.mul (((analyticAt_id.pow _).mul analyticAt_const).pow m)

theorem corrected_ray_zero (t r : J) (n : ℕ) (a : ℕ → qbar) (ha : a 0 = 0) :
    eval τ ((0 : ℂ) • x) (Axes.corrected e t r n a) = 0 := by
  rw [corrected_ray, zero_pow (e t).ne_zero, zero_mul, zero_pow (e r).ne_zero,
    zero_mul, add_zero]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m = 0
  · simp [hm, ha]
  · rw [zero_pow hm, mul_zero]

end Power

variable {X I : Type} {d : Axes J} (E : IntermediateField ℚ qbar)
  (e : J → ℕ+) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)

/-- The common chart introduces no left increment. -/
theorem common_slot_left (x : J → ℂ) (z : ℂ) (i : X) :
    (freeze (.inl i)).elim 0 (fun j => eval τ (z • x) ((Axes.common E e δ hd).val j)) = 0 :=
  rfl

theorem common_slot_right (x : J → ℂ) (z : ℂ) (i : I) :
    (freeze (.inr i : X ⊕ I)).elim 0 (fun j =>
      eval τ (z • x) ((Axes.common E e δ hd).val j)) =
      z ^ (e (δ i) : ℕ) * x (δ i) ^ (e (δ i) : ℕ) :=
  power_ray τ x e z (δ i)

variable {F V D : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
  [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart φ V D a H L) (y : D → Small φ v U.t b)
  {A : Type} [Fintype A] (hE : ∀ x, φ x ∈ E)
  (eA : A → ℕ+) (t : A) (r : X → A) (n : ℕ) (slot : X → V) (x : A ⊕ J → ℂ)

local notation "arg" => Axes.arc U w c P y E eA e t r n slot δ hE hd

/-- A left arc slot reads the original truncated coordinate plus its
powered error, less the value at the centre. -/
theorem arc_slot_left (z : ℂ) (i : X) :
    (some (.inl i : X ⊕ I)).elim 0 (fun j => eval τ (z • x) ((arg).val j)) =
      (PowerSeries.trunc (n + 1) (U.arc w c P y (slot i))).eval₂ (τ.comp φ)
        (z ^ (eA t : ℕ) * x (.inl t) ^ (eA t : ℕ)) +
        z ^ (eA (r i) : ℕ) * x (.inl (r i)) ^ (eA (r i) : ℕ) - τ (φ (P.center (slot i))) := by
  refine U.eval_corrected w c P y (Sum.elim eA e) (.inl t) (.inl (r i)) n τ (z • x)
    (slot i) _ _ (mul_pow z (x (.inl t)) (eA t : ℕ)) ?_
  rw [add_sub_cancel_left]
  exact mul_pow _ _ _

theorem arc_slot_right (z : ℂ) (i : I) :
    (some (.inr i : X ⊕ I)).elim 0 (fun j => eval τ (z • x) ((arg).val j)) =
      z ^ (e (δ i) : ℕ) * x (.inr (δ i)) ^ (e (δ i) : ℕ) :=
  power_ray τ x (Sum.elim eA e) z (.inr (δ i))

/-- The full tuple used for the left étale branch is entire and starts
at zero, at every truncation and for every choice of error roots. -/
theorem arc_left_ray [Fintype X] :
    let f := fun (z : ℂ) (i : X) => (some (.inl i : X ⊕ I)).elim 0
      (fun j => eval τ (z • x) ((arg).val j))
    (∀ z, AnalyticAt ℂ f z) ∧ f 0 = 0 := by
  refine ⟨fun z => analyticAt_pi_iff.mpr fun i => ?_, funext fun i => ?_⟩
  · exact analyticAt_corrected_ray τ x (Sum.elim eA e) (.inl t) (.inl (r i)) n
      (U.increment w c P y (slot i)) z
  · exact corrected_ray_zero τ x (Sum.elim eA e) (.inl t) (.inl (r i)) n _
      (U.increment_zero w c P y (slot i))

end SectionConjecture.LogBound.TraceCharts
