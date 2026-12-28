import SectionConjecture.LogBound.TraceCharts.PoweredRadius
import SectionConjecture.LogBound.TraceCharts.SlotRay

/-!
# The two physical arguments on an arc disk

Trperiod 981–1013. The truncation and error ray and the independent
perturbation ray are both holomorphic. The same depth test bounds
both displacement vectors, in their original and ground slot orders.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Radial Ground LocalSplitting Specialize Filter Topology Metric
open Real (exp exp_pos)
open scoped Classical

variable {J : Type} [Fintype J]


/-- Bounds before evaluation give the corresponding bound on every
evaluated coordinate. -/
theorem within_norm {I : Type} {d : Axes J} {E : IntermediateField ℚ qbar}
    {x : J → ℂ} {u : Axes.Inputs d E I} {R : ℝ} (τ : qbar →+* ℂ)
    (h : Within (Emb.ofCompleted none τ) x u R) (i : I) :
    ‖eval τ x (u.val i)‖ ≤ exp (-R) := by
  unfold Within at h
  rw [Emb.cHom_ofCompleted] at h
  exact (norm_tsum_le_tsum_norm (h i).1.summable).trans (h i).2

omit [Fintype J] in
private theorem hold_self (d : Axes J) (x : J → ℂ) :
    holdSample d (x d.sigma) (x d.cusp) x = x := by
  funext j
  unfold holdSample
  split_ifs with h h <;> simp_all

variable {F V D : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
  [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart φ V D a H L) (y : D → Small φ v U.t b)

variable {A X I : Type} [Fintype A] {d : Axes J} (E : IntermediateField ℚ qbar)
  (hE : ∀ x, φ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+) (t : A) (r : X → A)
  (n : ℕ) (slot : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)

local notation "args" => Axes.arc U w c P y E eA e t r n slot δ hE hd

/-- The left inverse and the ground displacement can use the same
strict depth threshold. The disk works for all angles. -/
theorem arc_pair_disk [Fintype X] {g : ℕ} (j : I ≃ Fin g)
    (hL : 0 ≤ L) (R : ℝ) (S : A ⊕ J → ℝ)
    (ht : arcDepth (archRate p c (U.rate D L)) R < S (.inl t))
    (hr : ∀ i, arcDepth (archRate p c (U.rate D L)) R < S (.inl (r i)))
    (hδ : ∀ i, arcDepth (archRate p c (U.rate D L)) R < S (.inr (δ i))) :
    ∃ ρ > 1, ∀ τ : qbar →+* ℂ, ∀ θ : A ⊕ J → Circle,
      let x := tint (Sum.elim eA e) S θ
      let f := fun (z : ℂ) (i : X) => eval τ (z • x) ((args).val (.inl i))
      let Δ := fun (z : ℂ) (i : Fin g) => eval τ (z • x) ((args).val (.inr (j.symm i)))
      Differentiable ℂ f ∧ Differentiable ℂ Δ ∧ f 0 = 0 ∧ Δ 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) ρ, ‖f z‖ ≤ exp (-R) ∧ ‖Δ z‖ ≤ exp (-R) := by
  obtain ⟨ρ, hρ, h⟩ := arc_within_disk U w c P y E hE eA e t r n slot δ hd hL R S ht hr hδ
  refine ⟨ρ, hρ, ?_⟩
  intro τ θ x f Δ
  have hf := arc_left_ray τ E e δ hd U w c P y hE eA t r n slot x
  have hΔ (z : ℂ) (i : Fin g) :
      Δ z i = z ^ (e (δ (j.symm i)) : ℕ) * x (.inr (δ (j.symm i))) ^ (e (δ (j.symm i)) : ℕ) :=
    power_ray τ x (Sum.elim eA e) z (.inr (δ (j.symm i)))
  refine ⟨fun z => (hf.1 z).differentiableAt, ?_, hf.2, ?_, ?_⟩
  · refine differentiable_pi.mpr fun i => ?_
    simp_rw [hΔ]
    fun_prop
  · funext i
    rw [hΔ, zero_pow (PNat.ne_zero _), zero_mul]
    rfl
  · intro z hz
    let a := d.right A
    have hw := h τ θ ((z • x) a.sigma) ((z • x) a.cusp) z hz
    change Within (Emb.ofCompleted none τ)
      (holdSample a ((z • x) a.sigma) ((z • x) a.cusp) (z • x)) _ R at hw
    rw [hold_self] at hw
    exact ⟨(pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun i => within_norm τ hw (.inl i),
      (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun i => within_norm τ hw (.inr (j.symm i))⟩

end SectionConjecture.LogBound.TraceCharts
