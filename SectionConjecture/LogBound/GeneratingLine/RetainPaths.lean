import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring
import SectionConjecture.LogBound.GeneratingLine.Pullback

/-! Keeping the generating paths under small perturbations of the numerator. -/

set_option autoImplicit false
noncomputable section
open scoped unitInterval Topology
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]
    {c v : ι → E}

private theorem avoid_test (dense : DenseRange (algebraMap E ℂ))
    (T : MvPolynomial ι ℂ) (ht : T ≠ 0) {q : (ι → ℂ) → Prop}
    (hq : ∀ᶠ x in 𝓝 (0 : ι → ℂ), q x) :
    ∃ a : ι → E, MvPolynomial.eval (algebraMap E ℂ ∘ a) T ≠ 0 ∧
      q (algebraMap E ℂ ∘ a) := by
  obtain ⟨r, hr, hrq⟩ := Metric.mem_nhds_iff.mp hq
  let s := Metric.ball (0 : ℂ) r ∩ Set.range (algebraMap E ℂ)
  have hs : s.Infinite := by
    intro fin
    have h : Metric.ball (0 : ℂ) r ⊆ closure s :=
      Dense.open_subset_closure_inter dense Metric.isOpen_ball
    rw [fin.isClosed.closure_eq] at h
    exact infinite_of_mem_nhds (0 : ℂ) (Filter.mem_of_superset (Metric.ball_mem_nhds _ hr) h) fin
  by_contra h
  apply ht
  refine MvPolynomial.funext_set (fun _ => s) (fun _ => hs) fun x hx => ?_
  choose a ha using (fun i => (hx i (Set.mem_univ i)).2)
  have he : algebraMap E ℂ ∘ a = x := funext ha
  have hqx : q x := by
    apply hrq
    rw [ball_pi _ hr]
    exact fun i hi => (hx i hi).1
  rw [map_zero]
  by_contra hne
  exact h ⟨a, by rwa [he], by rwa [he]⟩

omit [Fintype ι] in
private theorem perturb_eval (P : Formula c v) (m : ℕ) (a : ι → E)
    (b : ι → ℂ) (w : ℂ) :
    (P.perturb m a).atPoint b w = P.atPoint b w +
      (w^2 * (w - 1) * w^m / aeval w P.D) • (algebraMap E ℂ ∘ a) := by
  funext i
  simp only [Formula.perturb, Formula.atPoint, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply, map_add, map_mul, map_sub, map_pow, map_one,
    aeval_X, aeval_C]
  ring

/-- Retain the prescribed paths while imposing any finite conjunction
of nonzero polynomial tests on the perturbation coefficients. -/
theorem retain_paths (dense : DenseRange (algebraMap E ℂ))
    {J : Type} [Finite J] {K : Set (ι → ℂ)} (hc : IsCompact K)
    {γ : J → Path (algebraMap E ℂ ∘ c) (algebraMap E ℂ ∘ c)} {δ : ℝ}
    (P : Formula c v) (hp : Shadows P K γ δ)
    (m : ℕ) (T : MvPolynomial ι ℂ) (ht : T ≠ 0) :
    ∃ a : ι → E, MvPolynomial.eval (algebraMap E ℂ ∘ a) T ≠ 0 ∧
      Shadows (P.perturb m a) K γ δ := by
  unfold Shadows at hp
  choose w u hu using hp
  let error (j : J) (a : ι → ℂ) (x : I × (ι → ℂ)) :=
    ‖P.atPoint x.2 (w j x.1) +
      ((w j x.1)^2 * (w j x.1 - 1) * (w j x.1)^m / aeval (w j x.1) P.D) • a -
      γ j (u j x.1)‖
  have bound : ∀ᶠ a in 𝓝 (0 : ι → ℂ), ∀ j, ∀ x ∈ Set.univ ×ˢ K,
      error j a x < δ := by
    refine Filter.eventually_all.mpr fun j => ?_
    have hD (t : I) : aeval (w j t) P.D ≠ 0 := ((hu j).2.2 t).2.1
    have cont : Continuous (fun y : (ι → ℂ) × I × (ι → ℂ) => error j y.1 y.2) := by
      unfold error Formula.atPoint
      fun_prop (disch := exact fun _ => hD _)
    refine (isCompact_univ.prod hc).eventually_forall_of_forall_eventually ?_
    intro x hx
    apply (isOpen_lt cont continuous_const).mem_nhds
    change error j 0 x < δ
    simpa only [error, smul_zero, add_zero] using ((hu j).2.2 x.1).2.2 x.2 hx.2
  obtain ⟨a, ha, he⟩ := avoid_test dense T ht bound
  refine ⟨a, ha, fun j => ⟨w j, u j, (hu j).1, (hu j).2.1, fun t => ?_⟩⟩
  obtain ⟨hw, hD, -⟩ := (hu j).2.2 t
  refine ⟨hw, hD, fun b hb => ?_⟩
  rw [perturb_eval]
  exact he j (t, b) ⟨Set.mem_univ _, hb⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
