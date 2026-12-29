import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Uniform approximation on the shifted diameters of the generating line. -/

set_option autoImplicit false
noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ]

/-- Uniform polynomial approximation on a real diameter, with coefficients
in the dense ground field and argument measured from the origin. -/
theorem interval_approx (dense : DenseRange (algebraMap E ℂ)) (a : ℝ)
    (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc (-2 : ℝ) 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : E[X], ∀ s : ℝ, s ∈ Set.Icc (-2 : ℝ) 2 →
      ‖aeval ((a : ℂ) + s) P - f s‖ < ε := by
  let K := Set.Icc (-2 : ℝ) 2
  let g : C(K, ℂ) := ⟨fun x => (a : ℂ) + (x : ℝ), by fun_prop⟩
  let T := (aeval (R := E) g).range
  let S := T.topologicalClosure
  have closed : IsClosed (S : Set C(K, ℂ)) := T.isClosed_topologicalClosure
  have constants (c : ℂ) : ContinuousMap.const K c ∈ S := by
    refine dense.induction_on (p := fun z => ContinuousMap.const K z ∈ S) c
      (closed.preimage ContinuousMap.continuous_const') ?_
    intro r
    exact S.algebraMap_mem r
  let lift : C(K, ℝ) →ₐ[ℝ] C(K, ℂ) :=
    Complex.ofRealAm.compLeftContinuous ℝ Complex.continuous_ofReal
  have real (h : C(K, ℝ)) : lift h ∈ S := by
    have cont : Continuous lift := ContinuousMap.continuous_postcomp
      (⟨Complex.ofReal, Complex.continuous_ofReal⟩ : C(ℝ, ℂ))
    refine closure_minimal (s := (polynomialFunctions K : Set C(K, ℝ)))
      ?_ (closed.preimage cont) (continuousMap_mem_polynomialFunctions_closure _ _ h)
    intro p hp
    change lift p ∈ S
    rw [SetLike.mem_coe, polynomialFunctions.eq_adjoin_X] at hp
    induction hp using Algebra.adjoin_induction with
    | mem z hz =>
      obtain rfl := Set.mem_singleton_iff.mp hz
      have hg : g ∈ S := T.le_topologicalClosure ⟨X, aeval_X g⟩
      have hid : lift (toContinuousMapOnAlgHom K X) = g - ContinuousMap.const K (a : ℂ) := by
        ext x
        change ((X.eval (x : ℝ) : ℝ) : ℂ) = (a : ℂ) + (x : ℝ) - a
        simp
      rw [hid]
      exact S.sub_mem hg (constants _)
    | algebraMap r => exact constants r
    | add _ _ _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul _ _ _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
  let F : C(K, ℂ) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let u : C(K, ℝ) := ⟨fun x => (F x).re, by fun_prop⟩
  let v : C(K, ℝ) := ⟨fun x => (F x).im, by fun_prop⟩
  have hF : F ∈ closure (T : Set C(K, ℂ)) := by
    have heq : F = lift u + lift v * ContinuousMap.const K Complex.I :=
      ContinuousMap.ext fun x => (Complex.re_add_im (F x)).symm
    rw [heq]
    exact S.add_mem (real u) (S.mul_mem (real v) (constants _))
  obtain ⟨q, ⟨P, rfl⟩, hP⟩ := Metric.mem_closure_iff.mp hF ε hε
  rw [dist_comm, dist_eq_norm, ContinuousMap.norm_lt_iff _ hε] at hP
  refine ⟨P, fun s hs => ?_⟩
  let x : K := ⟨s, hs⟩
  change ‖aeval (ContinuousMap.evalAlgHom E ℂ x g) P - F x‖ < ε
  rw [aeval_algHom_apply]
  exact hP x

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
