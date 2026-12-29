import SectionConjecture.LogBound.PlaneAnchor.NodeChart
import SectionConjecture.LogBound.PlaneAnchor.NodalForm
import SectionConjecture.LogBound.PlaneAnchor.PlanePartials
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial
open scoped ContDiff

private def affineChart : ℂ × ℂ → Fin 3 → ℂ := fun z => ![z.2, 1, z.1]

private def affineChartLinear : (ℂ × ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℂ ℂ ℂ, 0, ContinuousLinearMap.fst ℂ ℂ ℂ]

private theorem affineChart_eq : affineChart = fun z => affineChartLinear z + ![0, 1, 0] := by
  funext z i
  fin_cases i <;> simp [affineChart, affineChartLinear]

private theorem affineEval_smooth (F : MvPolynomial (Fin 3) ℂ) :
    ContDiff ℂ ω (fun z : ℂ × ℂ => eval ![z.2, 1, z.1] F) := by
  change ContDiff ℂ ω (fun z => eval (affineChart z) F)
  have hchart : ContDiff ℂ ω affineChart := by
    rw [affineChart_eq]
    exact affineChartLinear.contDiff.add contDiff_const
  simpa only [Function.comp_def, aeval_eq_eval] using
    (OAI.NumberTheory.Transcendence.PolyImplicit.contDiff_aeval F).comp hchart

private theorem affineEval_partials (F : MvPolynomial (Fin 3) ℂ) (z : ℂ × ℂ) :
    fderiv ℂ (fun u : ℂ × ℂ => eval ![u.2, 1, u.1] F) z (1, 0) =
        eval ![z.2, 1, z.1] (pderiv 2 F) ∧
      fderiv ℂ (fun u : ℂ × ℂ => eval ![u.2, 1, u.1] F) z (0, 1) =
        eval ![z.2, 1, z.1] (pderiv 0 F) := by
  have hchart : HasFDerivAt affineChart affineChartLinear z := by
    rw [affineChart_eq]
    exact affineChartLinear.hasFDerivAt.add_const _
  have hF : DifferentiableAt ℂ (fun v : Fin 3 → ℂ => aeval v F) (affineChart z) :=
    (OAI.NumberTheory.Transcendence.PolyImplicit.contDiff_aeval (n := 1) F).differentiable
      (by simp) _
  have h := (hF.hasFDerivAt.comp z hchart).fderiv
  have hx : affineChartLinear (1, 0) = Pi.single 2 1 := by
    funext i
    fin_cases i <;> simp [affineChartLinear]
  have hy : affineChartLinear (0, 1) = Pi.single 0 1 := by
    funext i
    fin_cases i <;> simp [affineChartLinear]
  change fderiv ℂ ((fun v => aeval v F) ∘ affineChart) z (1, 0) =
        aeval (affineChart z) (pderiv 2 F) ∧
      fderiv ℂ ((fun v => aeval v F) ∘ affineChart) z (0, 1) =
        aeval (affineChart z) (pderiv 0 F)
  rw [h]
  simpa only [ContinuousLinearMap.comp_apply, hx, hy] using
    And.intro
      (OAI.NumberTheory.Transcendence.PolyImplicit.fderiv_aeval_single F (affineChart z) 2)
      (OAI.NumberTheory.Transcendence.PolyImplicit.fderiv_aeval_single F (affineChart z) 0)

/-- The algebraic node test on the homogeneous equation gives the
analytic critical point and transverse Hessian in the affine coordinates. -/
theorem nodal_jet (F : MvPolynomial (Fin 3) ℂ) (x y : ℂ)
    (hx : eval ![y, 1, x] (pderiv 2 F) = 0)
    (hy : eval ![y, 1, x] (pderiv 0 F) = 0)
    (hyy : eval ![y, 1, x] (pderiv 0 (pderiv 0 F)) ≠ 0)
    (hdet : eval ![y, 1, x] (pderiv 0 (pderiv 0 F)) *
        eval ![y, 1, x] (pderiv 2 (pderiv 2 F)) -
        (eval ![y, 1, x] (pderiv 0 (pderiv 2 F))) ^ 2 ≠ 0) :
    let f := fun z : ℂ × ℂ => eval ![z.2, 1, z.1] F
    fderiv ℂ f (x, y) = 0 ∧ Node.ordinary (fun z => f ((x, y) + z)) := by
  intro f
  have hf : ContDiff ℂ ω f := affineEval_smooth F
  have hdf (z : ℂ × ℂ) : DifferentiableAt ℂ (fderiv ℂ f) z :=
    (hf.analyticOnNhd z (Set.mem_univ _)).fderiv.differentiableAt
  have dx : (fun z => fderiv ℂ f z (1, 0)) =
      fun z => eval ![z.2, 1, z.1] (pderiv 2 F) := funext fun z => (affineEval_partials F z).1
  have dy : (fun z => fderiv ℂ f z (0, 1)) =
      fun z => eval ![z.2, 1, z.1] (pderiv 0 F) := funext fun z => (affineEval_partials F z).2
  refine ⟨?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro z
    have hz : z = z.1 • ((1, 0) : ℂ × ℂ) + z.2 • ((0, 1) : ℂ × ℂ) := by
      ext <;> simp
    have hx' : fderiv ℂ f (x, y) (1, 0) = 0 := (congrFun dx (x, y)).trans hx
    have hy' : fderiv ℂ f (x, y) (0, 1) = 0 := (congrFun dy (x, y)).trans hy
    conv_lhs => rw [hz, map_add, map_smul, map_smul, hx', hy']
    simp
  · have heq : fderiv ℂ (fun z => f ((x, y) + z)) = fun z => fderiv ℂ f ((x, y) + z) :=
      funext fun _ => fderiv_comp_add_left (x, y)
    have hH : fderiv ℂ (fderiv ℂ (fun z => f ((x, y) + z))) 0 =
        fderiv ℂ (fderiv ℂ f) (x, y) := by
      rw [heq, fderiv_comp_add_left, add_zero]
    have evalH (v w : ℂ × ℂ) : fderiv ℂ (fderiv ℂ f) (x, y) v w =
        fderiv ℂ (fun z => fderiv ℂ f z w) (x, y) v := by
      let evaluate := ContinuousLinearMap.apply ℂ ℂ w
      change _ = fderiv ℂ (fun z => evaluate (fderiv ℂ f z)) (x, y) v
      rw [fderiv_fun_comp (x, y) evaluate.differentiableAt (hdf _), evaluate.fderiv]
      rfl
    have entryXX : fderiv ℂ (fderiv ℂ f) (x, y) (1, 0) (1, 0) =
        eval ![y, 1, x] (pderiv 2 (pderiv 2 F)) := by
      rw [evalH, dx]
      exact (affineEval_partials (pderiv 2 F) (x, y)).1
    have entryYY : fderiv ℂ (fderiv ℂ f) (x, y) (0, 1) (0, 1) =
        eval ![y, 1, x] (pderiv 0 (pderiv 0 F)) := by
      rw [evalH, dy]
      exact (affineEval_partials (pderiv 0 F) (x, y)).2
    have entryYX : fderiv ℂ (fderiv ℂ f) (x, y) (0, 1) (1, 0) =
        eval ![y, 1, x] (pderiv 0 (pderiv 2 F)) := by
      rw [evalH, dx]
      exact (affineEval_partials (pderiv 2 F) (x, y)).2
    have hsymm := (hf.contDiffAt (x := (x, y))).isSymmSndFDerivAt_of_omega.eq (1, 0) (0, 1)
    rw [Node.ordinary, hH, hsymm, entryXX, entryYY, entryYX, ← pow_two, mul_comm]
    exact ⟨hyy, hdet⟩

/-- At every finite point outside the labelled nodes the vertical
analytic derivative is nonzero. This is the smoothness test for
subdividing the exterior legs in trperiod, Lemma `lem:gen`. -/
theorem NodalForm.regular_off {d : ℕ} {N : Type} {a : Terms d → ℂ} {v : N → Fin 3 → ℂ}
    (h : NodalForm a v) (z : ℂ × ℂ) (hz : eval ![z.2, 1, z.1] (form a) = 0)
    (hoff : z ∉ Set.range (fun i => (v i 2, v i 0))) :
    fderiv ℂ (fun u : ℂ × ℂ => eval ![u.2, 1, u.1] (form a)) z ≠ 0 := by
  intro zero
  obtain ⟨dx, dy⟩ := affineEval_partials (form a) z
  rw [zero, ContinuousLinearMap.zero_apply] at dx dy
  obtain ⟨i, hi⟩ := h.off _ _ hz dy.symm dx.symm
  exact hoff ⟨i, by rw [hi]; rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
