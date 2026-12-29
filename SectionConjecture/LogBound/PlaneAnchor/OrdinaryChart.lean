import SectionConjecture.LogBound.PlaneAnchor.BranchJet
import SectionConjecture.LogBound.PlaneAnchor.NodalForm
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian

/-! # Ordinary projective nodes from affine branch jets

Read the derivatives of the normalized chart at the labelled point,
then use homogeneity to change the representative.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial
open scoped ContDiff

/-- The linear part of the affine chart in coordinates `![y, z, x]`. -/
private def chartLinear : (ℂ × ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℂ ℂ ℂ, 0,
    ContinuousLinearMap.fst ℂ ℂ ℂ]

private theorem chart_add_linear (p z : ℂ × ℂ) :
    ![(p + z).2, 1, (p + z).1] = ![p.2, 1, p.1] + chartLinear z := by
  ext i
  fin_cases i <;> simp [chartLinear]

private theorem analyticAt_eval_chart (F : MvPolynomial (Fin 3) ℂ)
    (q : Fin 3 → ℂ) (z : ℂ × ℂ) :
    AnalyticAt ℂ (fun w => eval (q + chartLinear w) F) z := by
  have ha : AnalyticAt ℂ (fun w : Fin 3 → ℂ => eval w F) (q + chartLinear z) := by
    simpa only [aeval_eq_eval] using
      (OAI.NumberTheory.Transcendence.PolyImplicit.contDiff_aeval
        (K := ℂ) (n := ω) F).analyticOnNhd _ (Set.mem_univ _)
  have hq : AnalyticAt ℂ (fun _ : ℂ × ℂ => q) z := analyticAt_const
  exact ha.comp (f := fun w => q + chartLinear w) (hq.add (chartLinear.analyticAt z))

private theorem fderiv_eval_chart (F : MvPolynomial (Fin 3) ℂ)
    (q : Fin 3 → ℂ) (z v : ℂ × ℂ) (i : Fin 3)
    (hv : chartLinear v = Pi.single i 1) :
    fderiv ℂ (fun w => eval (q + chartLinear w) F) z v =
      eval (q + chartLinear z) (pderiv i F) := by
  have hF : DifferentiableAt ℂ (fun w : Fin 3 → ℂ => eval w F) (q + chartLinear z) := by
    simpa only [aeval_eq_eval] using
      (OAI.NumberTheory.Transcendence.PolyImplicit.contDiff_aeval
        (K := ℂ) (n := 1) F).differentiable (by simp) (q + chartLinear z)
  have hc : HasFDerivAt (fun w => q + chartLinear w) chartLinear z :=
    chartLinear.hasFDerivAt.const_add q
  change fderiv ℂ ((fun t : Fin 3 → ℂ => eval t F) ∘ fun w => q + chartLinear w) z v = _
  rw [(hF.hasFDerivAt.comp z hc).fderiv, ContinuousLinearMap.comp_apply, hv]
  simpa only [aeval_eq_eval] using
    OAI.NumberTheory.Transcendence.PolyImplicit.fderiv_aeval_single F (q + chartLinear z) i

private theorem second_fderiv_eval_chart (F : MvPolynomial (Fin 3) ℂ)
    (q : Fin 3 → ℂ) (v w : ℂ × ℂ) (i j : Fin 3)
    (hv : chartLinear v = Pi.single i 1) (hw : chartLinear w = Pi.single j 1) :
    fderiv ℂ (fderiv ℂ (fun z => eval (q + chartLinear z) F)) 0 v w =
      eval q (pderiv i (pderiv j F)) := by
  have hfun : (fun z => fderiv ℂ (fun t => eval (q + chartLinear t) F) z w) =
      fun z => eval (q + chartLinear z) (pderiv j F) :=
    funext fun z => fderiv_eval_chart F q z w j hw
  have happly := (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp (0 : ℂ × ℂ)
    ((analyticAt_eval_chart F q 0).fderiv.differentiableAt.hasFDerivAt)
  have hval := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L v) happly.fderiv
  change fderiv ℂ (fun z => fderiv ℂ (fun t => eval (q + chartLinear t) F) z w) 0 v = _ at hval
  rw [hfun, fderiv_eval_chart (pderiv j F) q 0 v i hv] at hval
  simpa using hval.symm

private theorem eval_units_smul_of_homogeneous {F : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hF : F.IsHomogeneous n) (q : Fin 3 → ℂ) (u : ℂˣ) :
    eval (u • q) F = (u : ℂ) ^ n * eval q F :=
  PSpace.hom_eval_scale hF (eval (u • q)) (eval q) (u : ℂ) (by simp)
    (by intro i; simp [Units.smul_def, smul_eq_mul])

/-- The two affine branch tests give the conditions of an ordinary projective node. -/
theorem ordinaryAt_of_splitAt {d : ℕ} (a : Terms d → ℂ) (p : ℂ × ℂ) (u : ℂˣ)
    (h : Node.SplitAt (fun z : ℂ × ℂ => MvPolynomial.eval ![z.2, 1, z.1] (form a)) p) :
    ordinaryAt (form a) (u • ![p.2, 1, p.1]) := by
  let F := form a
  let q : Fin 3 → ℂ := ![p.2, 1, p.1]
  let f : ℂ × ℂ → ℂ := fun z => eval (q + chartLinear z) F
  have hy : chartLinear (0, 1) = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [chartLinear]
  have hx : chartLinear (1, 0) = Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp [chartLinear]
  have hsplit : Node.SplitAt f 0 := by
    obtain ⟨P, m, n, he, hv, hm, hn, hmn⟩ := h
    refine ⟨P, m, n, fun z => ?_, hv, hm, hn, hmn⟩
    simpa only [f, q, F, zero_add, chart_add_linear] using he z
  have han : AnalyticAt ℂ f 0 := analyticAt_eval_chart F q 0
  obtain ⟨h₀, hcrit⟩ := hsplit.critical han
  have hzero : eval q F = 0 := by simpa [f] using h₀
  have hpartial (i : Fin 3) (v : ℂ × ℂ) (hv : chartLinear v = Pi.single i 1) :
      eval q (pderiv i F) = 0 := by
    have hc := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L v) hcrit
    change fderiv ℂ (fun z => eval (q + chartLinear z) F) 0 v = _ at hc
    rw [fderiv_eval_chart F q 0 v i hv] at hc
    simpa using hc
  have htrans := hsplit.transverse han
  simp only [zero_add] at htrans
  have hsym := han.contDiffAt.isSymmSndFDerivAt_of_omega ((1, 0) : ℂ × ℂ) (0, 1)
  change fderiv ℂ (fderiv ℂ f) 0 (1, 0) (0, 1) =
    fderiv ℂ (fderiv ℂ f) 0 (0, 1) (1, 0) at hsym
  rw [hsym] at htrans
  change let H := fderiv ℂ (fderiv ℂ (fun z => eval (q + chartLinear z) F)) 0
    H (0, 1) (0, 1) ≠ 0 ∧
      H (1, 0) (1, 0) * H (0, 1) (0, 1) - H (0, 1) (1, 0) * H (0, 1) (1, 0) ≠ 0 at htrans
  dsimp only at htrans
  rw [second_fderiv_eval_chart F q (0, 1) (0, 1) 0 0 hy hy,
    second_fderiv_eval_chart F q (1, 0) (1, 0) 2 2 hx hx,
    second_fderiv_eval_chart F q (0, 1) (1, 0) 0 2 hy hx, ← pow_two, mul_comm] at htrans
  have hhom : F.IsHomogeneous d := homogeneous a
  have hhom₁ (i : Fin 3) : (pderiv i F).IsHomogeneous (d - 1) := hhom.pderiv
  have hhom₂ (i j : Fin 3) :
      (pderiv i (pderiv j F)).IsHomogeneous (d - 1 - 1) := (hhom₁ j).pderiv
  have hu : (u : ℂ) ^ (d - 1 - 1) ≠ 0 := pow_ne_zero _ u.ne_zero
  have hdet :
      eval (u • q) (pderiv 0 (pderiv 0 F)) * eval (u • q) (pderiv 2 (pderiv 2 F)) -
        eval (u • q) (pderiv 0 (pderiv 2 F)) ^ 2 ≠ 0 := by
    rw [eval_units_smul_of_homogeneous (hhom₂ 0 0), eval_units_smul_of_homogeneous (hhom₂ 2 2),
      eval_units_smul_of_homogeneous (hhom₂ 0 2)]
    convert mul_ne_zero (pow_ne_zero 2 hu) htrans.2 using 1
    ring
  exact ⟨by rw [eval_units_smul_of_homogeneous hhom, hzero, mul_zero],
    by rw [eval_units_smul_of_homogeneous (hhom₁ 0), hpartial 0 (0, 1) hy, mul_zero],
    by rw [eval_units_smul_of_homogeneous (hhom₁ 2), hpartial 2 (1, 0) hx, mul_zero],
    by
      change eval (u • q) (pderiv 0 (pderiv 0 F)) ≠ 0
      rw [eval_units_smul_of_homogeneous (hhom₂ 0 0)]
      exact mul_ne_zero hu htrans.1,
    hdet⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
