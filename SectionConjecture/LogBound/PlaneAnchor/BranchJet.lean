import SectionConjecture.LogBound.PlaneAnchor.OrdinaryJet
import SectionConjecture.LogBound.PlaneAnchor.LocalSlope

/-!
# Branches above the third order neighbourhood of an abscissa

Use the vertical line and the slopes read in the two separate local
rings of the normalization. The linear test only uses the ordinate
modulo the square of the abscissa.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Polynomial

/-- Evaluate a polynomial in y with coefficients in ℂ[x]. -/
def planeEval (P : ℂ[X][X]) (z : ℂ × ℂ) : ℂ :=
  P.eval₂ (evalRingHom z.1) z.2

/-- Restricting the equation to the tangent line gives order at least three. -/
def BranchJet (P : ℂ[X][X]) (m : ℂ) : Prop :=
  X ^ 3 ∣ P.eval (C m * X)

variable {P : ℂ[X][X]} {m : ℂ}

private theorem eval_line (P : ℂ[X][X]) (m t : ℂ) :
    planeEval P (t, m * t) = (P.eval (C m * X)).eval t := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [planeEval, eval₂_add, eval_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial n a => simp only [planeEval, eval₂_monomial, coe_evalRingHom, eval_monomial,
      eval_mul, eval_pow, eval_C, eval_X]

/-- Read the vanished quadratic coefficient as an analytic line jet. -/
theorem BranchJet.tangent (h : BranchJet P m) :
    LineJet (planeEval P) 0 (1, m) 0 := by
  have ht := X_pow_dvd_iff.mp h
  apply LineJet.of_poly _ _ (ht 0 (by decide)) (ht 1 (by decide)) (ht 2 (by decide))
  intro t
  simpa [smul_eq_mul, mul_comm t m] using eval_line P m t

/-- Test only the first three coefficients of the vertical fibre. -/
def VerticalDouble (P : ℂ[X][X]) : Prop :=
  let q := P.map (evalRingHom 0)
  q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧ q.coeff 2 ≠ 0

/-- The linear coefficient in y vanishes on the vertical fibre. -/
theorem VerticalDouble.linear (h : VerticalDouble P) : X ∣ P.coeff 1 := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  simpa only [coeff_map, coe_evalRingHom] using h.2.1

/-- The vertical direction gives a nonzero quadratic coefficient. -/
theorem VerticalDouble.vertical (h : VerticalDouble P) :
    ∃ c : ℂ, LineJet (planeEval P) 0 (0, 1) c ∧ c ≠ 0 := by
  refine ⟨_, LineJet.of_poly _ ?_ h.1 h.2.1 rfl, h.2.2⟩
  intro z
  simp [planeEval, eval₂_eq_eval_map]

/-- A translated equation with a vertical double root and two
distinct finite slopes detected through the quadratic term. -/
def SplitAt (f : ℂ × ℂ → ℂ) (a : ℂ × ℂ) : Prop :=
  ∃ (P : ℂ[X][X]) (m n : ℂ), (∀ z, f (a + z) = planeEval P z) ∧
    VerticalDouble P ∧ BranchJet P m ∧ BranchJet P n ∧ m ≠ n

variable {f : ℂ × ℂ → ℂ} {a : ℂ × ℂ}

/-- Each branch can be tested in its own local domain. In particular
one of these branches can be the joining line. -/
theorem SplitAt.of_branches {A B : Type} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] (P : ℂ[X][X])
    (he : ∀ z, f (a + z) = planeEval P z) (hv : VerticalDouble P)
    (m n : ℂ) (hmn : m ≠ n)
    (φ : ℂ[X] →+* A) (hφ : φ X ≠ 0) (uφ : ¬ IsUnit (φ X))
    (y : A) (hy : φ X ^ 2 ∣ y - φ (C m * X)) (hP : P.eval₂ φ y = 0)
    (ψ : ℂ[X] →+* B) (hψ : ψ X ≠ 0) (uψ : ¬ IsUnit (ψ X))
    (z : B) (hz : ψ X ^ 2 ∣ z - ψ (C n * X)) (hQ : P.eval₂ ψ z = 0) :
    SplitAt f a :=
  ⟨P, m, n, he, hv, tangent_test φ hφ uφ P hv.linear m y hy hP,
    tangent_test ψ hψ uψ P hv.linear n z hz hQ, hmn⟩

/-- The labelled point is a critical zero, used over the moving base. -/
theorem SplitAt.critical (h : SplitAt f a) (hf : AnalyticAt ℂ f a) :
    f a = 0 ∧ fderiv ℂ f a = 0 := by
  obtain ⟨P, m, _, he, hv, hx, -, -⟩ := h
  have ht {v : ℂ × ℂ} {c : ℂ} (h : LineJet (planeEval P) 0 v c) : LineJet f a v c := by
    obtain ⟨r, hr, h₀, h₁⟩ := h
    exact ⟨r, hr, h₀, by simpa only [zero_add, he] using h₁⟩
  exact critical_of_lines hf (ht hv.vertical.choose_spec.1) (ht hx.tangent)

/-- Both Hessian tests in the translated chart, including nonverticality. -/
theorem SplitAt.transverse (h : SplitAt f a) (hf : AnalyticAt ℂ f a) :
    let H := fderiv ℂ (fderiv ℂ (fun z => f (a + z))) 0
    H (0, 1) (0, 1) ≠ 0 ∧
      H (1, 0) (1, 0) * H (0, 1) (0, 1) - H (1, 0) (0, 1) * H (0, 1) (1, 0) ≠ 0 := by
  obtain ⟨P, m, n, he, hv, hx, hy, hm⟩ := h
  have ht : AnalyticAt ℂ (fun z => f (a + z)) 0 :=
    hf.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero a)
  rw [funext he] at ht ⊢
  obtain ⟨c, hj, hc⟩ := hv.vertical
  exact hessian_of_lines ht hj hc hm hx.tangent hy.tangent

open Filter Topology

/-- Over a labelled section of the moving base the branch tests give
criticality throughout a neighbourhood and the Hessian at the chosen
point. No continuous choice of the slopes or of the local rings enters. -/
theorem along_section {S : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    {F : S × ℂ × ℂ → ℂ} {p : S} {a : S → ℂ × ℂ}
    (ha : ContinuousAt a p) (hF : AnalyticAt ℂ F (p, a p))
    (h : ∀ᶠ s in 𝓝 p, SplitAt (fun z => F (s, z)) (a s)) :
    (∀ᶠ s in 𝓝 p, F (s, a s) = 0 ∧ fderiv ℂ (fun z => F (s, z)) (a s) = 0) ∧
      let H := fderiv ℂ (fderiv ℂ (fun z => F (p, a p + z))) 0
      H (0, 1) (0, 1) ≠ 0 ∧
        H (1, 0) (1, 0) * H (0, 1) (0, 1) - H (1, 0) (0, 1) * H (0, 1) (1, 0) ≠ 0 := by
  have han : ∀ᶠ s in 𝓝 p, AnalyticAt ℂ (fun z => F (s, z)) (a s) := by
    have hcont : Tendsto (fun s => (s, a s)) (𝓝 p) (𝓝 (p, a p)) :=
      tendsto_id.prodMk_nhds ha
    filter_upwards [hcont.eventually hF.eventually_analyticAt] with s hs
    exact hs.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  refine ⟨?_, h.self_of_nhds.transverse han.self_of_nhds⟩
  filter_upwards [h, han] with s hs hsan
  exact hs.critical hsan

end SectionConjecture.LogBound.PlaneAnchor.Node
