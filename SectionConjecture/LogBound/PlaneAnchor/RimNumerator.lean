import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases

/-!
# Analytic adjoint numerators on the time axis

For trperiod, Lemma `lem:gen`, C2.13 of #2721, lift the time axis through
the ambient principal open at a prescribed point of its central fibre.
Every regular function there is analytic along the lift. In particular
the adjoint numerators are analytic in time and the two plane coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open Filter Topology MvPolynomial
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

private theorem analytic_moving_eval {E R ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CommRing R]
    {a : E} {b : E → R →+* ℂ} {u : E → ι → ℂ}
    (hb : ∀ r, AnalyticAt ℂ (fun y => b y r) a)
    (hu : ∀ i, AnalyticAt ℂ (fun y => u y i) a) (Q : MvPolynomial ι R) :
    AnalyticAt ℂ (fun y => eval₂Hom (b y) (u y) Q) a := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [eval₂Hom_C]
    exact hb c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval₂Hom_X']
    exact hp.mul (hu i)

/-- Lift the zero-coefficient time axis, keeping the prescribed value at zero.
Only the germ is prescribed away from the centre. -/
theorem analytic_splice {R X τ : Type} [CommRing R] [CommRing X]
    (σ : R →+* ℂ) (F : MvPolynomial (Option τ) R)
    (p : MvPolynomial (Option τ) R →+* X)
    (h : letI := p.toAlgebra; IsLocalization.Away F X)
    (v₀ : X →+* ℂ) (hv₀ : v₀.comp p = eval₂Hom σ (splice 0 0)) :
    ∃ v : ℂ → X →+* ℂ, v 0 = v₀ ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), (v t).comp p = eval₂Hom σ (splice 0 t)) ∧
      ∀ x : X, AnalyticAt ℂ (fun t => v t x) 0 := by
  classical
  let := p.toAlgebra
  let : IsLocalization.Away F X := h
  let g (t : ℂ) := eval₂Hom σ (splice (0 : τ → ℂ) t)
  have hg (Q : MvPolynomial (Option τ) R) : AnalyticAt ℂ (fun t => g t Q) 0 := by
    refine analytic_moving_eval (b := fun _ : ℂ => σ)
      (u := fun t => splice (0 : τ → ℂ) t) (fun _ => analyticAt_const) ?_ Q
    intro i
    cases i with
    | none => exact analyticAt_id
    | some j => exact analyticAt_const
  have h₀ : g 0 F ≠ 0 := by
    have hu : IsUnit (p F) := IsLocalization.Away.algebraMap_isUnit (S := X) F
    change eval₂Hom σ (splice 0 0) F ≠ 0
    rw [← hv₀, RingHom.comp_apply]
    exact (hu.map v₀).ne_zero
  let v (t : ℂ) : X →+* ℂ :=
    if ht : g t F ≠ 0 then IsLocalization.Away.lift F (g := g t) ht.isUnit else v₀
  have hv (t : ℂ) (ht : g t F ≠ 0) : (v t).comp p = g t := by
    dsimp only [v]
    rw [dite_eq_left ht]
    exact IsLocalization.Away.lift_comp F (g := g t) ht.isUnit
  have near : ∀ᶠ t in 𝓝 (0 : ℂ), g t F ≠ 0 := (hg F).continuousAt.eventually_ne h₀
  refine ⟨v, IsLocalization.ringHom_ext (Submonoid.powers F) ((hv 0 h₀).trans hv₀.symm),
    near.mono hv, ?_⟩
  intro x
  obtain ⟨n, Q, hx⟩ := IsLocalization.Away.surj F x
  refine ((hg Q).div ((hg F).pow n) (pow_ne_zero _ h₀)).congr ?_
  filter_upwards [near] with t ht
  change g t Q / g t F ^ n = v t x
  apply (div_eq_iff (pow_ne_zero n ht)).mpr
  rw [← hv t ht]
  change v t (p Q) = v t x * v t (p F) ^ n
  rw [← map_pow, ← map_mul]
  exact congrArg (v t) hx.symm

/-- Evaluate a regular numerator in the two plane variables, pulling its
coefficients back along the time projection of the analytic pencil. -/
theorem analytic_numerator {X τ : Type} [CommRing X] [Fintype τ]
    (v : ℂ → X →+* ℂ) (hv : ∀ x : X, AnalyticAt ℂ (fun t => v t x) 0)
    (Q : MvPolynomial (Fin 2) X) (a : ℂ × ℂ) :
    AnalyticAt ℂ (fun z : (ℂ × (τ → ℂ) × ℂ) × ℂ × ℂ =>
      eval₂ (v z.1.2.2) ![z.2.1, z.2.2] Q) ((0, 0, 0), a) := by
  let w : (ℂ × (τ → ℂ) × ℂ) × ℂ × ℂ := ((0, 0, 0), a)
  have ht : AnalyticAt ℂ (fun z => z.1.2.2) w :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  refine analytic_moving_eval (a := w) (b := fun z => v z.1.2.2)
    (u := fun z => ![z.2.1, z.2.2]) (fun x => (hv x).comp_of_eq ht rfl) ?_ Q
  intro i
  fin_cases i
  · exact analyticAt_fst.comp analyticAt_snd
  · exact analyticAt_snd.comp analyticAt_snd

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
