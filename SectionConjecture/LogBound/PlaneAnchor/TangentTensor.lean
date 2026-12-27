import SectionConjecture.LogBound.PlaneAnchor.LimitConnection

/-!
# The projected connection and horizontal quotient on every plot

C2.12 of the plan on issue #2721. On the germ of a plot the period matrix `P` of the quotient
panel, times the algebraic projection `p`, is a constant Betti quotient of `U ⊗ₖ V`, where `U`
solves the plane equation and `V` is constant. Restricting to the second Hom column gives the
equation `dP = P ω`. Differentiating the comparison itself and cancelling the invertible matrix
`P` gives the horizontality of `p`. No rank condition on `U`, `V` or the Betti quotient is used.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitConnection

open Matrix Filter Topology
open scoped KaehlerDifferential Kronecker
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation
open OAI.NumberTheory.Transcendence.IteratedPeriods (HasMatrixDerivAtZero)
open LimitFrame

namespace TangentTensor

/-- The tangential connection along a plot acts on the first tensor factor alone. -/
theorem hit_eq_kronecker {S : Hall} {n : Type} [DecidableEq n]
    (ω : Matrix n n Ω[S.A⁄ℚ]) (g : Plot S) :
    hit ω g = ω.map g.hit ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext ⟨i, r⟩ ⟨j, t⟩
  by_cases h : r = t <;> simp [hit, IteratedPeriods.tensorConnection, h]

/-- Tensoring a solution of the plane equation with a constant matrix gives a solution of the
tangential equation. -/
theorem hasDeriv_kronecker {S : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {ω : Matrix n n Ω[S.A⁄ℚ]} {g : Plot S} {U : ℂ → Matrix n n ℂ}
    (hU : HasMatrixDerivAtZero U (U 0 * ω.map g.hit)) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    HasMatrixDerivAtZero (fun z => U z ⊗ₖ V) ((U 0 ⊗ₖ V) * hit ω g) := by
  rw [hit_eq_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
  exact fun i j => (hU i.1 j.1).mul_const (V i.2 j.2)

end TangentTensor

/-- Local plane derivatives and the quotient comparison give the marked
connection, including horizontality of the algebraic projection. The matrix
V is the stationary inverse transpose in the Legendre frame of the plot. -/
theorem tangent_quotient {S : Hall} {n : Type} [Fintype n] [DecidableEq n]
    (Y : Panel 2 S n) (ω : Matrix n n Ω[S.A⁄ℚ])
    (R : Matrix n n S.A) (b : S.A) (d : n → ℤ)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1)
    (hf : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d))
    (hloc : ∀ g : Plot S, ∃ (q : Matrix n (n × Fin 2) ℂ)
        (U : ℂ → Matrix n n ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ),
      HasMatrixDerivAtZero U (U 0 * ω.map g.hit) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (Y.P (g.pt z)).val * (project R b).map (S.eval (g.pt z)) =
        q * (U z ⊗ₖ V)) :
    Y.Sound ∧ Y.Fits ω ∧ ∀ g : Plot S,
      let p := fun z => (project R b).map (S.eval (g.pt z))
      HasMatrixDerivAtZero p (p 0 * hit ω g - ω.map g.hit * p 0) := by
  have fit : Y.Fits ω := by
    refine fits_local fun g => ?_
    obtain ⟨q, U, V, hU, hc⟩ := hloc g
    refine ⟨q, fun z => U z ⊗ₖ V, ?_, TangentTensor.hasDeriv_kronecker hU V⟩
    filter_upwards [hc] with z hz
    rw [← hz, map_project, Matrix.mul_assoc, project_put_one, Matrix.mul_one]
  refine ⟨?_, fit, fun g => ?_⟩
  · refine OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.sound_of_adapted fit ?_ hf
    intro i j hij
    have := (hd i).1
    have := (hd j).2
    omega
  · intro p
    obtain ⟨q, U, V, hU, hc⟩ := hloc g
    have hp : HasMatrixDerivAtZero p
        (Matrix.of fun i j => g.hit (KaehlerDifferential.D ℚ S.A (project R b i j))) :=
      fun i j => g.der (project R b i j)
    have hP : HasMatrixDerivAtZero (fun z => (Y.P (g.pt z)).val)
        ((Y.P (g.pt 0)).val * ω.map g.hit) := fit g
    have e := (hP.mul hp).unique
      ((HasMatrixDerivAtZero.const q).mul (TangentTensor.hasDeriv_kronecker hU V)) hc
    have h0 : (Y.P (g.pt 0)).val * p 0 = q * (U 0 ⊗ₖ V) := hc.self_of_nhds
    rw [Matrix.zero_mul, zero_add, ← Matrix.mul_assoc q, ← h0, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_add] at e
    have c := congrArg ((Y.P (g.pt 0)).inv * ·) e
    simp only [← Matrix.mul_assoc, (Y.P (g.pt 0)).inv_val, Matrix.one_mul] at c
    rw [← eq_sub_iff_add_eq'] at c
    exact c ▸ hp

end SectionConjecture.LogBound.PlaneAnchor.LimitConnection
