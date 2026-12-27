import SectionConjecture.LogBound.MovingGates.JetConvolution

/-!
# Constant jets of polynomial substitutions

Trperiod 808–848 and 900–912. Propagate the whole constant jet
of each arc coordinate through a multivariate polynomial. A
vanishing at the point then suffices for division at the place.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Jet

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Filter Finset
open scoped Topology

variable {K : Type} [NormedField K] {θ : qbar} {φ : qbar →+* K}
  {f g : PowerSeries qbar} {R : ℕ} {a b : K}

/-- A constant Taylor jet through the terms of degree below R.
The target is allowed to lie in the completion. -/
def Constant (θ : qbar) (φ : qbar →+* K) (R : ℕ) (f : PowerSeries qbar) (a : K) : Prop :=
  ∀ j < R, Sums (piece θ φ f j) (if j = 0 then a else 0)

namespace Constant

theorem C (c : qbar) : Constant θ φ R (PowerSeries.C c) (φ c) := by
  intro j _
  have he : piece θ φ (PowerSeries.C c) j =
      fun n => if n = 0 then (if j = 0 then φ c else 0) else 0 := by
    funext n
    rw [piece, PowerSeries.coeff_C]
    by_cases h : n = 0
    · subst n
      cases j <;> simp [term]
    · simp [h]
  rw [he]
  refine ⟨hasSum_ite_eq _ _, ?_⟩
  simpa only [apply_ite (fun z : K => ‖z‖), norm_zero] using
    (hasSum_ite_eq (0 : ℕ) ‖if j = 0 then φ c else 0‖).summable

theorem add (hf : Constant θ φ R f a) (hg : Constant θ φ R g b) :
    Constant θ φ R (f + g) (a + b) := by
  intro j hj
  have h := (hf j hj).add (hg j hj)
  have he : piece θ φ (f + g) j = fun i => piece θ φ f j i + piece θ φ g j i := by
    funext i
    rw [piece, map_add, mul_add, map_add, piece, piece]
  rw [he]
  by_cases h0 : j = 0 <;> simpa only [h0, ↓reduceIte, add_zero] using h

theorem mul (hf : Constant θ φ R f a) (hg : Constant θ φ R g b) :
    Constant θ φ R (f * g) (a * b) := by
  intro j hj
  have he (z : ℕ × ℕ) (hz : z ∈ antidiagonal j) := HasAntidiagonal.mem_antidiagonal.mp hz
  have h := Sums.sum (s := antidiagonal j) fun z hz =>
    (hf z.1 (by have := he z hz; omega)).mul (hg z.2 (by have := he z hz; omega))
  have e : (∑ z ∈ antidiagonal j, (if z.1 = 0 then a else 0) *
      (if z.2 = 0 then b else 0)) = if j = 0 then a * b else 0 := by
    cases j with
    | zero => simp
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      refine sum_eq_zero fun z hz => ?_
      have := he z hz
      split_ifs <;> first | omega | simp
  rw [e] at h
  rw [funext (piece_mul θ φ f g j)]
  exact h

open MvPolynomial

/-- Substitution in an arbitrary equation preserves the full constant jet. -/
theorem equation {S : Type} {x : S → PowerSeries qbar} {y : S → K}
    (h : ∀ i, Constant θ φ R (x i) (y i)) (P : MvPolynomial S qbar) :
    Constant θ φ R (eval₂ PowerSeries.C x P) (eval₂ φ y P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [eval₂_C, eval₂_C]
    exact C c
  | add P Q hp hq =>
    rw [eval₂_add, eval₂_add]
    exact hp.add hq
  | mul_X P i hp =>
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]
    exact hp.mul (h i)

end Constant

/-- Convert the absolute sums at the selected place into the precise
boundary condition used by the quotient estimates. -/
theorem vanishes_of_constant {v : Emb qbar} (h : Constant θ v.cHom R f 0) :
    Vanishes θ f v R := by
  intro j hj
  have he := (h j hj).1.tendsto_sum_nat.norm
  simp only [ite_self, norm_zero] at he
  simpa only [partialSum, ← v.norm_cHom, map_sum, piece] using he

end
end SectionConjecture.LogBound.MovingGates.Radial.Jet
