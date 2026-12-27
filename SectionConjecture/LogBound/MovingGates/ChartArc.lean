import SectionConjecture.LogBound.MovingGates.GroundRule

/-!
# Substitute the fixed digit rule in all chart coordinates

Trperiod 779–848. The coefficient hypotheses are on the fixed chart.
The point hypothesis involves only convergence of the homogeneous
expansion to the coordinate of the actual point in one completion.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Real Filter
open scoped Topology

variable {F S J : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ}

/-- Fixed coefficients before the digit substitution. For the Lie
entries the homogeneous forms are the numerators of the radial primitive. -/
structure Chart (φ : F →+* qbar) (S J : Type) (a : ℕ) (A L : ℝ) where
  center : S → F
  coeff : S → (j : ℕ) → (Fin j → J) → F
  clears : ∀ i, IsIntegral ℤ ((a : qbar) * φ (center i))
  size : ∀ i, ∀ o : Emb qbar, o.base = none → o.abv (φ (center i)) ≤ exp A
  integral : ∀ i j s, IsIntegral ℤ (φ (coeff i j s))
  growth : ∀ i, ∀ (o : Emb qbar) (j : ℕ), 0 < j → ∀ s,
    o.abv (φ (coeff i j s)) ≤ exp (o.arch (L * j))

namespace Rule

variable (U : Rule φ v p b) [Fintype J] {a : ℕ} {A L : ℝ}
  (w : S → ℕ) (c : ℕ) (P : Chart φ S J a A L) (y : J → Small φ v U.t b)

/-- The actual series, defined over the original field. -/
def arc (i : S) :=
  coordinate (w i) (P.coeff i) U.d (U.digits ∘ y) p c (P.center i)

/-- The ordinary evaluation at the scaled local parameters, using the
same power of the prime as in the series. -/
def Values (z : S → completedAt v.base) : Prop :=
  ∀ i, Tendsto (radialValue (lifted φ (w i) (P.coeff i)) c p v.cHom
    (fun j => (y j).val.val)) atTop (𝓝 (z i - v.cHom (φ (P.center i))))

theorem arc_clears (i : S) :
    Clears p (w i) (PowerSeries.C (a : qbar) * PowerSeries.map φ (U.arc w c P y i)) :=
  clears φ (w i) _ p c (P.clears i) (P.integral i) U.integral

theorem arc_arch (hA : 0 ≤ A) (hL : 0 ≤ L) (i : S) :
    Arch A (archRate p c (log (Fintype.card J) + (L + 1) + U.D + 1))
      (PowerSeries.map φ (U.arc w c P y i)) :=
  arch φ (w i) _ p c hA hL U.nonneg (P.size i) (P.growth i) U.bound

theorem arc_jet {z : S → completedAt v.base} (h : U.Values w c P y z) (i : S) :
    Jet.Constant (φ U.t) v.cHom b (PowerSeries.map φ (U.arc w c P y i)) (z i) := by
  have hj := Ground.jet φ (w i) (U.digits ∘ y) c (P.center i) U.place U.lt
    (P.integral i) U.integral (y := fun j => (y j).val.val) (fun j => U.jet (y j)) (h i)
  rwa [add_sub_cancel] at hj

end Rule
end
end SectionConjecture.LogBound.MovingGates.Radial.Ground
