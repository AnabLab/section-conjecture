import OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent.Fourier

/-!
# Weighted line coefficients after clearing poles

Theorem C.2 (`thm:many`), equation `eq:rbound`. Use one
coordinate list, with weights e on ordinary variables and 1 on
the roots of punctured variables. The vector p clears all poles
and is zero on ordinary coordinates. For a line parameter s,
the original Cauchy radius is |s|^e.
-/

namespace SectionConjecture.LogBound.MixedCoefficients

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places PadicSchanuel
open scoped Classical

variable {m : ℕ}

/-- Degree in the root parameter after clearing the poles. -/
def degree (w a : Fin m → ℕ) : ℕ := ∑ i, w i * a i

/-- The exponent vector of the original Laurent monomial. -/
def exponent (p a : Fin m → ℕ) (i : Fin m) : ℤ := (a i : ℤ) - p i

/-- For positive weights, every coordinate of an index of degree n
is at most n. Thus it suffices to filter this finite box. -/
def layer (w : Fin m → ℕ) (n : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (n + 1)).filter fun a => degree w a = n

variable (w p : Fin m → ℕ) (c : (Fin m → ℕ) → ℂ)

/-- The Laurent polynomial in the directions for one line degree. -/
def slice (n : ℕ) : Laurent (Fin m) :=
  ∑ a ∈ layer w n, AddMonoidAlgebra.single (exponent p a) (c a)

/-- The actual line coefficient of degree n minus the pole degree. -/
def line (n : ℕ) (u : Fin m → ℂˣ) : ℂ :=
  ∑ a ∈ layer w n, c a * (Laurent.powz u (exponent p a) : ℂ)

/-- Substitute the directions in the homogeneous part, including
negative powers of the punctured coordinates. -/
theorem eval_slice (n : ℕ) (u : Fin m → ℂˣ) :
    Laurent.eval (.id ℂ) u (slice w p c n) = line w p c n u := by
  simp only [slice, map_sum, Laurent.eval_single, RingHom.id_apply, line]

/-- The one-dimensional Cauchy estimate, on all unit lines. -/
def LineBound (v : FinitePlace) (r B : ℝ) : Prop :=
  ∀ (n : ℕ) (u : Fin m → ℂˣ), (∀ i, v.abv (u i) = 1) →
    v.abv (line w p c n u) * r ^ ((n : ℤ) - degree w p) ≤ B

/-- The coefficient estimate of equation `eq:rbound` at |s| = r. -/
def Bound (v : FinitePlace) (r B : ℝ) : Prop :=
  ∀ a, v.abv (c a) * r ^ ((degree w a : ℤ) - degree w p) ≤ B

end
end SectionConjecture.LogBound.MixedCoefficients
