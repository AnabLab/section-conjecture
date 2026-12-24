import SectionConjecture.LogBound.ScalarGates.RampGate
import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.FourierBlocks
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TransportComposition

/-!
# The ramp gate of a polylogarithmic shape

[S] §"Frames on the finite registers" for the polylog shapes of openai/math
`Polylogarithm.PolynomialFlags`: the shears `G_{m,b}` act on the labels through
`FourierFrames.sheetAction play c i`, and the translation of the moving coordinate `i`
through `translationAction play i` (as in openai/math `FourierFrames.frameMatrix`).

The condition on surviving frequencies in `quote_rampGate` (vanishing `R`-th cyclic
differences, [S] "Application to the frame") is openai/math's
`FourierTruncation.diff_eq_zero`, transferred through any embedding into `ℂ`
(`sheetAction_cyclicDifference`). So the gate of a shape (`shapeGate`) has the costs of
`quote_rampGate` with `d = R` (`quote_shapeGate`).

The marked roots of the monomials at an endpoint are the products of the marked roots
of the coordinates (`shapeEndpoint`), as in openai/math `EndpointRoots.Good.w_pow`.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open Equiv (Perm)

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ} [NeZero N] {Y : Type} [Fintype Y]
  [DecidableEq Y] (play : GL s.Wire (ZMod N) →* Perm Y)

/-- Surviving frequencies of the shears have vanishing `R`-th cyclic differences on each
monomial, over any field with an embedding into `ℂ` (openai/math
`FourierTruncation.diff_eq_zero`). -/
theorem sheetAction_cyclicDifference {K : Type} [Field K] (σ : K →+* ℂ) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) (χ : s.Sheet c i (ZMod N) → ZMod N)
    (hχ : projector ζ (sheetAction play c i) χ ≠ 0) (a : s.active c i) :
    Radicals.cyclicDifference^[s.R] (fun b => χ (a, b)) = 0 :=
  HeightBounds.FourierTruncation.diff_eq_zero (hζ.map_of_injective σ.injective)
    (projector_ne_zero_map σ hχ) a

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K]

/-- The endpoint of a shape at the variable `var`: the marked root of the monomial `a` is
`∏_j r_j^{a_j}`, for marked roots `r` of the coordinates. -/
def shapeEndpoint (var : L) (k : ℤ) (r : s.Q → Puiseux L K) : Endpoint L K (s.active c i) :=
  ⟨var, fun a => (a.val).prod fun j n => r j ^ n, k⟩

/-- The Taylor gate of the frame of a shape for the moving coordinate `i`. -/
def shapeGate (e : L → ℕ+) (D : ℕ) (ζ : K) (p q : Endpoint L K (s.active c i)) :
    Matrix (Y × Fin D) (Y × Fin D) (Puiseux L K) :=
  rampGate e D ζ (sheetAction play c i) (translationAction play i) p q

variable (e : L → ℕ+) (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
include hζ

theorem shapeGate_trans (p q r : Endpoint L K (s.active c i)) :
    shapeGate play e D ζ q r * shapeGate play e D ζ p q = shapeGate play e D ζ p r :=
  rampGate_trans e D hζ (sheetAction_add play c i) (translationAction_add play i) p q r

theorem shapeGate_inv (p q : Endpoint L K (s.active c i)) :
    shapeGate play e D ζ q p * shapeGate play e D ζ p q = 1 :=
  rampGate_inv e D hζ (sheetAction_add play c i) (translationAction_add play i) p q

variable {v : Option Nat.Primes} {σ : K →+* completedAt v} {h h' : L → ℝ}

/-- The cost of the gate of a shape at the place `v`: `quote_rampGate` with `d = R`. -/
theorem quote_shapeGate (σℂ : K →+* ℂ) {p q : Endpoint L K (s.active c i)}
    (hpq : p.var ≠ q.var) (hfp : ∀ a, Based (p.root a)) (hfq : ∀ a, Based (q.root a))
    (Hp : ∀ a, Bill e v σ h 0 (rootCost v N s.R) (p.root a))
    (Hq : ∀ a, Bill e v σ h 0 (rootCost v N s.R) (q.root a))
    (hkp : 0 ≤ p.k) (hkq : 0 ≤ q.k) (hh : 0 ≤ h) (hh' : h ≤ h')
    (hp' : h p.var + infinity v ≤ h' p.var) (hq' : h q.var + infinity v ≤ h' q.var) :
    Quote e v σ h' (Pi.single p.var (N * p.k + 2 * (D * (e p.var : ℤ))))
      (rampGateCost v N (s.active c i) D (e p.var) (e q.var) p.k)
      (shapeGate play e D ζ p q) :=
  quote_rampGate hζ s.R (fun χ hχ a => sheetAction_cyclicDifference play σℂ hζ χ hχ a)
    (translationAction play i) D hpq hfp hfq Hp Hq hkp hkq hh hh' hp' hq'

end

end SectionConjecture.LogBound.ScalarGates
