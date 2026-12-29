import SectionConjecture.LogBound.ShutterRoots.Endpoint

/-!
# The stationary route through the shared ramp

Proof-OrdinaryRun §§1, 3. Use the same marking for the right end
of the ramp and the initial point of the change at the shutter.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

noncomputable section

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial
open scoped Classical

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Pair V p θ R}
  {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel v : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
  {x : V.α → PowerSeries F}
open Equations.Jet Polylogarithm

variable (A : Table ι q b T W d hR sel v anchor a B m c k E x)

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

open VolumeComparison Puiseux ArcGates ShutterMonomials
open ShutterRoots TorusCovariance
variable [CharZero K] {b₀ : ℕ}
  (U : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
    (code B true R R k) (ι q.β) (ι θ))
  (hβ : ι q.β ≠ 0) (σ : K →+* ℂ) (Y : V.α → ℂˣ) (u₀ u t : ℂˣ)

/-- The ordinary ramp carries the stationary point roots unchanged.
Its right endpoint is the marking for the physical shutter pair. -/
def rampRoute : Route (s := S₀) (2 ^ b₀) A.physical.rampIndex
    (U.values hβ σ Y u₀ t) (U.values hβ σ Y u t) where
  left := U.endpoint hβ σ Y u₀ t
  right := U.endpoint hβ σ Y u t
  gen := rfl
  fixed i hi := U.stationary hβ σ Y u₀ t u i (by rwa [A.ramp_position] at hi)

theorem rampRoute_left :
    (A.rampRoute U hβ σ Y u₀ u t).left.r A.physical.rampIndex = u₀ :=
  congrArg (U.letters hβ σ Y u₀ t) A.ramp_position

theorem rampRoute_right :
    (A.rampRoute U hβ σ Y u₀ u t).right.r A.physical.rampIndex = u :=
  congrArg (U.letters hβ σ Y u t) A.ramp_position

theorem rampRoute_shutter :
    (A.rampRoute U hβ σ Y u₀ u t).right.r A.physical.i = U.constants hβ σ 1 :=
  congrArg (U.letters hβ σ Y u t) A.shutter_position

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
