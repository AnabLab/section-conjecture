import SectionConjecture.LogBound.SharedRamp.CommonCode
import SectionConjecture.LogBound.SharedRamp.Perturbation
import SectionConjecture.LogBound.ShutterRoots.Alignment

/-!
# Ordinary ramp gates at the two time markings

Proof-OrdinaryRun §§1, 3. The active list, coordinate rates and
marked constants are the same in both calculations.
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
open PhysicalRatios

/-- Coordinate rates during the ordinary ramp, before adding the
two corrections. -/
def sharedRates : (parameters V T W hR sel anchor).model.Q → ℝ :=
  A.physical.rates (common V B k R)

theorem sharedRates_nonneg (hk : 0 ≤ k) : 0 ≤ A.sharedRates :=
  fun i => nonneg_common V B R hk (A.physical.coord.symm i)

theorem shared_ratios (w : (S₀).active A.physical.commonCode A.physical.rampIndex)
    (i : (parameters V T W hR sel anchor).model.Q) (_ : i ≠ A.physical.rampIndex) :
    (w.val i : ℝ) ≤ w.val A.physical.rampIndex * A.sharedRates i :=
  (A.bounds.corrected.common_controlled (A.bounds.corrected.common_active ▸ w.property)).2.2 i

variable [CharZero K] {b₀ : ℕ}
  (U : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
    (code B true R R k) (ι q.β) (ι θ))
open ScalarGates FullRows ShutterPairs
open Equiv (Perm)
variable {L : Type} [Fintype L] [DecidableEq L]
  {u₀ u t : L} {j m₀ : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : LabelAction
    (RegisterMatch.Layout.shape
      (Parameters.layout (parameters V T W hR sel anchor) (Request h d))) b₀ Λ)
  (D : ℕ)
  (P : V.α → K) (f : V.α → Puiseux L K) (e : L → ℕ+)

/-- The ordinary step at constant time. -/
def commonRamp (u₀ u : L) (j : ℕ) : Air L K (Λ × Fin D) :=
  shapeUnit pc e D U.primitive
    (shapeEndpoint (c := A.physical.commonCode) (i := A.physical.rampIndex) u₀ j
      (pertRoots (2 ^ b₀) A.physical.rampIndex u₀ j (U.coeff P)
        (ShutterRoots.Marking.perturb (V := V) f)))
    (shapeEndpoint (c := A.physical.commonCode) (i := A.physical.rampIndex) u j
      (pertRoots (2 ^ b₀) A.physical.rampIndex u j (U.coeff P)
        (ShutterRoots.Marking.perturb (V := V) f)))

/-- The ordinary step with the time monomial on both sides. -/
def arcRamp (u₀ u t : L) (j m₀ : ℕ) : Air L K (Λ × Fin D) :=
  shapeUnit pc e D U.primitive
    (shapeEndpoint (c := A.physical.commonCode) (i := A.physical.rampIndex) u₀ j
      (mixedRoots (2 ^ b₀) A.physical.rampIndex u₀ j (U.coeff P)
        (ShutterRoots.Marking.perturb (V := V) f) A.physical.timeIndex t m₀))
    (shapeEndpoint (c := A.physical.commonCode) (i := A.physical.rampIndex) u j
      (mixedRoots (2 ^ b₀) A.physical.rampIndex u j (U.coeff P)
        (ShutterRoots.Marking.perturb (V := V) f) A.physical.timeIndex t m₀))

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
