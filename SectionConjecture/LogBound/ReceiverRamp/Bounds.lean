import SectionConjecture.LogBound.ReceiverRamp.Shutter
import SectionConjecture.LogBound.ShutterRoots.Alignment

/-!
# Small arguments on the physical shutter routes

Proof-ScalarJunction. The original stationary factors are
integral at the receiver. The ramp has positive degree.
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
open ScalarGates FullRows ShutterPairs
open Equiv (Perm)
variable {L : Type} [Fintype L] [DecidableEq L]
  {u t : L} {j m₀ : ℕ}
open LocalWeights LocalWeights.UltrametricAbsoluteValue

variable (σ : K →+* completedAt (some p)) (z : L → completedAt (some p))
  (τ : completedAt (some p) →+* ℂ)
open ReceiverRamp
open OAI.NumberTheory.Transcendence.PolyAction (monoEval)
variable [HasFullValueGroup] {e : L → ℕ+} {g : L → ℝ}

/-- The first correction is small at the open shutter. Both are
small at the closed shutter. The choice of point roots is free
because no moving shutter monomial depends on them. -/
theorem shutter_bounds (hut : u ≠ t) (hj : 2 ^ b₀ * j = (e u : ℕ))
    (hN : ¬ p.val ∣ 2 ^ b₀) (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1)
    (Y : V.α → ℂˣ) (hu : z u ≠ 0) (ht : z t ≠ 0) (hg : 0 ≤ g) (hz : ∀ i, ‖z i‖ < rad e g i) :
    let y := U.values (basis_ne q ι σ) (τ.comp σ) Y (slotRoot z τ u hu j) (slotRoot z τ t ht m₀)
    Small (s := S₀) ν (A.physical.step false) A.physical.i y ∧
      ∀ s, Small (s := S₀) ν (A.physical.step s) A.physical.i
        (Function.update y A.physical.i 1) := by
  let P := U.endpoint (basis_ne q ι σ) (τ.comp σ) Y (slotRoot z τ u hu j) (slotRoot z τ t ht m₀)
  have hw := LocalEstimates.Facet.wild_coprime hN
  have hma (s : Bool) (w : (S₀).active (A.physical.step s) A.physical.i) :
      τ (eval σ z (A.shutterSeries U.X s w u t j m₀)) =
        monoEval w.val (Function.update (fun i => (P.r i : ℂ)) A.physical.i 1) :=
    A.shutter_eval U.X s w σ z τ (fun i => P.r i) (fun i =>
      congrArg Units.val (U.fixed_letter (basis_ne q ι σ) (τ.comp σ) Y
        (slotRoot z τ u hu j) (slotRoot z τ t ht m₀) i).symm) rfl rfl
  constructor
  · have hc := U.nonzero (basis_ne q ι σ) 1
    have h₂ := two_norm (σ := σ) τ hν odd U.roots.binary
    refine small_shutter (S := S₀) (c := A.physical.step false) τ hw hν hz
      (mon := fun w => A.shutterSeries U.X false w u t j m₀)
      (fun w => A.shutter_based U.X false w hut hj)
      (fun w => A.local_shutter U.X σ U.roots false w hut hj hg)
      P (hma false) (twoCentre _ hc) (two_bill hc h₂).1 ?_
    rw [eval_two, A.shutter_position]
    rfl
  · intro s
    exact small_closed (S := S₀) (c := A.physical.step s) τ hw hν hz
      (mon := fun w => A.shutterSeries U.X s w u t j m₀)
      (fun w => A.shutter_based U.X s w hut hj)
      (fun w => A.local_shutter U.X σ U.roots s w hut hj hg) P (hma s)

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
