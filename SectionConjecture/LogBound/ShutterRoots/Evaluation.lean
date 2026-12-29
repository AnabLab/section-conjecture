import SectionConjecture.LogBound.ShutterRoots.Chosen

/-!
# The common marking at the receiver

Proof-OrdinaryRun §§1, 3 and Proof-ScalarJunction. Read the powered
ramp and time roots at the end of the ordinary transport.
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
  {u t : L} {j m₀ : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : LabelAction
    (RegisterMatch.Layout.shape
      (Parameters.layout (parameters V T W hR sel anchor) (Request h d))) b₀ Λ)
  (D₁ D₂ : ℕ)

open LocalWeights LocalWeights.UltrametricAbsoluteValue

variable {e : Option L → ℕ+} {h₀ : Option L → ℝ}
  (σ : K →+* completedAt (some p)) (z : L → completedAt (some p))
  (τ : completedAt (some p) →+* ℂ)

/-- The marked value of a root coordinate at a nonzero argument. -/
def slotRoot {p : Nat.Primes} (z : L → completedAt (some p))
    (τ : completedAt (some p) →+* ℂ) (l : L) (hz : z l ≠ 0) (j : ℕ) : ℂˣ :=
  Units.mk0 _ ((map_ne_zero_iff τ τ.injective).mpr (pow_ne_zero j hz))

omit [Fintype L] [DecidableEq L] in
theorem slotRoot_pow {N : ℕ} {l : L} (hl : z l ≠ 0) (hj : N * j = (e (some l) : ℕ)) :
    ((slotRoot z τ l hl j ^ N : ℂˣ) : ℂ) = τ (z l ^ (e (some l) : ℕ)) := by
  rw [Units.val_pow_eq_pow_val]
  change τ (z l ^ j) ^ N = _
  rw [← map_pow, ← pow_mul, mul_comm, hj]

omit [CharZero K] in
theorem basis_ne (q : Pair V p θ R) (ι : F →+* K) (σ : K →+* completedAt (some p)) :
    ι q.β ≠ 0 := by
  intro he
  have hu := q.unit (σ.comp ι)
  rw [RingHom.comp_apply, he, map_zero, norm_zero] at hu
  exact zero_ne_one hu

variable [HasFullValueGroup]

/-- With the chosen marking, collection at the receiver needs no
extra alignment hypothesis. Any point roots supplied by the
displaced entries may be carried across the junction. -/
theorem returns_markedPair (h1 : 1 + ι θ ≠ 0) (hut : u ≠ t)
    (hj : 2 ^ b₀ * j = (e (some u) : ℕ))
    (hN : ¬ p.val ∣ 2 ^ b₀) (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1)
    (hθ : ‖σ (ι θ)‖ < 1) (hzt : z t ^ (e (some t) : ℕ) = σ (ι θ))
    (Y : V.α → ℂˣ) (hu : z u ≠ 0) (ht : z t ≠ 0)
    (hh : 0 ≤ h₀) (hz : ∀ j, ‖z j‖ < rad (fun l => e (some l)) (fun l => h₀ (some l)) j) :
    Returns (S := S₀) A.physical.step A.physical.i pc D₁ D₂ σ z τ
      (A.markedPair U pc D₁ D₂ h1 (fun j => e (some j)) u t j m₀) := by
  let ψ := τ.comp σ
  let hβ := basis_ne q ι σ
  let u' := slotRoot z τ u hu j
  let t' := slotRoot z τ t ht m₀
  unfold markedPair
  exact A.shutter_returns U.X pc D₁ D₂ U.primitive _ _ σ z τ hut hj U.roots hN hν odd
    U.roots.binary U.mid hθ hzt hh hz (U.endpoint hβ ψ Y u' t') (U.shutter hβ ψ Y u' t')
    rfl rfl (fun i => congrArg Units.val (U.fixed_letter hβ ψ Y u' t' i).symm) rfl rfl

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
