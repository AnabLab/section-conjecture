import SectionConjecture.LogBound.InitialMotions.Reaches

/-!
# Storage and reading in the actual shape

Proof-OrdinaryRun §9. Use the point estimates from the shared
ramp to price and read each of its initial motions.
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
open ScalarGates InitialMotions
variable {L : Type} (P : V.α → K) (f : V.α → Puiseux L K)
  (hP : ∀ i, P i ≠ 0) (hβ : ι q.β ≠ 0) (hθ : ι θ ≠ 0)
  (arc : Bool) (u₀ t : L) (j m₀ : ℕ)

variable [Fintype L] {e : L → ℕ+} {v₀ : Option Nat.Primes} {g : L → ℝ}
    (σ : K →+* completedAt v₀) (z : L → completedAt v₀)
    (τ : completedAt v₀ →+* ℂ)
    (Y : V.α → ℂˣ) (u' t' : ℂˣ)
variable [DecidableEq L] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : LabelAction
    (RegisterMatch.Layout.shape
      (Parameters.layout (parameters V T W hR sel anchor) (Request h d))) b₀ Λ)
  (D : ℕ) (i : (parameters V T W hR sel anchor).model.Q)

/-- The arithmetic unit in the coordinate to be moved, with the
given action on all previously used modes and labels. -/
def initialUnit (e : L → ℕ+) : Matrix.GeneralLinearGroup (Λ × Fin D) (Puiseux L K) :=
  (A.initial U P f hP hβ hθ arc u₀ t j m₀ i).unit pc i e D U.primitive

/-- Both directions use the markings of the first ramp vertex.
The set of previously moved coordinates is arbitrary. -/
theorem initial_reads (ν : AbsoluteValue ℂ ℝ) (hv : Radicals.Tame (2 ^ b₀) ν)
    {s : Finset (parameters V T W hR sel anchor).model.Q} (hi : i ∉ s)
    (hz : ∀ j, ‖z j‖ < rad e g j)
    (hf : ∀ i, Based (f i))
    (H : ∀ i, Bill e v₀ σ g 0 (-10 * wild v₀ (2 ^ b₀)) (f i))
    (hY : ∀ i, τ (σ (P i) * eval σ z (radical (2 ^ b₀) (f i) : Puiseux L K)) = Y i)
    (hj : 2 ^ b₀ * j = (e u₀ : ℕ)) (hu₀ : z u₀ ≠ 0) (hu : τ (z u₀ ^ j) = u')
    (ht : if arc then 2 ^ b₀ * m₀ = (e t : ℕ) ∧ z t ≠ 0 ∧ τ (z t ^ m₀) = t'
      else τ (σ U.time) = t') :
    Reads pc i D σ z τ ν (U.endpoint hβ (τ.comp σ) Y u' t') s
      (A.initialUnit U P f hP hβ hθ arc u₀ t j m₀ pc D i e) :=
  InitialMotions.Source.reads pc i e D U.primitive σ z τ ν _ s hi hv rfl hz
    (A.initial_reaches U P f hP hβ hθ arc u₀ t j m₀ σ z τ Y u' t' hf H hY hj hu₀ hu ht i)

variable [NumberField K]
  {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
  (hρ : ∀ j, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ j) (Rρ j))

theorem initial_stored (φ : K →+* qbar) (hf : ∀ i, Based (f i))
    (H : ∀ v (σ : K →+* completedAt v), ∀ i, Bill e v σ (ρ v σ) 0 (-10 * wild v (2 ^ b₀)) (f i)) :
    let a := A.initial U P f hP hβ hθ arc u₀ t j m₀ i
    FullRows.Stored φ (a.cost e D hρ (2 ^ b₀))
      (upU φ (A.initialUnit U P f hP hβ hθ arc u₀ t j m₀ pc D i e)) :=
  InitialMotions.Source.stored pc i e D U.primitive hρ φ
    (A.initial_priced U P f hP hβ hθ arc u₀ t j m₀ hf H i)

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
