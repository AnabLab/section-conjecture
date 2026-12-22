import SectionConjecture.LogBound.Gauss
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Input from S on simultaneous conjugates over a small ball

We isolate the part of the proof of S, Proposition `approx:packets` (iii),
after Lemma `approx:ball`. The global power series requirement below
is important. Locally analytic sections on classical p-adic points alone
would allow arbitrary changes between disjoint open pieces.

The source is *The p-adic Schanuel conjecture*, OpenAI/math, 25d68c0,
`build/main.tex`. Heights use OAI's absolute logarithmic affine height.
-/

open Filter Metric MvPolynomial TensorProduct
open OAI.NumberTheory.Transcendence.Arith (affineHeight)

namespace SectionConjecture.Inputs.SplitSheets

noncomputable section

variable {p m : ℕ} [Fact p.Prime] {E : Type} [Field E]

/-- A geometrically integral finite étale cover over the principal open
where q is invertible. We only use this case of S 2980–3000. -/
structure Cover (E : Type) [Field E] (m : ℕ) where
  q : MvPolynomial (Fin m) E
  nz : q ≠ 0
  B : Type
  [ring : CommRing B]
  [alg : Algebra E B]
  [over : Algebra (Localization.Away q) B]
  [tower : IsScalarTower E (Localization.Away q) B]
  finite : Module.Finite (Localization.Away q) B
  etale : Algebra.Etale (Localization.Away q) B
  integral : IsDomain (AlgebraicClosure E ⊗[E] B)
  positive : 0 < Module.finrank (Localization.Away q) B

attribute [instance] Cover.ring Cover.alg Cover.over Cover.tower

namespace Cover

variable (C : Cover E m)

/-- Generic rank of the cover. -/
def degree : ℕ := Module.finrank (Localization.Away C.q) C.B

/-- Coordinate functions of the map to affine m-space. -/
def coord (i : Fin m) : C.B :=
  algebraMap (Localization.Away C.q) C.B
    (algebraMap (MvPolynomial (Fin m) E) (Localization.Away C.q) (X i))

/-- A split sheet of S 2928–2935. The section property and convergence
of the representing power series hold throughout the indicated ball. -/
structure Sheet (a : Fin m → ℂ_[p]) (r : ℝ) (e : E →+* ℂ_[p]) where
  inside : ∀ z ∈ ball a r, eval₂ e z C.q ≠ 0
  val : (Fin m → ℂ_[p]) → C.B → ℂ_[p]
  hom : ∀ z ∈ ball a r, ∃ φ : C.B →+* ℂ_[p], (∀ b, val z b = φ b) ∧
    (∀ c : E, φ (algebraMap E C.B c) = e c) ∧ ∀ i, φ (C.coord i) = z i
  series : ∀ b, ∃ P : FormalMultilinearSeries ℂ_[p] (Fin m → ℂ_[p]) ℂ_[p],
    HasFPowerSeriesOnBall (fun z => val z b) P a (ENNReal.ofReal r)

/-- A closed point with its actual residue field. Surjectivity prevents
inserting an extraneous extension in the conjugate count. -/
structure Point where
  D : Type
  [field : Field D]
  [number : NumberField D]
  [over : Algebra E D]
  eval : C.B →ₐ[E] D
  onto : Function.Surjective eval

attribute [instance] Point.field Point.number Point.over

variable {C}

def Point.base (t : C.Point) : Fin m → t.D := t.eval ∘ C.coord

/-- Extensions of the given embedding that land in this particular sheet. -/
def Point.hits (t : C.Point) {a : Fin m → ℂ_[p]} {r : ℝ} {e : E →+* ℂ_[p]}
    (s : C.Sheet a r e) : Set (t.D →+* ℂ_[p]) :=
  {σ | (∀ c : E, σ (algebraMap E t.D c) = e c) ∧
    ∃ z ∈ ball a r, ∀ b, σ (t.eval b) = s.val z b}

/-- The simultaneous estimates `approx:packet` of S 2986–2996. The height
is charged once. The denominator for hits is the degree over E. -/
def Good (C : Cover E m) (a : Fin m → ℂ_[p]) (K γ c₀ ρ : ℝ) : Prop :=
  ∀ avoid : C.B, avoid ≠ 0 → ∃ t : C.Point, t.eval avoid ≠ 0 ∧
    1 + affineHeight t.base ≤ K ^ (1 - γ) * ρ ∧
    ∀ (e : E →+* ℂ_[p]) (s : C.Sheet a (Real.exp (-K)) e),
      c₀ * ρ / C.degree ≤ (Nat.card (t.hits s) : ℝ) / Module.finrank E t.D

end Cover

/-- The input from S 3281–3584, namely the implication proved from Lemma
`approx:ball` to Proposition `approx:packets` (iii) for the fixed local
parameter list. The proof chooses γ below the ball exponent at line 3420.
The point may avoid a prescribed proper closed set. The proportion ρ is
chosen before the number field and cover, as in lines 3480–3485.
This is the number-field version, distinct from the Lean split-law bound. -/
def FromBall : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), 0 < m → ∀ a : Fin m → ℂ_[p],
    AlgebraicIndependent ℚ a →
    (∀ i, a i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p])) →
    ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ n, ∃ l : ℕ, K n = 2 ^ l) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    (∀ᶠ n in atTop, LogBound.Approximation.BallBound a (K n) δ) →
    ∃ γ c₀ : ℝ, 0 < γ ∧ γ < δ ∧ 0 < c₀ ∧ ∀ᶠ n in atTop,
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2 < (K n : ℝ) ^ (1 - γ) * ρ ∧
        ∀ (E : Type) [Field E] [NumberField E] (C : Cover E m), C.Good a (K n) γ c₀ ρ

end

end SectionConjecture.Inputs.SplitSheets
