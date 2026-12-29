import SectionConjecture.LogBound.Coding.SharedCode
import SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

/-!
# The remaining shared columns

Trperiod 856–874, trrank 45–83 and pocode 148–159. The inputs
other than equations are fixed before the division level. In
particular, the Lie multiplier of the duplicated polynomial
is the monomial in the point entries 1 + Z after subtracting one.
-/

namespace SectionConjecture.LogBound.Coding.SmallColumns

noncomputable section

open MvPolynomial Filter Real Scales PriceBounds Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {V : FI} {h d R : ℕ}

/-- The multiplier of a duplicated coefficient polynomial. -/
def lie (v : Fin h → V.α) (j : Request h d) : MvPolynomial (Option V.α) ℤ :=
  ∏ i, (X (some (v i)) - 1) ^ j.exp i

/-- A scaled nonconstant point monomial or positive power of time. -/
def input (a : ScalarInputs V.α R → ℕ) (j : ScalarInputs V.α R) :
    MvPolynomial (Option V.α) ℤ :=
  C (a j : ℤ) * match j with
    | .inl m => rename some (monomial m.val (1 : ℤ))
    | .inr k => X none ^ (k.val + 1)

/-- The fixed input list including the single constant column. -/
def family (v : Fin h → V.α) (a : ScalarInputs V.α R → ℕ) :
    Request h d ⊕ Option (ScalarInputs V.α R) → MvPolynomial (Option V.α) ℤ
  | .inl j => lie (V := V) v j
  | .inr none => 1
  | .inr (some j) => input (V := V) a j

variable {A : Type} [CommRing A]

/-- Evaluate the coefficient of the duplicate slot on the original Lie entries. -/
theorem lie_eval (v : Fin h → V.α) (j : Request h d) (x : Option V.α → A) :
    aeval x (lie (V := V) v j) = ∏ i, (x (some (v i)) - 1) ^ j.exp i := by
  simp only [lie, map_prod, map_pow, map_sub, aeval_X, map_one]

/-- The same fixed scale acts on both kinds of input and every target algebra. -/
theorem input_eval (a : ScalarInputs V.α R → ℕ) (j : ScalarInputs V.α R)
    (x : Option V.α → A) :
    aeval x (input (V := V) a j) = (a j : A) * match j with
      | .inl m => PolyAction.monoEval m.val (x ∘ some)
      | .inr k => x none ^ (k.val + 1) := by
  cases j <;> simp [input, aeval_rename, aeval_monomial, PolyAction.monoEval]

variable {F : Type} [Field F] [NumberField F] {θ : F} {p : Nat.Primes}

/-- One common constant for the cleared finite list, before the level. -/
theorem bounds (F : Type) [Field F] [NumberField F] {I : Type} [Finite I]
    (w : I → MvPolynomial (Option V.α) ℤ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 1 ≤ t → ∀ i,
      let f := map (algebraMap ℤ F) (w i)
      (∀ m, IsIntegral ℤ (f.coeff m)) ∧
      (f.totalDegree : ℝ) ≤ c * t ∧
      (∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom f‖) ≤ exp (c * t) := by
  let g := fun i => map (algebraMap ℤ F) (w i)
  let size := fun i => ∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom (g i)‖
  obtain ⟨c, hc⟩ := Finite.exists_le fun i => max ((g i).totalDegree : ℝ) (size i)
  have hp : 0 ≤ max c 0 := le_max_right ..
  refine ⟨_, hp, ?_⟩
  intro t ht i f
  have h := (hc i).trans ((le_max_left c 0).trans (le_mul_of_one_le_right hp ht))
  refine ⟨fun m => ?_, (le_max_left ..).trans h, ((le_max_right ..).trans h).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))⟩
  change IsIntegral ℤ (AddMonoidAlgebra.coeff (map (algebraMap ℤ F) (w i)) m)
  rw [coeff_map]
  exact isIntegral_algebraMap

end
end SectionConjecture.LogBound.Coding.SmallColumns

namespace SectionConjecture.LogBound.Coding.SmallColumns

noncomputable section

open MvPolynomial Filter Real Scales PriceBounds Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials GroundRows
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R r : ℕ} (ι : F →+* K)
  (q : Pair V p θ R) (b : Polynomials V q.β R)

/-- All point and time variables are displaced independently. -/
def onSlots (e : K →+* ℂ) (z : output V → ℂ) (d : ℕ) (P : MvPolynomial (Option V.α) K) :=
  eval ((Ambient.coord d z ∘ position V) ∘ point V)
    (map ((algebraMap ℂ (Ambient.Space ℂ (output V) d)).comp e) P)

/-- The same support bounds and response for every shared slot. -/
def Shared (B : Band) (k : ℝ) (r : ℕ) (P : MvPolynomial (Option V.α) K)
    (u : IntegerEncodingPolynomial (arity V)) : Prop :=
  let g := code B false r R k
  ‖u‖ ≤ k ^ (5 + code.feeDegree (arity V) R) ∧
  (∀ m ∈ u.support, 0 < m .u ∧ m .u ≤ ⌈k ^ (4 * B.upper)⌉₊ ∧
    m .c = 0 ∧ m .w = 0 ∧ (m .b : ℝ) ≤ ordinary B k * m .u ∧ m .j ≤ R * m .u ∧
    (m .t : ℝ) ≤ k ^ B.τ₁ * m .u ∧ ∀ i, (m (.x i) : ℝ) ≤ k ^ B.τ₁ * m .u) ∧
  ∀ (e : K →+* ℂ) (z : output V → ℂ), z (.inl (.inr ())) = e (ι q.β) →
    ∀ {D} (base : Base D g.H z) (d : ℕ), d ≤ R →
      (r - 1).factorial * response (letter d z) r g.K u =
        (base.unit R d).val * ((q.a * b.a : ℕ) * onSlots e z d P)

/-- Use the equation code unchanged at its reserved position. -/
theorem equation {B : Band} {k : ℝ} {P : MvPolynomial V.α K}
    {u : IntegerEncodingPolynomial (arity V)} (h : Encodes ι q b B k r P u) :
    Shared ι q b B k r (rename some P) u := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro e z hz D base d hle
  rw [h.2.2 e z hz base d hle, onSlots, map_rename, eval_rename]
  rfl

/-- Simultaneous transmission of the fixed integer polynomials. -/
theorem transmit_fixed (B : Band) (hr : 0 < r) (hR : r ≤ R)
    {I : Type} [Finite I] (w : I → MvPolynomial (Option V.α) ℤ) :
    ∀ᶠ k : ℝ in atTop, ∀ i, ∃ u, Shared ι q b B k r (map (algebraMap ℤ K) (w i)) u := by
  obtain ⟨c, _, h⟩ := bounds (V := V) F w
  filter_upwards [eventually_ge_atTop 1, transmit_shared q b B hr hR c] with k hk hh
  have he : 0 ≤ B.τ₁ / 2 := by
    have := code.upper_pos B
    unfold Band.τ₁ Band.lower
    positivity
  intro i
  obtain ⟨hi, hd, hn⟩ := h _ (one_le_rpow hk he) i
  obtain ⟨u, hu, hm, hv⟩ := hh hi hd hn
  refine ⟨u, hu, hm, ?_⟩
  intro e z hz D base d hle
  rw [hv (e.comp ι).toRatAlgHom z hz base d hle, value, onSlots,
    MvPolynomial.map_map, MvPolynomial.map_map]
  have hi : ∀ φ : ℤ →+* Ambient.Space ℂ (output V) d, φ = Int.castRingHom _ := by
    intro φ
    ext
    simp
  simp only [hi]

end
end SectionConjecture.LogBound.Coding.SmallColumns
