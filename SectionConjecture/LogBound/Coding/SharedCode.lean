import SectionConjecture.LogBound.Coding.SharedRows

/-!
# The shared code of the cleared equation block

Pocode 148–193. The same finite code is available for each
cleared row, across the full list of embeddings and jet orders.
Read its response using the original equation over the large field.
-/

namespace SectionConjecture.LogBound.Coding.GroundRows

noncomputable section

open MvPolynomial Filter Real Scales PriceBounds Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials RationalRows
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {K : Type} [Field K] {F : Type} [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R r : ℕ} (ι : F →+* K)
  (q : Pair V p θ R) (b : Polynomials V q.β R)

/-- The row on the original point coordinates. The other slots
belong to the encoder and the transport. -/
def onPoints (e : K →+* ℂ) (z : output V → ℂ) (d : ℕ) (P : MvPolynomial V.α K) :=
  eval (fun i => Ambient.coord d z (.inl (.inl i)))
    (map ((algebraMap ℂ (Ambient.Space ℂ (output V) d)).comp e) P)

/-- Inserting the time slot has no effect on the shared equation. -/
theorem at_points {g : MvPolynomial V.α F} {P : MvPolynomial V.α K}
    (hg : map ι g = P) (e : K →+* ℂ) (z : output V → ℂ) (d : ℕ) :
    value (e.comp ι).toRatAlgHom z d (rename some g) = onPoints e z d P := by
  rw [value, onPoints, ← hg, MvPolynomial.map_map, map_rename, eval_rename]
  rfl

/-- Price, support and all conjugate responses of a shared equation code. -/
def Encodes (B : Band) (k : ℝ) (r : ℕ) (P : MvPolynomial V.α K)
    (u : IntegerEncodingPolynomial (arity V)) : Prop :=
  let g := code B false r R k
  ‖u‖ ≤ k ^ (5 + code.feeDegree (arity V) R) ∧
  (∀ m ∈ u.support, 0 < m .u ∧ m .u ≤ ⌈k ^ (4 * B.upper)⌉₊ ∧
    m .c = 0 ∧ m .w = 0 ∧ (m .b : ℝ) ≤ ordinary B k * m .u ∧ m .j ≤ R * m .u ∧
    (m .t : ℝ) ≤ k ^ B.τ₁ * m .u ∧ ∀ i, (m (.x i) : ℝ) ≤ k ^ B.τ₁ * m .u) ∧
  ∀ (e : K →+* ℂ) (z : output V → ℂ), z (.inl (.inr ())) = e (ι q.β) →
    ∀ {D} (base : Base D g.H z) (d : ℕ), d ≤ R →
      (r - 1).factorial * response (letter d z) r g.K u =
        (base.unit R d).val * ((q.a * b.a : ℕ) * onPoints e z d P)

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {J : Type} {w : V.α → ℕ} {a : ℕ} {f : ℕ → J → MvPolynomial V.α K} (L : Bound w a f)

/-- The admissible growth depends on the exponent fixed before
the torus presentation. All unused equation slots are admitted. -/
theorem transmit_rows_over (B : Band) (hι : RowsOver ι f)
    (hr : 0 < r) (hR : r ≤ R) :
    ∀ᶠ k : ℝ in atTop, ∀ l : ℕ, ((2 : ℝ) ^ l) ^ a ≤ k ^ (B.τ₁ / 2) →
      ∀ P : MvPolynomial V.α K, (P = 0 ∨ ∃ j, P = L.rows l R j) →
        ∃ u, Encodes ι q b B k r P u := by
  obtain ⟨c, _, hc⟩ := shared_rows_over ι L hι R
  filter_upwards [transmit_shared q b B hr hR c] with k h
  intro l hl P hp
  have ht := (one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := l)) (n := a)).trans hl
  obtain ⟨g, hg, _, hi, hd, hn⟩ := hc _ l ht hl P hp
  obtain ⟨u, hu, hm, he⟩ := h hi hd hn
  refine ⟨u, hu, hm, ?_⟩
  intro e z hz D base d hle
  rw [← at_points ι hg e z d]
  exact he (e.comp ι).toRatAlgHom z hz base d hle

/-- Specialization when all constants in the given bound lie in the chosen field. -/
theorem transmit_rows (B : Band) (hι : (L.ground.field : Set K) ⊆ Set.range ι)
    (hr : 0 < r) (hR : r ≤ R) :
    ∀ᶠ k : ℝ in atTop, ∀ l : ℕ, ((2 : ℝ) ^ l) ^ a ≤ k ^ (B.τ₁ / 2) →
      ∀ P : MvPolynomial V.α K, (P = 0 ∨ ∃ j, P = L.rows l R j) →
        ∃ u, Encodes ι q b B k r P u :=
  transmit_rows_over ι q b L B (RowsOver.of_bound L hι) hr hR

end
end SectionConjecture.LogBound.Coding.GroundRows
