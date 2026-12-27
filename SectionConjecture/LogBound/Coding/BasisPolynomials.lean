import SectionConjecture.LogBound.Coding.ComponentPolynomials
import SectionConjecture.LogBound.Coding.ClearedBasis

/-!
# The finite collection of integral-basis polynomials

Proof-Bands §3 and pocode 135–162. Choose one polynomial in the
basis coordinate for every member of an integral basis. Keep one
fixed clearing multiplier over all indices, conjugates and jet orders.
-/

namespace SectionConjecture.LogBound.Coding.Components

noncomputable section

open MvPolynomial NumberField IntermediateField Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {F : Type} [Field F] [NumberField F] {V : FI} {β : F} {R : ℕ}

/-- Integral representatives for the fixed interpolants. -/
structure Polynomials (V : FI) (β : F) (R : ℕ) where
  a : ℕ
  pos : 0 < a
  p : Index F → MvPolynomial (Option (withBasis V).α) ℤ
  eval : ∀ (σ : F →ₐ[ℚ] ℂ) (z : output V → ℂ), z (.inl (.inr ())) = σ β →
    ∀ d : ℕ, d ≤ R → ∀ i,
      aeval (Ambient.coord d z ∘ position V) (map (algebraMap ℤ ℚ) (p i)) =
        a * algebraMap ℂ (Ambient.Space ℂ (output V) d) (σ (integralBasis F i))

namespace Polynomials

theorem exists_for (V : FI) (hβ : ℚ⟮β⟯ = ⊤) (hR : 0 < R) :
    Nonempty (Polynomials V β R) := by
  choose b _ hb using fun i => Interpolation.constant_jet V hβ (integralBasis F i) hR
  let f : Index F → Payload V :=
    fun i => Polynomial.aeval (X (some (.inr ()))) (b i)
  obtain ⟨a, ha, h⟩ := clear_family f
  choose p hp using h
  refine ⟨⟨a, ha, p, fun σ z hz d hd i => ?_⟩⟩
  rw [hp, map_mul, aeval_C, map_natCast]
  have he := hb i σ z hz d hd
  rw [Interpolation.insert_eval] at he
  unfold f
  rw [← Polynomial.aeval_algHom_apply, aeval_X]
  exact congrArg (fun x : Ambient.Space ℂ (output V) d => a * x) he

variable (b : Polynomials V β R)

/-- Uniform increase in total degree. -/
def degree := Finset.univ.sup fun i => (map (algebraMap ℤ ℚ) (b.p i)).totalDegree

/-- One norm comparison constant for the full collection. -/
def price := ∑ i, ‖map (algebraMap ℤ ℚ) (b.p i)‖ * weight i

theorem price_nonneg : 0 ≤ b.price :=
  Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (weight_nonneg i)

/-- Reserve the basis slot in the output without disturbing time. -/
def point (V : FI) : Option V.α → Option (withBasis V).α := Option.map Sum.inl

variable (f : MvPolynomial (Option V.α) F)

/-- Rational payload including the fixed multiplier a. The original
moving denominator has not yet been applied. -/
def expand : Payload V :=
  ∑ i, map (algebraMap ℤ ℚ) (b.p i) * rename (point V) (component f i)

theorem expand_degree : (b.expand f).totalDegree ≤ b.degree + f.totalDegree := by
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun i hi => ?_)
  exact (totalDegree_mul ..).trans (Nat.add_le_add
    (Finset.le_sup (f := fun j => (map (algebraMap ℤ ℚ) (b.p j)).totalDegree) hi)
    ((totalDegree_rename_le ..).trans (component_degree f i)))

theorem expand_norm :
    ‖b.expand f‖ ≤ b.price * ∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom f‖ := by
  unfold price
  rw [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_assoc]
  exact norm_mul_le_of_le le_rfl ((norm_rename_le ..).trans (component_norm f i))

/-- Only D must be paid by the moving denominator shaper. -/
theorem expand_clear {D : ℕ} (h : ∀ m, IsIntegral ℤ (D * f.coeff m)) :
    ∃ q : MvPolynomial (Option (withBasis V).α) ℤ,
      map (algebraMap ℤ ℚ) q = C (D : ℚ) * b.expand f := by
  choose p hp using fun i => component_clear f i h
  refine ⟨∑ i, b.p i * rename (point V) (p i), ?_⟩
  rw [map_sum, expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_rename, hp, map_mul, rename_C]
  ring

/-- Exact whole-jet equality. The right side uses the original number
field polynomial, the nominated embedding and the ordinary point
and time displacements. -/
theorem expand_eval (σ : F →ₐ[ℚ] ℂ) {z : output V → ℂ} (hz : z (.inl (.inr ())) = σ β)
    {d : ℕ} (hd : d ≤ R) :
    let π := (IsScalarTower.toAlgHom ℚ ℂ (Ambient.Space ℂ (output V) d)).comp σ
    let x := Ambient.coord d z ∘ position V
    aeval x (b.expand f) = b.a * MvPolynomial.eval (x ∘ point V) (map π.toRingHom f) := by
  intro π x
  rw [expand, map_sum, reassemble f π, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_rename, b.eval σ z hz d hd, map_mul, eval_C, ← eval₂_eq_eval_map, mul_assoc]
  rfl

end Polynomials
end
end SectionConjecture.LogBound.Coding.Components
