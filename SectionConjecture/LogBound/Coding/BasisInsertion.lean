import SectionConjecture.LogBound.Coding.ConjugateJets
import SectionConjecture.LogBound.Coding.EndpointJets

/-!
# Inserting the rational basis interpolants into the finite code

Proof-Bands §3 and pocode 135–162. The input polynomial only uses
the basis slot, which is shared by both lists. The output jets can
vary in all directions, including the basis displacement.
-/

namespace SectionConjecture.LogBound.Coding.Interpolation

noncomputable section

open Equations.Jet OutputJets JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open IntermediateField Polynomial

variable {F : Type} [Field F] [NumberField F] {β : F}
  {V : FI} {z : output V → ℂ} {d N : ℕ}

/-- The input slot for the primitive element, distinct from the
point variables and from time. -/
def basisSlot (V : FI) : Key (arity V) := key V (some (.inr ()))

/-- An ordinary rational polynomial of the one basis variable. -/
def insert (V : FI) (b : ℚ[X]) : MvPolynomial (Key (arity V)) ℚ :=
  aeval (MvPolynomial.X (basisSlot V)) b

theorem insert_eval (b : ℚ[X]) :
    MvPolynomial.aeval (letter d z ∘ port) (insert V b) =
      aeval (Ambient.coord d z (.inl (.inr ()))) b := by
  rw [insert, ← aeval_algHom_apply, MvPolynomial.aeval_X, Function.comp_apply,
    basisSlot, letter_key]
  rfl

/-- One input for all centres, orders, and embeddings. In a scalar
change the full mixed jet agrees with the embedded constant. -/
theorem constant_jet (V : FI) (hβ : ℚ⟮β⟯ = ⊤) (e : F) (hN : 0 < N) :
    ∃ b : ℚ[X], b.natDegree < N * Module.finrank ℚ F ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) (z : output V → ℂ), z (.inl (.inr ())) = σ β →
        ∀ d : ℕ, d ≤ N → MvPolynomial.aeval (letter d z ∘ port) (insert V b) =
          algebraMap ℂ (Ambient.Space ℂ (output V) d) (σ e) := by
  obtain ⟨b, hb, h⟩ := interpolate hβ e hN
  refine ⟨b, hb, fun σ z hz d hd => ?_⟩
  let π := (IsScalarTower.toAlgHom ℚ ℂ (Ambient.Space ℂ (output V) d)).comp σ
  rw [insert_eval]
  have hπ : π β = algebraMap ℂ (Ambient.Space ℂ (output V) d) (σ β) := rfl
  refine h π _ ?_
  rw [Ambient.coord, hz, hπ, add_sub_cancel_right]
  exact OutputJets.nil d hd _

/-- The interpolated coefficient has a fixed denominator, however
many of its conjugates or orders are used. Both prescribed switches
can be included when clearing that denominator. -/
theorem theta_switches (V : FI) (hβ : ℚ⟮β⟯ = ⊤) (θ : F) (hN : 0 < N) :
    ∃ (fixed : MvPolynomial (Key (arity V)) ℚ) (a : ℕ), 0 < a ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) (z : output V → ℂ), z (.inl (.inr ())) = σ β →
        ∀ d : ℕ, d ≤ N → MvPolynomial.aeval (letter d z ∘ port) fixed =
          algebraMap ℂ (Ambient.Space ℂ (output V) d) (σ θ)) ∧
      (∀ U ∈ ({-1, difference fixed} : Set (MvPolynomial (Key (arity V)) ℚ)),
        ∃ s : MvPolynomial (Motion (arity V)) ℤ, MvPolynomial.map (algebraMap ℤ ℚ) s =
          MvPolynomial.C (a : ℚ) * -switchAt U (switchPoly N)) := by
  obtain ⟨b, _, hb⟩ := constant_jet V hβ θ hN
  let U : Bool → MvPolynomial (Key (arity V)) ℚ :=
    fun i => if i then difference (insert V b) else -1
  obtain ⟨a, ha, h⟩ := fixed_switches (fun _ => N) U
  refine ⟨insert V b, a, ha, hb, ?_⟩
  rintro _ (rfl | h')
  · exact h false
  · obtain rfl := Set.mem_singleton_iff.mp h'
    exact h true

end
end SectionConjecture.LogBound.Coding.Interpolation
