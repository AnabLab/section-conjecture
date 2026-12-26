import SectionConjecture.LogBound.ShutterRoots.Field

/-!
# Stationary roots at the end of the ramp

Proof-OrdinaryRun §§1, 3 and Proof-ScalarJunction. Choose the
marked constants over a field containing the moving coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters VolumeComparison Puiseux
open Coding.OutputJets ShutterMonomials
open scoped Classical

variable {K : Type} [Field K] {N D : ℕ} {g : EncodingParameters} {β θ : K}

/-- One marking of all the stationary roots. The two letters at
value 2 use the same root but have separate positions. The last
root is the marking used when time is held constant. -/
structure Marking (N D : ℕ) (g : EncodingParameters) (β θ : K) where
  ζ : K
  primitive : IsPrimitiveRoot ζ N
  X : Fin 4 → K
  roots : ShutterMonomials.Roots N D g β X
  ρ : K
  mid : ρ ^ N = 1 + θ
  time : K
  clock : time ^ N = θ

variable {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)

/-- Use the supplied primitive root in order to preserve compatibility
with other root orders. Adjoin all the required radicals at once. -/
theorem exists_marking (E : IntermediateField ℚ qbar) [FiniteDimensional ℚ E]
    {ζ : qbar} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (hD : 0 < D)
    (g : EncodingParameters) (β θ : F) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧ E ≤ K ∧
      ∃ (ι : F →+* K) (a : Marking N D g (ι β) (ι θ)),
        (algebraMap K qbar).comp ι = φ ∧ algebraMap K qbar a.ζ = ζ := by
  let b : Fin 6 → qbar := ![φ β, 2, (D : qbar)⁻¹, g.H, 1 + φ θ, φ θ]
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (b i) hN
  obtain ⟨K, hK, he, ι, x, hi, hx⟩ := cover φ E (fun i : Option (Fin 6) => i.elim ζ y)
  let σ := algebraMap K qbar
  have hζ' : σ (x none) = ζ := hx none
  have hi' (z : F) : σ (ι z) = φ z := DFunLike.congr_fun hi z
  have h (i : Fin 6) : σ (x (some i) ^ N) = b i := by
    rw [map_pow, show σ (x (some i)) = y i from hx _, hy]
  have hr : ShutterMonomials.Roots N D g (ι β)
      ![x (some 0), x (some 1), x (some 2), x (some 3)] := by
    constructor <;> apply σ.injective
    · rw [hi']
      exact h 0
    · rw [map_ofNat]
      exact h 1
    · change σ (D * x (some 2) ^ N) = σ 1
      rw [map_mul, map_natCast, h, map_one]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hD.ne')
    · rw [map_natCast]
      exact h 3
  have hm : x (some 4) ^ N = 1 + ι θ := by
    apply σ.injective
    rw [h, map_add, map_one, hi']
    rfl
  have ht : x (some 5) ^ N = ι θ := σ.injective ((h 5).trans (hi' θ).symm)
  have hζK : IsPrimitiveRoot (x none) N :=
    IsPrimitiveRoot.of_map_of_injective (f := σ) (hζ'.symm ▸ hζ) σ.injective
  exact ⟨K, hK, he, ι, ⟨x none, hζK, _, hr, x (some 4), hm, x (some 5), ht⟩, hi, hζ'⟩

end
end SectionConjecture.LogBound.ShutterRoots
