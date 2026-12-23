import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import SectionConjecture.LogBound.Division.Compare

/-!
# Algebraicity descends through multiplication

The one-step height argument of Lemma 12.2 (`lem:equations`)
will be applied in an ultrapower. This part is purely algebraic.
If the entries of the target tuple are in a subfield, every
derivation over that subfield annihilates the original tuple,
by the tangent injectivity of multiplication. In characteristic
zero this is precisely the algebraicity criterion.
-/

open SAV TrivSqZeroExt OAI.NumberTheory.Transcendence.FieldDerivation

namespace SectionConjecture.LogBound.RelativeHeight

open AV Vertical Division

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {F : Subfield K} {G : AbVar k} {O : OriginChart G}

/-- All derivations over F vanish on F. -/
theorem deriv_of_mem (D : Derivation F K K) {x : K} (hx : x ∈ F) : D x = 0 :=
  D.map_algebraMap (⟨x, hx⟩ : F)

/-- Lift to dual numbers by adjoining the derivative in the second component. -/
def prolongation (hk : ∀ x, algebraMap k K x ∈ F) (D : Derivation F K K) :
    K →ₐ[k] Dual K where
  toFun x := (x, D x)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := TrivSqZeroExt.ext rfl (map_add D x y)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    change D (x * y) = x * D y + D x * y
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y]
  commutes' x := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact deriv_of_mem D (hk x)

/-- For the entire map (12.6), including both Lie parts and the
section discrepancy, algebraicity follows from tangent injectivity. -/
theorem algebraic [CharZero K] (hk : ∀ x, algebraMap k K x ∈ F)
    {n D : ℕ} {V : Family G n} {s : V.Normalized O}
    {σ ρ : Type} {u : σ → O.R} (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (hD : (D : K) ≠ 0) {x y : Tuple O ρ n K} (h : Maps s D x y)
    (hp : ∀ j, y.entries u j ∈ F) (j : σ ⊕ ρ ⊕ Fin n) :
    IsAlgebraic F (x.entries u j) := by
  apply isAlgebraic_iff_deriv_zero.mpr
  intro D'
  let f := prolongation hk D'
  let g := prolongation hk (0 : Derivation F K K)
  have he : f ∘ y.entries u = g ∘ y.entries u := by
    funext r
    apply TrivSqZeroExt.ext
    · rfl
    · exact deriv_of_mem D' (hp r)
  exact congrArg TrivSqZeroExt.snd (congrFun (h.compare hD u hu f g rfl he) j)

end
end SectionConjecture.LogBound.RelativeHeight
