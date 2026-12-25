import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import SectionConjecture.AbelianVarieties.Cosets
import OAI.NumberTheory.ShaAV.Pow.Points
import OAI.NumberTheory.ShaAV.Statement.Points

/-! # Kummer translations under field extensions and subtraction -/

namespace SectionConjecture.Standard.KummerImage

variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]

/-- An `L`-automorphism of `Ω` restricts along any `L`-embedding `j : E → Ω` of a normal
extension `E / L`. The algebra structure on `Ω` given by `j` is local to this proof. -/
private theorem exists_restrict_along {E Ω : Type} [Field E] [Field Ω]
    [Algebra L E] [Algebra L Ω] [Normal L E] (j : E →ₐ[L] Ω) (σ : Ω ≃ₐ[L] Ω) :
    ∃ τ : E ≃ₐ[L] E, ∀ x : E, σ (j x) = j (τ x) := by
  let : Algebra E Ω := j.toRingHom.toAlgebra
  have : IsScalarTower L E Ω :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  exact ⟨σ.restrictNormal E, fun x => (AlgEquiv.restrictNormal_commutes σ E x).symm⟩

/-- Version of `exists_equivariant_embedding` for abstract extensions `E / L` (normal) and
`Ω / M` (algebraically closed), so that no concrete algebraic closure is ever unfolded. -/
private theorem exists_equivariant_of_closures {E Ω : Type} [Field E] [Field Ω]
    [Algebra L E] [Algebra k E] [IsScalarTower k L E] [Normal L E]
    [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [IsAlgClosed Ω] (i : L →ₐ[k] M) :
    ∃ j : E →ₐ[k] Ω,
      j.comp (IsScalarTower.toAlgHom k L E) = (IsScalarTower.toAlgHom k M Ω).comp i ∧
      ∀ σ : Ω ≃ₐ[M] Ω, ∃ τ : E ≃ₐ[L] E,
        (σ.toAlgHom.restrictScalars k).comp j = j.comp (τ.toAlgHom.restrictScalars k) := by
  have hk : ∀ x : k, algebraMap k Ω x = algebraMap M Ω (i (algebraMap k L x)) := fun x => by
    rw [i.commutes, IsScalarTower.algebraMap_apply k M Ω]
  let : Algebra L M := i.toRingHom.toAlgebra
  let : Algebra L Ω := ((algebraMap M Ω).comp i.toRingHom).toAlgebra
  have : IsScalarTower L M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq fun x => hk x
  let j₀ : E →ₐ[L] Ω := IsAlgClosed.lift
  have hj : ∀ x : L, j₀ (algebraMap L E x) = algebraMap M Ω (i x) := fun x => j₀.commutes x
  refine ⟨j₀.restrictScalars k, AlgHom.ext fun x => hj x, fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_restrict_along j₀ (σ.restrictScalars L)
  exact ⟨τ, AlgHom.ext fun x => hτ x⟩

/-- A `k`-embedding `i : L → M` extends to a `k`-embedding `j` of algebraic closures, and every
`M`-automorphism `σ` of `AlgebraicClosure M` restricts along `j` to an `L`-automorphism `τ` of
`AlgebraicClosure L`, i.e. `σ ∘ j = j ∘ τ`. -/
theorem exists_equivariant_embedding (i : L →ₐ[k] M) :
    ∃ j : AlgebraicClosure L →ₐ[k] AlgebraicClosure M,
      j.comp (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) =
        (IsScalarTower.toAlgHom k M (AlgebraicClosure M)).comp i ∧
      ∀ σ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M,
        ∃ τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L,
          (σ.toAlgHom.restrictScalars k).comp j =
            j.comp (τ.toAlgHom.restrictScalars k) :=
  exists_equivariant_of_closures (E := AlgebraicClosure L) (Ω := AlgebraicClosure M) i

end SectionConjecture.Standard.KummerImage

open SAV

namespace SectionConjecture.Standard.KummerImage

variable {k L M E : Type} [Field k] [Field L] [Field M] [Field E]
  [Algebra k L] [Algebra k M] [Algebra k E] {A : AbVar k}

section Action

variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω]

/-- An automorphism translates a division point by a specified constant point. -/
def Moves (R : A.Point Ω) (σ : Ω ≃ₐ[L] Ω) (t : A.Point k) : Prop :=
  A.map (σ.toAlgHom.restrictScalars k) R = R + A.map (Algebra.ofId k Ω) t

private theorem map_constant (f : M →ₐ[k] E) (t : A.Point k) :
    A.map f (A.map (Algebra.ofId k M) t) = A.map (Algebra.ofId k E) t := by
  rw [← A.map_comp]
  exact congrArg (fun g ↦ A.map g t) (AlgHom.ext f.commutes)

private theorem map_fixed (σ : Ω ≃ₐ[L] Ω) (y : A.Point L) :
    A.map (σ.toAlgHom.restrictScalars k) (A.map (IsScalarTower.toAlgHom k L Ω) y) =
      A.map (IsScalarTower.toAlgHom k L Ω) y := by
  rw [← A.map_comp]
  exact congrArg (fun g ↦ A.map g y) (AlgHom.ext σ.commutes)

variable {R : A.Point Ω} {σ τ : Ω ≃ₐ[L] Ω} {t u : A.Point k}

/-- Composition adds the translations. -/
theorem Moves.mul (h : Moves R σ t) (h' : Moves R τ u) : Moves R (σ * τ) (t + u) := by
  change A.map ((σ.toAlgHom.restrictScalars k).comp (τ.toAlgHom.restrictScalars k)) R = _
  rw [A.map_comp, h', map_add, h, map_constant, add_assoc, map_add]

/-- Inversion negates a translation. -/
theorem Moves.inv (h : Moves R σ t) : Moves R σ⁻¹ (-t) := by
  have he := congrArg (A.map ((σ⁻¹).toAlgHom.restrictScalars k)) h
  change A.map _ (A.map _ R) = A.map _ (_ + _) at he
  rw [← A.map_comp, show ((σ⁻¹).toAlgHom.restrictScalars k).comp (σ.toAlgHom.restrictScalars k) =
    AlgHom.id k Ω from AlgHom.ext fun x => σ.symm_apply_apply x, A.map_id, map_add, map_constant] at he
  unfold Moves
  rw [map_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  exact he.symm

/-- Taking a power multiplies the translation by the exponent. -/
theorem Moves.pow (h : Moves R σ t) (n : ℕ) : Moves R (σ ^ n) (n • t) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    change A.map (AlgHom.id k Ω) R = _
    rw [map_zero, add_zero, A.map_id]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact ih.mul h

end Action

/-- At every level the Kummer image of `y` is contained in the Kummer image of `P`.
The two points can have different fields of definition. -/
def Covers (P : A.Point L) (y : A.Point M) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ Q : A.Point (AlgebraicClosure L),
    n • Q = A.map (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) P →
    ∃ R : A.Point (AlgebraicClosure M),
      n • R = A.map (IsScalarTower.toAlgHom k M (AlgebraicClosure M)) y ∧
      ∀ σ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M,
        ∃ (t : A.Point k) (τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L),
          Moves R σ t ∧ Moves Q τ t

namespace Covers

variable {P : A.Point L} {y z : A.Point M}

/-- The Kummer translations of any division point are constant torsion points. -/
theorem refl [CharZero k] [IsAlgClosed k] (P : A.Point L) : Covers P P := by
  intro n hn Q hQ
  refine ⟨Q, hQ, fun σ ↦ ?_⟩
  let f := σ.toAlgHom.restrictScalars k
  have h : n • (A.map f Q - Q) = 0 := by
    rw [smul_sub, ← map_nsmul, hQ, map_fixed, sub_self]
  obtain ⟨t, -, ht⟩ := PowAPI.desc A hn (Algebra.ofId k (AlgebraicClosure L)) _ h
  have hm : Moves Q σ t := by
    unfold Moves
    rw [ht, add_comm, sub_add_cancel]
  exact ⟨t, σ, hm, hm⟩

/-- Passing to a larger field can only shrink the Kummer image. -/
theorem map (h : Covers P y) (i : M →ₐ[k] E) : Covers P (A.map i y) := by
  intro n hn Q hQ
  obtain ⟨R, hR, hσ⟩ := h n hn Q hQ
  obtain ⟨j, hj, hj'⟩ := exists_equivariant_embedding i
  refine ⟨A.map j R, ?_, fun σ ↦ ?_⟩
  · rw [← map_nsmul, hR, ← A.map_comp, hj, A.map_comp]
  obtain ⟨ρ, hρ⟩ := hj' σ
  obtain ⟨t, τ, ht, hτ⟩ := hσ ρ
  refine ⟨t, τ, ?_, hτ⟩
  unfold Moves
  rw [← A.map_comp, hρ, A.map_comp, ht, map_add, map_constant]

/-- The image for a difference is contained in the sum of the two Kummer images. -/
theorem sub (hy : Covers P y) (hz : Covers P z) : Covers P (y - z) := by
  intro n hn Q hQ
  obtain ⟨R, hR, hσ⟩ := hy n hn Q hQ
  obtain ⟨S, hS, hσ'⟩ := hz n hn Q hQ
  refine ⟨R - S, by rw [smul_sub, hR, hS, map_sub], fun σ ↦ ?_⟩
  obtain ⟨t, τ, ht, hτ⟩ := hσ σ
  obtain ⟨u, ρ, hu, hρ⟩ := hσ' σ
  refine ⟨t + -u, τ * ρ⁻¹, ?_, hτ.mul hρ.inv⟩
  unfold Moves
  rw [map_sub, ht, hu, map_add, map_neg]
  abel

end Covers
end SectionConjecture.Standard.KummerImage
