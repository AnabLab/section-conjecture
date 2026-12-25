import SectionConjecture.Standard.TateFormAlgClosed
import SectionConjecture.Standard.PoitouTate

/-!
# A Galois-equivariant pairing on the Tate module in characteristic zero

For an abelian variety `A` over a field `K` of characteristic zero, the Tate form over `K̄`
(`hasTateForm_of_isAlgClosed`, `Standard/TateFormAlgClosed.lean`) gives a nondegenerate
Galois-equivariant pairing `T_pA × T_pA → ℤ_p(1)` (`exists_topPairing_of_hasTateForm`), which
proves `Standard.exists_topPairing_globalTateRep`.
-/

open TauCeti SAV AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison
open SectionConjecture.LogBound.Vertical (base base_map model model_abVar points points_map
  points_symm)

namespace SectionConjecture.Standard

noncomputable section

/-! ### The pairing -/

section Pairing

variable {p : ℕ} [Fact p.Prime]

variable {K : Type} [Field K] [CharZero K] {A : AbVar K} {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb]

/-- **A Tate form gives a nondegenerate pairing `T_pA × T_pA → ℤ_p(1)`.** Identify `ℤ_p(1)` with
`ℤ_p` (`PadicTateTwist.nonempty_linearEquiv`): `Gal(K̄/K)` acts on it by the cyclotomic character
(`PadicTateTwist.galoisRepresentation_apply_eq_smul`), as on the values of the form. -/
theorem exists_topPairing_of_hasTateForm (h : HasTateForm A Kb p) :
    ∃ e : TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p),
      ∀ x, (∀ y, e.bil x y = 0) → x = 0 := by
  obtain ⟨e, he, hnd⟩ := h
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  have : CharZero Kb := charZero_of_injective_algebraMap (algebraMap K Kb).injective
  obtain ⟨ψ⟩ := PadicTateTwist.nonempty_linearEquiv p Kb
  let bil : TateModule p (A.Point Kb) →ₗ[ℤ_[p]] TateModule p (A.Point Kb) →ₗ[ℤ_[p]]
      PadicTateTwist p Kb := (LinearMap.flip e).compr₂ ψ.symm.toLinearMap
  have hbil (σ : Gal(Kb/K)) (x y : TateModule p (A.Point Kb)) :
      bil (TateModule.mapLinearMap (A.map σ.toAlgHom) x)
        (TateModule.mapLinearMap (A.map σ.toAlgHom) y) =
        PadicTateTwist.galoisRepresentation σ (bil x y) := by
    simp only [bil, LinearMap.compr₂_apply, LinearMap.flip_apply, LinearEquiv.coe_coe, he,
      PadicTateTwist.galoisRepresentation_apply_eq_smul, ← map_smul, smul_eq_mul]
  refine ⟨⟨bil, TateModule.continuous_bilinear bil, fun σ x y ↦ hbil σ x y⟩,
    fun x hx ↦ hnd x fun y ↦ ψ.symm.injective ((hx y).trans (map_zero _).symm)⟩

end Pairing

end

end SectionConjecture.Standard
