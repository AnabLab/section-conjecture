module

public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparison

/-!
# Invariant complements on degree-one étale cohomology

Apply the assembled Mumford–Tate theorem to one smooth projective scheme.
Only the cohomology statement is needed in the Tate module comparison.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open scoped BigOperators

namespace SectionConjecture.Standard

local instance primeFact (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

private theorem complementary_of_intertwines {k Γ V X : Type*}
    [Field k] [Monoid Γ] [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]
    (ρ : Representation k Γ X) (hρ : ρ.IsSemisimpleRepresentation)
    (s : Γ → V →ₗ[k] V) (c : V ≃ₗ[k] X) (hc : ∀ τ v, ρ τ (c v) = c (s τ v))
    (W : Submodule k V) (hW : ∀ τ v, v ∈ W → s τ v ∈ W) :
    ∃ W' : Submodule k V, IsCompl W W' ∧ ∀ τ v, v ∈ W' → s τ v ∈ W' := by
  let W₀ : Subrepresentation ρ :=
    { toSubmodule := W.map c.toLinearMap
      apply_mem_toSubmodule := by
        intro τ x hx
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
        refine Submodule.mem_map.mpr ⟨s τ v, hW τ v hv, ?_⟩
        exact (hc τ v).symm }
  obtain ⟨Q, hQ⟩ := exists_isCompl W₀
  have hQ' : IsCompl W₀.toSubmodule Q.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule (disjoint_iff.mp hQ.disjoint)),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hQ.codisjoint))⟩
  have he : W₀.toSubmodule.map c.symm.toLinearMap = W := by
    change (W.map c.toLinearMap).map c.symm.toLinearMap = W
    rw [← Submodule.map_comp]
    simp
  refine ⟨Q.toSubmodule.map c.symm.toLinearMap, he ▸ Submodule.isCompl_map c.symm hQ', ?_⟩
  intro τ v hv
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
  refine ⟨ρ τ x, Q.apply_mem_toSubmodule τ hx, ?_⟩
  change c.symm (ρ τ x) = s τ (c.symm x)
  apply c.injective
  rw [c.apply_symm_apply, ← hc, c.apply_symm_apply]

/-- On the base change of a smooth projective scheme over a number field,
the arithmetic degree-one étale cohomology action admits invariant complements. -/
theorem exists_semisimple_geometric_pullET {K : Type} [Field K] [NumberField K]
    (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (Z : SchFT L)
    (f : Z.X ⟶ Y.X) (pb : IsPullback f Z.π Y.π (Sp.map (algebraMap K L))) (p : Nat.Primes) :
    ∃ (g : Gal(L/K) → (Z.X ⟶ Z.X))
      (hg : ∀ τ, g τ ≫ Z.π = Z.π ≫ Sp.map (τ : Gal(L/K)).toRingHom),
      (∀ τ, g τ ≫ f = f) ∧
        ∀ W : Submodule ℚ_[p] ((Cell.single Z).ET p 1),
          (∀ τ v, v ∈ W → (Cell.Along.single _ (g τ) (hg τ)).pullET p 1 v ∈ W) →
          ∃ W' : Submodule ℚ_[p] ((Cell.single Z).ET p 1), IsCompl W W' ∧
            ∀ τ v, v ∈ W' → (Cell.Along.single _ (g τ) (hg τ)).pullET p 1 v ∈ W' := by
  classical
  let hMT := Claim.Theorem.assembled
  let cK := hMT.field K (IntermediateField.fg_top_iff.mpr inferInstance)
  obtain ⟨s⟩ := cK.embeds
  obtain ⟨t, ht⟩ := cK.extends_closure s L
  obtain ⟨m, ⟨r⟩⟩ := hMT.frames.fin (Cell.single Y) s 1
  obtain ⟨_, _, _, hall⟩ := cK.everywhere s Unit (fun _ ↦ Fin m) (fun _ ↦ Y)
    (fun _ ↦ hs) (fun _ ↦ hp) (fun _ ↦ 1) (fun _ ↦ r)
  obtain ⟨ρ, σ, hrep, hσ, hsucc⟩ := hall L t ht p
  obtain ⟨_, hrep'⟩ := hrep ()
  obtain ⟨b, _, hmat⟩ := hrep' Z f pb
  choose g hg hgf hmatrix using hmat
  refine ⟨g, hg, hgf, ?_⟩
  let d : (Σ _ : Unit, Fin m) ≃ Fin m := Equiv.uniqueSigma (fun _ : Unit ↦ Fin m)
  let c := b.equivFun.trans (LinearEquiv.funCongrLeft ℚ_[p] ℚ_[p] d)
  let T (τ : Gal(L/K)) := (Cell.Along.single _ (g τ) (hg τ)).pullET p 1
  apply complementary_of_intertwines (Groups.toRep σ) hsucc.2.1 T c
  intro τ v
  funext ⟨u, j⟩
  cases u
  change ((σ τ).val *ᵥ (fun I : Σ _ : Unit, Fin m ↦ b.equivFun v I.2)) ⟨(), j⟩ =
    b.equivFun (T τ v) j
  calc
    _ = ((ρ () τ).val *ᵥ b.equivFun v) j := by
      rw [hσ]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_unique,
        Matrix.blockDiagonal'_apply_eq]
    _ = _ := by
      rw [hmatrix]
      exact congrFun (LinearMap.toMatrix_mulVec_repr b b (T τ) v) j

end SectionConjecture.Standard

end
