import SectionConjecture.LogBound.SheetField
import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.MassConstruction
import Mathlib.FieldTheory.CardinalEmb

/-!
# A single split product-formula law for arbitrary finite extensions

We use the spread theorem of S, Lean ProductFormula/MassConstruction.lean,
lines 579–590. The number of representatives can be bounded by the
field degree, independently of the number of coordinates needed to
describe the extra roots. This version concerns product-formula laws.
-/

open Filter Metric IntermediateField
open OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation
open OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula
open OAI.NumberTheory.Transcendence.Schanuel.Places hiding Law

namespace SectionConjecture.LogBound.Approximation

noncomputable section

variable {p m : ℕ} [Fact p.Prime] {a : Fin m → ℂ}

/-- Compress all automorphisms fixing the parameters to a list of size at
most the extension degree. Two automorphisms with the same restriction
to the field D are interchangeable for any event determined by D. -/
theorem representatives (a : Fin m → ℂ) (D : IntermediateField (adjoin ℚ (Set.range a)) ℂ)
    [FiniteDimensional (adjoin ℚ (Set.range a)) D] :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (g : J → Arch),
      Fintype.card J ≤ Module.finrank (adjoin ℚ (Set.range a)) D ∧
      (∀ j i, g j (a i) = a i) ∧
      ∀ h : Arch, (∀ i, h (a i) = a i) → ∃ j, ∀ z : D, g j z = h z := by
  classical
  let F := adjoin ℚ (Set.range a)
  let res : (ℂ ≃ₐ[F] ℂ) → (D →ₐ[F] ℂ) := fun h => h.toAlgHom.comp D.val
  let J := Set.range res
  have : Nonempty J := ⟨⟨_, AlgEquiv.refl, rfl⟩⟩
  have : Fintype J := Fintype.ofFinite J
  choose g hg using fun j : J => j.property
  refine ⟨J, inferInstance, inferInstance, fun j => (g j).restrictScalars ℚ, ?_, ?_, ?_⟩
  · exact (Fintype.card_le_of_injective (fun j : J => j.val) Subtype.val_injective).trans_eq
      (AlgHom.card F D ℂ)
  · intro j i
    exact (g j).commutes ⟨a i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  intro h hh
  have hc (u : F) : h (u : ℂ) = u := by
    obtain ⟨u, hu⟩ := u
    change h u = u
    change u ∈ adjoin ℚ (Set.range a) at hu
    induction hu using adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hh i
    | algebraMap r => exact h.commutes r
    | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
    | inv _ _ h₁ => rw [map_inv₀, h₁]
    | mul _ _ _ _ h₁ h₂ => rw [map_mul, h₁, h₂]
  let u : ℂ ≃ₐ[F] ℂ := AlgEquiv.ofRingEquiv (f := h.toRingEquiv) hc
  let j : J := ⟨_, u, rfl⟩
  exact ⟨j, fun z => DFunLike.congr_fun (hg j) z⟩

/-- The event depends only on the finite extension. -/
def Determined {F : IntermediateField ℚ ℂ} (D : IntermediateField F ℂ)
    (T : Set (PadicAlgEquiv p)) : Prop :=
  ∀ σ τ : PadicAlgEquiv p, (∀ z : D, σ z = τ z) → σ ∈ T → τ ∈ T

/-- Every algebraically independent perturbation of the parameters in the
specified ball admits a lift in T. -/
def Liftable (a : Fin m → ℂ) (x : Fin m → ℂ_[p]) (r : ℝ)
    (T : Set (PadicAlgEquiv p)) : Prop :=
  ∀ s ∈ ball x r, AlgebraicIndependent ℚ s → ∃ τ ∈ T, ∀ i, τ (a i) = s i

/-- The field-degree form of the split law. Only one law is chosen, before
the events T. The factor in the denominator is the degree of D over the
parameter field. -/
theorem spread_degree {x : Fin m → ℂ_[p]} (hx : ∀ i, ‖x i‖ ≤ 1)
    (ha : AlgebraicIndependent ℚ x) (e : PadicAlgEquiv p)
    {r R θ : ℝ} (hr : r ≤ 1) (hR : 1 ≤ R) (hθ : 0 ≤ θ) (ht : Test x r R θ)
    (D : IntermediateField (adjoin ℚ (Set.range (e.symm ∘ x))) ℂ)
    [FiniteDimensional (adjoin ℚ (Set.range (e.symm ∘ x))) D] :
    ∃ μ : Law p, Supports μ.toLaw (e.symm ∘ x) (R + 1) ∧
      ∀ T : Set (PadicAlgEquiv p), Determined D T → Liftable (e.symm ∘ x) x r T →
        θ / Module.finrank (adjoin ℚ (Set.range (e.symm ∘ x))) D ≤ μ.mass T := by
  obtain ⟨J, _, _, g, hcard, hg, rep⟩ := representatives (e.symm ∘ x) D
  obtain ⟨μ, hs, hμ⟩ := spread hx ha e hr hR hθ ht g hg
  refine ⟨μ, hs, fun T hD hl => ?_⟩
  refine (div_le_div_of_nonneg_left hθ (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_le.mpr hcard)).trans (hμ T ?_)
  intro σ hσ
  have hi : AlgebraicIndependent ℚ (σ ∘ e.symm ∘ x) :=
    (ha.map' (f := e.symm.toAlgHom) e.symm.injective).map' (f := σ.toAlgHom) σ.injective
  obtain ⟨τ, hτ, he⟩ := hl _ hσ hi
  obtain ⟨j, hj⟩ := rep (τ.trans σ.symm) (by
    intro i
    change σ.symm (τ ((e.symm ∘ x) i)) = _
    rw [he, Function.comp_apply, σ.symm_apply_apply])
  refine ⟨j, hD τ _ (fun z => ?_) hτ⟩
  change τ (z : ℂ) = σ (g j z)
  rw [hj, AlgEquiv.trans_apply, σ.apply_symm_apply]

end

end SectionConjecture.LogBound.Approximation
