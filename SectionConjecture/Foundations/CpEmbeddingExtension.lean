import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Extending embeddings to isometric automorphisms of `ℂ_p`

For `k/ℚ_p` algebraic, `k ⊆ ℂ_p` and `K/k` algebraic inside `ℂ_p`, every `k`-embedding
`τ : K → ℂ_p` is the restriction of an isometric automorphism of `ℂ_p/k`
(`CpExt.exists_algEquiv_comp_eq`). The extension is built on `ℚ̄_p` (`PadicAlgCl p`), whose
automorphisms preserve the spectral norm, and extended by continuity to the completion `ℂ_p`.
-/

noncomputable section

namespace SectionConjecture.CpExt

variable {p : ℕ} [Fact p.Prime]

private theorem exists_algebraMap_eq {x : ℂ_[p]} (hx : IsAlgebraic ℚ_[p] x) :
    ∃ y : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] y = x := by
  have h : x ∈ algebraicClosure (PadicAlgCl p) ℂ_[p] :=
    mem_algebraicClosure_iff.mpr (hx.tower_top (PadicAlgCl p))
  rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (algebraicClosure (PadicAlgCl p) ℂ_[p]), IntermediateField.mem_bot] at h

variable {k : Type*} [Field k] [Algebra ℚ_[p] k] [Algebra.IsAlgebraic ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **Every `k`-embedding of an algebraic `K/k` into `ℂ_p` extends to an isometric automorphism
of `ℂ_p/k`.** -/
theorem exists_algEquiv_comp_eq (K : IntermediateField k ℂ_[p]) [Algebra.IsAlgebraic k K]
    (τ : K →ₐ[k] ℂ_[p]) :
    ∃ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ x, ‖σ x‖ = ‖x‖) ∧ (σ : ℂ_[p] →ₐ[k] ℂ_[p]).comp K.val = τ := by
  let ι : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
  have halg : ∀ x : ℂ_[p], x ∈ K → IsAlgebraic ℚ_[p] x := fun x hx ↦
    ((Algebra.IsAlgebraic.isAlgebraic (R := k) (⟨x, hx⟩ : K)).algHom K.val).restrictScalars
      ℚ_[p]
  let K₁ : IntermediateField ℚ_[p] (PadicAlgCl p) := (K.restrictScalars ℚ_[p]).comap ι
  -- `j : K₁ → K`, the restriction of `ι`
  let j : K₁ →ₐ[ℚ_[p]] K :=
    { toFun z := ⟨ι z, z.2⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' a b := Subtype.ext (map_mul ι (a : PadicAlgCl p) b)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' a b := Subtype.ext (map_add ι (a : PadicAlgCl p) b)
      commutes' r := Subtype.ext (ι.commutes r) }
  let f : K₁ →ₐ[ℚ_[p]] ℂ_[p] := (τ.restrictScalars ℚ_[p]).comp j
  have hf : ∀ z, f z ∈ ι.range := fun z ↦ exists_algebraMap_eq
    (((Algebra.IsAlgebraic.isAlgebraic (R := k) (j z)).algHom τ).restrictScalars ℚ_[p])
  let e := AlgEquiv.ofInjective ι ι.injective
  let f' : K₁ →ₐ[ℚ_[p]] PadicAlgCl p :=
    (e.symm : ι.range →ₐ[ℚ_[p]] PadicAlgCl p).comp (f.codRestrict ι.range hf)
  have hf' : ∀ z, ι (f' z) = f z := fun z ↦ by
    rw [← AlgEquiv.ofInjective_apply ι ι.injective (f' z)]
    change ((e (e.symm ⟨f z, hf z⟩) : ι.range) : ℂ_[p]) = _
    rw [AlgEquiv.apply_symm_apply]
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits
    (fun s ↦ ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) f'
  let σ₁ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
    AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)
  have hiso : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, Isometry g := fun g ↦
    AddMonoidHomClass.isometry_of_norm g fun y ↦ (spectralNorm_eq_of_equiv g y).symm
  let τ₀ : ℂ_[p] ≃+* ℂ_[p] := UniformSpace.Completion.mapRingEquiv σ₁.toRingEquiv
    (hiso σ₁).continuous (hiso σ₁.symm).continuous
  have hτ₀ : ∀ z : K₁, τ₀ (ι z) = τ (j z) := fun z ↦ by
    have h₁ : τ₀ (ι z) = ι (φ z) :=
      UniformSpace.Completion.mapRingHom_coe (hiso σ₁).continuous (z : PadicAlgCl p)
    have h₂ : φ z = f' z := AlgHom.congr_fun hφ z
    rw [h₁, h₂, hf']
    rfl
  have hK : ∀ x : K, ∃ z : K₁, j z = x := fun x ↦ by
    obtain ⟨y, hy⟩ := exists_algebraMap_eq (halg x x.2)
    exact ⟨⟨y, show ι y ∈ K from hy ▸ x.2⟩, Subtype.ext hy⟩
  have hτK : ∀ x : K, τ₀ x = τ x := fun x ↦ by
    obtain ⟨z, rfl⟩ := hK x
    exact hτ₀ z
  have hnorm : ∀ x, ‖τ₀ x‖ = ‖x‖ :=
    (AddMonoidHomClass.isometry_iff_norm τ₀).mp (hiso σ₁).completion_map
  have hk : ∀ a : k, τ₀ (algebraMap k ℂ_[p] a) = algebraMap k ℂ_[p] a := fun a ↦ by
    have h := hτK (algebraMap k K a)
    rwa [AlgHom.commutes] at h
  exact ⟨AlgEquiv.ofRingEquiv (f := τ₀) hk, hnorm, AlgHom.ext fun x ↦ hτK x⟩

end SectionConjecture.CpExt
