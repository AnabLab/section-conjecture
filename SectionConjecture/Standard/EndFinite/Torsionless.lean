import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Torsionless abelian groups with a finite quotient modulo `ℓ`

An abelian group `M` whose homomorphisms to `ℤ` separate points is finitely generated as soon
as `M / ℓ M` is finite for some `ℓ > 1`. This is the algebraic part of the finiteness of the
endomorphism ring of an abelian variety (Mumford, *Abelian Varieties*, §19, Theorem 3).

For a finite set `s` of homomorphisms `M → ℤ`, the image of `M` in `ℤ^s` is free, and its rank
`r` satisfies `ℓ ^ r ≤ #(M / ℓ M)`. If `s` has the largest possible rank, then a further
homomorphism does not change the kernel of `M → ℤ^s`, so this kernel is zero.
-/

namespace SectionConjecture.Standard.EndFinite

variable {M : Type*} [AddCommGroup M]

/-- The homomorphism `M → ℤ^s` given by a finite set `s` of homomorphisms `M → ℤ`. -/
private def evalMap (s : Finset (M →ₗ[ℤ] ℤ)) : M →ₗ[ℤ] (s → ℤ) :=
  LinearMap.pi fun f => f.val

/-- The rank of a finitely generated free quotient of `M` is bounded. -/
private theorem pow_finrank_le {ℓ : ℕ} [NeZero ℓ] {E : Type*} [Finite E] (ρ : M → E)
    (hρ : ∀ x y, ρ x = ρ y → ∃ z, x - y = ℓ • z) (s : Finset (M →ₗ[ℤ] ℤ)) :
    ℓ ^ Module.finrank ℤ (evalMap s).range ≤ Nat.card E := by
  let b := Module.finBasis ℤ (evalMap s).range
  let c (x : M) (i : Fin (Module.finrank ℤ (evalMap s).range)) : ZMod ℓ :=
    ((b.repr ((evalMap s).rangeRestrict x) i : ℤ) : ZMod ℓ)
  have hc : Function.Surjective c := by
    intro v
    obtain ⟨x, hx⟩ := (evalMap s).surjective_rangeRestrict
      (b.equivFun.symm fun i => ((v i).val : ℤ))
    refine ⟨x, funext fun i => ?_⟩
    simp only [c]
    rw [hx, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp
  have hc' (x y : M) (h : ρ x = ρ y) : c x = c y := by
    obtain ⟨z, hz⟩ := hρ x y h
    rw [sub_eq_iff_eq_add] at hz
    subst hz
    funext i
    simp [c, map_add, map_nsmul]
  let g (e : Set.range ρ) : Fin (Module.finrank ℤ (evalMap s).range) → ZMod ℓ :=
    c e.property.choose
  have hg : Function.Surjective g := by
    intro v
    obtain ⟨x, rfl⟩ := hc v
    exact ⟨⟨ρ x, x, rfl⟩, hc' _ _ (Exists.choose_spec (⟨x, rfl⟩ : ∃ y, ρ y = ρ x))⟩
  calc ℓ ^ Module.finrank ℤ (evalMap s).range
      = Nat.card (Fin (Module.finrank ℤ (evalMap s).range) → ZMod ℓ) := by simp
    _ ≤ Nat.card (Set.range ρ) := Nat.card_le_card_of_surjective g hg
    _ ≤ Nat.card E := Nat.card_le_card_of_injective _ Subtype.val_injective

/-- Let `M` be an abelian group whose homomorphisms to `ℤ` separate points. If, for some
`ℓ > 1`, there is a map `ρ` from `M` to a finite set whose fibres lie in single classes modulo
`ℓ M` (so that `M / ℓ M` is finite), then `M` is finitely generated. -/
theorem finite_of_torsionless {ℓ : ℕ} (hℓ : 1 < ℓ) {E : Type*} [Finite E] (ρ : M → E)
    (hρ : ∀ x y, ρ x = ρ y → ∃ z, x - y = ℓ • z)
    (hsep : ∀ x : M, x ≠ 0 → ∃ f : M →+ ℤ, f x ≠ 0) : Module.Finite ℤ M := by
  classical
  have : NeZero ℓ := ⟨by omega⟩
  let r (s : Finset (M →ₗ[ℤ] ℤ)) := Module.finrank ℤ (evalMap s).range
  have hb : BddAbove (Set.range r) := by
    refine ⟨Nat.card E, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (Nat.lt_pow_self hℓ).le.trans (pow_finrank_le ρ hρ s)
  obtain ⟨s, hs⟩ := Nat.sSup_mem (Set.range_nonempty r) hb
  have hmax (t) : r t ≤ r s := hs ▸ le_csSup hb ⟨t, rfl⟩
  have hker : (evalMap s).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    obtain ⟨f, hf⟩ := hsep x hne
    let t := insert f.toIntLinearMap s
    let π : (t → ℤ) →ₗ[ℤ] (s → ℤ) :=
      LinearMap.funLeft ℤ ℤ fun g : s => ⟨g.val, Finset.mem_insert_of_mem g.property⟩
    have hπ : π ∘ₗ evalMap t = evalMap s := rfl
    let p := π.domRestrict (evalMap t).range
    have hp : p.range = (evalMap s).range := by
      rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, hπ]
    have hrank := (LinearMap.quotKerEquivRange p).finrank_eq ▸
      Submodule.finrank_quotient_add_finrank p.ker
    rw [hp] at hrank
    have h0 : Module.finrank ℤ p.ker = 0 := by
      have := hmax t
      simp only [r] at this
      omega
    have hbot : p.ker = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hx' : (⟨evalMap t x, x, rfl⟩ : (evalMap t).range) ∈ p.ker := hx
    rw [hbot, Submodule.mem_bot] at hx'
    exact hf (congrFun (congrArg Subtype.val hx') ⟨f.toIntLinearMap, Finset.mem_insert_self _ _⟩)
  exact Module.Finite.of_injective (evalMap s) (LinearMap.ker_eq_bot.mp hker)

end SectionConjecture.Standard.EndFinite
