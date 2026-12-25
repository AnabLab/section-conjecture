import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import SectionConjecture.Standard.LocalDualityLattice

/-!
# Local Tate duality in degree two, rationally

Let `k` be a finite extension of `ℚ_ℓ` and `H = G_L` an open subgroup of `G_k`, for a finite
extension `L` of `k`. For a finite dimensional continuous `ℚ_p`-representation `W` of `G_L`
(`p` may equal `ℓ`), local Tate duality identifies `H²(L, W)` with the dual of
`H⁰(L, W^*(1)) = Hom_{G_L}(W, ℚ_p(1))`. So `H²(L, W) = 0` when every `G_L`-equivariant map
`W → ℚ_p(1)` is zero (`subsingleton_continuousCohomology_two_of_hom_cyclotomic_eq_zero`).

The draft uses this for `W = V_p J`, the rational Tate module of the Jacobian of a curve over `L`
(draft §5, splitglobal.tex l.340–344, "The canonical polarization identifies the dual. Moreover
`H⁰(L_{j,w}, V_p J_n) = 0` by finiteness of local torsion, and `H²(L_{j,w}, V_p J_n) = 0` by
duality"). The polarization identifies `Hom(V_p J, ℚ_p(1))` with `V_p J`, so the hypothesis
reduces to `(V_p J)^{G_L} = 0`; `exists_resGeomTwist_ne_zero` (`PartI/LocalPDOpen.lean`) makes
that deduction.
-/

namespace SectionConjecture.Standard

/-- **Standard result.** Local Tate duality in degree two, for `ℚ_p`-coefficients. Let `k` be a
finite extension of `ℚ_ℓ`, `H` an open subgroup of `G_k` (the absolute Galois group of a finite
extension `L` of `k`), and `W` a finite dimensional continuous `ℚ_p`-representation of `H`, for
primes `ℓ` and `p`, possibly equal. Suppose that every linear form `f : W → ℚ_p` with
`f (h v) = χ(h) f v` for the `p`-adic cyclotomic character `χ`, that is, every element of
`H⁰(H, W^*(1))`, is zero. Then `H²(H, W) = 0`.

By local Tate duality the cup product `H²(L, W) × H⁰(L, W^*(1)) → H²(L, ℚ_p(1)) ≅ ℚ_p` is
perfect. For finite coefficients this is J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of
Number Fields*, 2nd ed., Springer, 2008, Theorem 7.2.6, and J.-P. Serre, *Galois Cohomology*,
Ch. II, §5.2, Theorem 2; for `ℚ_p`-coefficients pass to the limit over `T/p^m` for an `H`-stable
lattice `T` and tensor with `ℚ` (U. Jannsen, *Continuous étale cohomology*, Math. Ann. 280 (1988),
207–245, §2–3; J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976),
257–274, §2).

Searched Mathlib, TauCeti and openai/math for a Lean proof: none has local Tate duality for the
Galois group of a local field, with finite or `ℚ_p`-coefficients. TauCeti has Tate's finiteness
and `cd_p G_k = 2` (`Standard.local_cohomologicalDimensionAt_le_two`), and the Euler
characteristic formula (`Standard/LocalGaloisCohomology.lean`), but no duality pairing. This
project states local duality with finite coefficients:
`Standard.eq_zero_of_forall_inv_cup_eq_zero` (`Standard/TateDuality.lean`) and
`Standard.nonempty_continuousCohomology_two_addEquiv_equivariantHom`
(`Standard/FiniteTateDuality.lean`). For `W = V_p A`, with
`A` an abelian variety, the conclusion also follows from `Standard.exists_nsmul_eq_zero_tateRep_H2`
(`Standard/TateDuality.lean`): `H²(L, T_p A)` is torsion, so it vanishes after tensoring with `ℚ`
(`Standard/CohomologyRationalization.lean`). This needs further decomposition. -/
theorem subsingleton_continuousCohomology_two_of_hom_cyclotomic_eq_zero (ℓ : ℕ) [Fact ℓ.Prime]
    (k : Type) [Field k] [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k] (p : ℕ) [Fact p.Prime]
    (H : Subgroup (Field.absoluteGaloisGroup k))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup k)))
    (W : TopRep.{0} ℚ_[p] H) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    (hWc : Continuous fun x : H × W.V ↦ W.ρ x.1 x.2)
    (h0 : ∀ f : W.V →ₗ[ℚ_[p]] ℚ_[p], (∀ (h : H) (v : W.V), f (W.ρ h v) =
      (((cyclotomicCharacter (AlgebraicClosure k) p
        (AlgEquiv.toRingEquiv (h : Field.absoluteGaloisGroup k)) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
          f v) → f = 0) :
    Subsingleton (continuousCohomology 2 W) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] k).injective
  obtain ⟨L, _, _, _, e, he⟩ := exists_galoisEquiv_of_isOpen p k H hH
  let : Algebra ℚ_[ℓ] L := ((algebraMap k L).comp (algebraMap ℚ_[ℓ] k)).toAlgebra
  have : IsScalarTower ℚ_[ℓ] k L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[ℓ] L := Module.Finite.trans k L
  let := TauCeti.finiteExtensionValuativeRel ℚ_[ℓ] L
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[ℓ] L
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] L).injective
  let φ : Field.absoluteGaloisGroup L →ₜ* H := ContinuousMonoidHom.toContinuousMonoidHom e
  let W' := TopRep.res (φ : Field.absoluteGaloisGroup L →* H) W
  have : FiniteDimensional ℚ_[p] W'.V := inferInstanceAs (FiniteDimensional ℚ_[p] W.V)
  have : T2Space W'.V := inferInstanceAs (T2Space W.V)
  obtain ⟨E⟩ := nonempty_linearEquiv_continuousCohomology_res e W 2
  have hc : Continuous fun x : Field.absoluteGaloisGroup L × W'.V ↦ W'.ρ x.1 x.2 :=
    hWc.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)
  have := LatticeLevels.subsingleton_continuousCohomology_two_of_hom_cyclo_eq_zero p W' hc
    fun f hf ↦ h0 f fun h v ↦ by
      have h1 := hf (e.symm h) v
      change f (W.ρ (e (e.symm h)) v) = _ at h1
      rw [e.apply_symm_apply, LatticeLevels.cyclo_apply, he, e.apply_symm_apply] at h1
      exact h1
  exact E.toEquiv.subsingleton

end SectionConjecture.Standard
