import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Valuation.RamificationGroup
import SectionConjecture.Standard.SylowInertiaBridge

/-!
# The `ℓ`-Sylow subgroup of inertia of a `p`-adic field

For `ℓ ≠ p`, an `ℓ`-Sylow subgroup of `G_k` meets the inertia group `I_k` in an `ℓ`-Sylow
subgroup of `I_k`, which is isomorphic to `ℤ_ℓ(1)`. In particular it contains an element of
infinite order. Pop–Stix, arXiv:1111.1354v1, §5.2, p. 19, use this for `Θ_ℓ`.
-/

namespace SectionConjecture.Standard

open ValuationSubring in
/-- **Standard result.** Let `K` be a finite extension of `ℚ_p` with algebraic closure `L`, and
let `ℓ ≠ p` be a prime. Let `P` be an `ℓ`-Sylow subgroup of the profinite group `G_K`: it is
closed and maps onto an `ℓ`-Sylow subgroup of every finite quotient. Then `P` contains an element
of infinite order of the inertia group `I_K`. Here `I_K` is the inertia group of the valuation
ring `R` of `L` over `ℤ_p`, the unique valuation of `L` over the one of `K`.

The intersection of an `ℓ`-Sylow subgroup with the closed normal subgroup `I_K` is an `ℓ`-Sylow
subgroup of `I_K` (J.-P. Serre, *Galois Cohomology*, Ch. I, §1.4; L. Ribes and P. Zalesskii,
*Profinite Groups*, §2.3). The wild inertia group is the pro-`p` Sylow subgroup of `I_K` and
`I_K / P_K ≅ ∏_{ℓ' ≠ p} ℤ_{ℓ'}(1)` (J.-P. Serre, *Corps Locaux*, Ch. IV, §2, Proposition 7 and its
corollaries; J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, (7.5.2)). So
the `ℓ`-Sylow subgroups of `I_K` are isomorphic to `ℤ_ℓ`.

Searched Mathlib (Sylow theory for finite groups only), openai/math and TauCeti. TauCeti has the
tame character `TauCeti.inertiaTameCharacter`, identifying `I_K / P_K` with `ℤ̂^{(p')}(1)` for its
own `TauCeti.inertiaSubgroup` of `Field.absoluteGaloisGroup K`, and pro-`p` Sylow subgroups
(`TauCeti.IsProPSylow`). No bridge to the inertia subgroup of a valuation subring of `L` or to
finite extensions of `ℚ_p` given as algebras exists yet. -/
theorem exists_mem_sylow_inertia_not_isOfFinOrder (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (L : Type*) [Field L] [Algebra K L]
    [IsAlgClosure K L] (R : ValuationSubring L)
    (hR : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap K L (algebraMap ℚ_[p] K a) ∈ R)
    (hp : (p : L)⁻¹ ∉ R) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (P : Subgroup Gal(L/K))
    (hPc : IsClosed (P : Set Gal(L/K)))
    (hPs : ∀ U : OpenNormalSubgroup Gal(L/K), ∃ Q : Sylow ℓ (Gal(L/K) ⧸ U.toSubgroup),
      P.map (QuotientGroup.mk' U.toSubgroup) = Q) :
    ∃ g ∈ P, g ∈ (inertiaSubgroup K R).map (Subgroup.subtype _) ∧ ¬ IsOfFinOrder g := by
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] K
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] K
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have := TauCeti.finiteExtension_valuativeExtension ℚ_[p] K
  have hchar := ringChar_residueField_of_padic p K
  have hRK := algebraMap_mem_iff_valuation_le_one p K R hR hp
  -- Transport `P` to `G_K = Gal(K^{alg}/K)`, where TauCeti describes inertia.
  let φ : L ≃ₐ[K] AlgebraicClosure K := IsAlgClosure.equiv K L (AlgebraicClosure K)
  let e : Gal(L/K) ≃ₜ* Field.absoluteGaloisGroup K :=
    { toMulEquiv := AlgEquiv.autCongr φ
      continuous_toFun := continuous_algEquiv_autCongr φ
      continuous_invFun := continuous_algEquiv_autCongr φ.symm }
  have hP : TauCeti.IsProPSylow ℓ P := isProPSylow_of_forall_map_eq_sylow ℓ hPc hPs
  obtain ⟨htf, a, ha, haI, ha1⟩ := isProPSylow_torsionFree_and_exists_mem_inertia K ℓ
    (hchar ▸ hℓ) (hP.map_continuousMulEquiv e)
  obtain ⟨g, hg, rfl⟩ := ha
  refine ⟨g, hg, mem_inertiaSubgroup_of_forall_pow_eq_one R hRK g fun ζ m hm hζ ↦ ?_,
    fun hfin ↦ ha1 ?_⟩
  · have h := TauCeti.apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one haI hm (ζ := φ ζ)
      (by rw [← map_pow, hζ, map_one])
    change φ (g (φ.symm (φ ζ))) = φ ζ at h
    rw [φ.symm_apply_apply] at h
    exact φ.injective h
  · obtain ⟨n, hn, hgn⟩ := hfin.exists_pow_eq_one
    exact htf _ ⟨g, hg, rfl⟩ n hn.ne' (by rw [← map_pow, hgn, map_one])

end SectionConjecture.Standard
