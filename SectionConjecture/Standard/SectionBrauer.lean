import SectionConjecture.Curves.Pi1
import SectionConjecture.Standard.BrauerDecompositionField
import SectionConjecture.Standard.ResidueDetection
import SectionConjecture.Standard.SectionBrauerIndex
import SectionConjecture.Standard.SectionBrauerSylow
import Mathlib.Algebra.Central.Defs
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Brauer group of the decomposition pro-cover of a section

The steps of the proof of Theorem 25 of Pop and Stix, arXiv:1111.1354v1, §4.5, pp. 16–17.
Let `A ∈ Br(k)` be a class of order `ℓ`, represented by a central division `k`-algebra `D` of
degree `ℓ`. Since `ℓ` is prime, `A` is nonzero in `Br(E)` for a field `E ⊇ k` exactly when
`D ⊗_k E` is a division algebra, that is a domain. All fields are subfields of `Ω`. The
henselisation of an intermediate field `M` at the restriction of a valuation ring `W` of `Ω`
is the decomposition field of `W` over `M`, the fixed field of
`decompositionSubgroup F W ⊓ M.fixingSubgroup`.

The function field `M` of the decomposition pro-cover `X̃ˢ` of a section `s` is the fixed
field of `sectionPreimage s`, the preimage of `s(G_k)` in `Gal(Ω/F)`.
-/

namespace SectionConjecture.Standard

open _root_.ValuationSubring
open scoped TensorProduct

/-- The preimage in `Gal(Ω/F)` of the image `s(G_k) ⊆ π₁` of a section. Its fixed field is
the function field of the decomposition pro-cover `X̃ˢ` (Pop–Stix, arXiv:1111.1354v1,
§4.4.1, p. 16). -/
noncomputable def sectionPreimage {k F : Type} [Field k] [Field F] [Algebra k F]
    (s : GaloisSection k F) : Subgroup Gal(Ω F / F) :=
  (s.toHom.toMonoidHom.range).comap (QuotientGroup.mk' (inertiaKernel k F))

theorem mem_sectionPreimage {k F : Type} [Field k] [Field F] [Algebra k F]
    {s : GaloisSection k F} {τ : Gal(Ω F / F)} :
    τ ∈ sectionPreimage s ↔ ∃ g : GK k F, s.toHom g = (τ : Pi1 k F) :=
  Iff.rfl

/-- **Standard result.** F. Pop and J. Stix, *Arithmetic in the fundamental group of a p-adic
curve: On the p-adic section conjecture for curves*, arXiv:1111.1354v1, Proposition 24
(§4.4.2, p. 16): for a section `s` and `ℓ ≠ p`, the map `Br(k) ⊗ ℤ_ℓ → Br(X̃ˢ) ⊗ ℤ_ℓ` is an
isomorphism. With the injectivity of `Br(X') → Br(k(X'))` for the regular curves `X'`
(A. Grothendieck, *Le groupe de Brauer II*, Corollaire 1.8), in the limit over the finite
subcovers, a class of order `ℓ` in `Br(k)` stays nonzero in the Brauer group of the function
field `M` of `X̃ˢ`. This is the first input of the proof of Theorem 25 (p. 16). For a central
division algebra `D` of prime degree `ℓ` this says that `D ⊗_k M` is a domain.

The proof here: `M` is the union of the function fields of the finite covers `X'` to which `s`
lifts. If `D` is no domain over `k(X')`, then `ℓ` divides the degree of every divisor of `X'`, by
specialization at the places. But the index of `X'` is a power of `p`
(`exists_index_eq_prime_pow_of_section`, Theorem 15 of J. Stix, arXiv:0802.4125). -/
theorem isDomain_tensor_fixedField_sectionPreimage (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (D : Type) [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k D] [FiniteDimensional k D] (hD : Module.finrank k D = ℓ ^ 2) :
    IsDomain (D ⊗[k] IntermediateField.fixedField (sectionPreimage s)) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  refine SectionBrauerIndex.isDomain_tensor_of_forall_finite D _ fun E hE _ => ?_
  obtain ⟨H, hs, hEH⟩ := SectionBrauerIndex.exists_neighbourhood_of_le s E hE
  exact ⟨_, hEH, SectionBrauerIndex.isDomain_tensor_neighbourhood p hF (by omega) s H hs
    Fact.out hℓ D hD⟩

/-- **Standard result.** F. Pop and J. Stix, arXiv:1111.1354v1, Theorem 20 (§4.1, p. 14;
F. Pop, *Galoissche Kennzeichnung p-adisch abgeschlossener Körper*, J. reine angew. Math.
392 (1988), Theorem 4.5): for a function field `M` of transcendence degree one over `k`, the
restriction `Br(M) → ∏_{w | v} Br(M^h_w)` is injective, the product over the valuations of
`M` prolonging the `p`-adic valuation `v` of `k`. It passes to algebraic extensions `M` of
`F` by the compactness of the patch topology (Corollary 19), as in the first step of the
proof of Theorem 25 (p. 16).

For a class of prime order `ℓ` given by a central division algebra `D` of degree `ℓ`: if
`D ⊗_k M` is a domain, some valuation ring `W` of `Ω` over `v` (it contains `ℤ_p` and not
`1/p`) has `D ⊗_k M^h_W` a domain, where `M^h_W` is the decomposition field of `W` over `M`.

The proof here: for a finite extension of `F` this is the local–global principle
`exists_matrix_algEquiv_of_forall_decompositionField`, as an algebra of prime degree is a domain
or a matrix algebra. For general `M`, take the limit of the valuation rings found for the finite
extensions of `F` in `M` along an ultrafilter. -/
theorem exists_valuation_isDomain_tensor_decompositionField (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F]
    [Algebra k F] (hF : IsCurveFunctionField k F) (M : IntermediateField F (Ω F))
    (ℓ : ℕ) [Fact ℓ.Prime] (D : Type) [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k D] [FiniteDimensional k D] (hD : Module.finrank k D = ℓ ^ 2)
    (hM : IsDomain (D ⊗[k] M)) :
    ∃ W : ValuationSubring (Ω F),
      (∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W) ∧
      (p : Ω F)⁻¹ ∉ W ∧
      IsDomain (D ⊗[k] IntermediateField.fixedField
        (decompositionSubgroup F W ⊓ M.fixingSubgroup)) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨W, hS, hW, hD⟩ := DecompositionFieldLimit.exists_valuation_of_forall_finite (k := k) D
    {x | ∃ a : ℚ_[p], ‖a‖ ≤ 1 ∧ algebraMap k (Ω F) (algebraMap ℚ_[p] k a) = x} (p : Ω F)⁻¹ M
    fun E hE _ => by
      have : IsDomain (D ⊗[k] E) := (SectionBrauerIndex.mapTensor_injective D hE).isDomain
        (SectionBrauerIndex.mapTensor (k := k) D hE).toRingHom
      obtain ⟨W, hS, hW, hD⟩ :=
        BrauerDecompositionField.exists_valuation_of_finiteDimensional p hF E Fact.out D hD this
      exact ⟨W, fun x ⟨a, ha, hx⟩ => hx ▸ hS a ha, hW, hD⟩
  exact ⟨W, fun a ha => hS ⟨a, ha, rfl⟩, hW, hD⟩

/-- **Standard result.** F. Pop and J. Stix, arXiv:1111.1354v1, proof of Theorem 25, (ii)
(§4.5, p. 17). Let `M` be the function field of `X̃ˢ` and `W` a valuation ring of `Ω` over
`v` such that the class `A` of `D` survives in `M^h_W`. Then there are a valuation ring `W'`
over `v` and a closed subgroup `H = Gal(Ω/L^h)` of the decomposition group of `W'` with
`M ⊆ L`, such that `A` survives in `L^h` and every element of `H` acting trivially on the
residue field `F̄` of `W' ∩ k̄` acts trivially on the residue field of `W' ∩ K̃`.

If `w = W ∩ M` has type 2, or `A` survives at a refinement of type 2 of `w`, take that
valuation and `L = M`: its residue field is algebraic over `F`, so the residue field of
`W' ∩ K̃` is `F̄`. Otherwise `w = α` has type 1v. The exact sequence (4.11) and the
local–global principle for `Br(κ(α))` make the residue character `χ_A` nontrivial, so the
image of `D_{α̃|α}` in `Gal_F` contains its `ℓ`-Sylow subgroup and `e(α/v)` is prime to `ℓ`.
Take `L ⊇ M` with an unramified prolongation `α_L` whose residue Galois group maps
isomorphically onto `Gal_{F,ℓ}` (4.12); the restriction of `χ_A` to it is still nontrivial.

The proof here (`ResidueDetection.exists_subgroup_of_isDomain_tensor`) writes `D` as the cyclic
algebra `(k(ω)/k, a)` with `k(ω)/k` unramified and follows whether `a` is a norm from `k(ω)`. After
passing to a subgroup with pro-`ℓ` image in `G_k`, either `a` times an `ℓ`-th power is a unit of
`W`, and the local–global principle for its residue gives a refinement of type 2, or `k̄` is tamely
ramified over the fixed field. The local–global principle is the Hasse norm theorem for global
function fields (`exists_norm_eq_of_forall_decompositionField`), which is still open. -/
theorem exists_residue_detecting_subgroup (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (D : Type) [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k D] [FiniteDimensional k D] (hD : Module.finrank k D = ℓ ^ 2)
    (W : ValuationSubring (Ω F))
    (hA : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W)
    (hW : IsDomain (D ⊗[k] IntermediateField.fixedField (decompositionSubgroup F W ⊓
      (IntermediateField.fixedField (sectionPreimage s)).fixingSubgroup))) :
    ∃ W' : ValuationSubring (Ω F),
      (∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W') ∧
      (p : Ω F)⁻¹ ∉ W' ∧
      ∃ H : Subgroup Gal(Ω F / F), IsClosed (H : Set Gal(Ω F / F)) ∧
        H ≤ decompositionSubgroup F W' ∧ H ≤ sectionPreimage s ∧
        IsDomain (D ⊗[k] IntermediateField.fixedField H) ∧
        ∀ τ ∈ H, (∀ x ∈ Kbar k F, x ∈ W' → τ x - x ∈ W'.nonunits) →
          ∀ x ∈ IntermediateField.fixedField (inertiaKernel k F), x ∈ W' →
            τ x - x ∈ W'.nonunits := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hS : IsClosed (sectionPreimage s : Set Gal(Ω F / F)) := by
    have : IsClosed (inertiaKernel k F : Set Gal(Ω F / F)) :=
      Subgroup.isClosed_topologicalClosure _
    have hrange : IsClosed (Set.range s.toHom) :=
      (isCompact_range s.toHom.continuous_toFun).isClosed
    exact hrange.preimage continuous_quotient_mk'
  have hSfix : (IntermediateField.fixedField (sectionPreimage s)).fixingSubgroup =
      sectionPreimage s := InfiniteGalois.fixingSubgroup_fixedField ⟨_, hS⟩
  rw [hSfix] at hW
  obtain ⟨W', hA', hp', H, hH, hHcl, hHW', hHD, hres⟩ :=
    ResidueDetection.exists_subgroup_of_isDomain_tensor p k F hF ℓ hℓ D hD W hA hp _
      ((isClosed_decompositionSubgroup W).inter hS) inf_le_left hW
  refine ⟨W', hA', hp', H, hHcl, hHW', hH.trans inf_le_right, hHD, fun τ hτ hτres x hx hxW => ?_⟩
  refine hres τ hτ hτres x hxW fun σ hσ hσ1 => ?_
  obtain ⟨g, hg⟩ := mem_sectionPreimage.mp (hH hσ).2
  have hg1 : g = 1 := (s.isSection g σ hg.symm).symm.trans hσ1
  rw [hg1, map_one] at hg
  exact (IntermediateField.mem_fixedField_iff _ _).mp hx σ
    ((QuotientGroup.eq_one_iff σ).mp hg.symm)

/-- **Standard result.** F. Pop and J. Stix, arXiv:1111.1354v1, proof of Theorem 25, (i)
(§4.5, pp. 16–17). Let `H` be a closed subgroup of `Gal(Ω/F)` such that the class `A` of
the central division algebra `D` of degree `ℓ` survives in the fixed field `E` of `H`. With
`λ = E ∩ k̄`, the injectivity of `Br(k) ⊗ ℤ_ℓ → Br(λ) ⊗ ℤ_ℓ` forces the degree of `λ/k` to be
prime to `ℓ` as a supernatural number, since restriction to a finite extension of degree `n`
multiplies invariants by `n` (J.-P. Serre, *Local Fields*, Chapter XIII, §3, Proposition 7).
So the image `Gal(k̄/λ)` of `H` in `G_k` contains an `ℓ`-Sylow subgroup of `G_k`
(L. Ribes and P. Zalesskii, *Profinite Groups*, §2.3: a Sylow subgroup of a closed
subgroup of index prime to `ℓ` is one of `G_k`). Here an `ℓ`-Sylow subgroup
is closed and maps onto an `ℓ`-Sylow subgroup of every finite quotient.

Searched Mathlib, openai/math, TauCeti and the other pinned dependencies: TauCeti has Sylow
subgroups of profinite groups (`TauCeti.IsProPSylow`) and the Brauer group of a local field,
but not the restriction of Brauer classes to extensions. -/
theorem exists_sylow_le_map_res_of_isDomain_tensor (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F]
    [Algebra k F] (ℓ : ℕ) [Fact ℓ.Prime] (D : Type) [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k D] [FiniteDimensional k D] (hD : Module.finrank k D = ℓ ^ 2)
    (H : Subgroup Gal(Ω F / F)) (hH : IsClosed (H : Set Gal(Ω F / F)))
    (hE : IsDomain (D ⊗[k] IntermediateField.fixedField H)) :
    ∃ P : Subgroup (GK k F), IsClosed (P : Set (GK k F)) ∧
      (∀ U : OpenNormalSubgroup (GK k F), ∃ Q : Sylow ℓ (GK k F ⧸ U.toSubgroup),
        P.map (QuotientGroup.mk' U.toSubgroup) = Q) ∧
      ∀ g ∈ P, ∃ τ ∈ H, res k F τ = g := by
  obtain ⟨P, hP, hPH⟩ := SectionBrauerSylow.exists_isProPSylow_le_map_res p ℓ D hD H hH hE
  refine ⟨P, hP.isClosed, fun U => ⟨hP.toSylow U, (hP.toSylow_coe U).symm⟩, fun g hg => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := hPH hg
  exact ⟨τ, hτ, rfl⟩

end SectionConjecture.Standard
