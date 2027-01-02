import SectionConjecture.Standard.NodeLocalRing
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Basic
import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom

/-!
# Smooth points of the geometric special fibre are regular

Let `S` be a flat algebra of finite type over a discrete valuation ring `O`. If the geometric
special fibre `κ ⊗[O] S` is smooth at a point over a maximal ideal `p` of `S`, in the
form used by `NormalModel.IsSemistable` (its completed local ring is `κ⟦t⟧`), then `S` is
regular at `p`. Step 1 for #3707 uses this to exclude the smooth points at the singular points
of a sturdy model (`SturdyModel.exists_etale_node_chart_of_singular`).
-/

set_option autoImplicit false

namespace SectionConjecture.Standard

open IsLocalRing TensorProduct

/-- **Standard result.** A point of the special fibre of a flat family over a discrete
valuation ring at which the geometric special fibre is smooth is a regular point. Let `O` be
a discrete valuation ring, `S` a flat `O`-algebra of finite type, `p` a maximal ideal of `S`,
`κ` a field over `O` such that `O → κ` has kernel the maximal ideal of `O`, and `𝔫` a maximal
ideal of `κ ⊗[O] S` over `p` whose completed local ring is isomorphic to `κ⟦t⟧`. Then the local
ring of `S` at `p` is regular.

The completed local ring at `𝔫` is regular, hence so is the local ring at `𝔫` (Stacks Project,
Tag 07NY). It is flat over the local ring at `p` of the special fibre `S ⧸ 𝔪 S`, where `𝔪` is the
maximal ideal of `O` (`NodeMiddle.flat_specialFibre`), and regularity descends along flat local
homomorphisms (Tag 00OF; Matsumura, *Commutative Ring Theory*, Theorem 23.7 (i)). The local ring
of `S` at `p` is flat over the regular ring `O`, with this ring as its closed fibre, so it is
regular (Tag 031E; Matsumura, Theorem 23.7 (ii)). StacksFrontier proves the three steps
(`isRegularLocalRing_iff_adicCompletion_maximalIdeal`, `IsRegularLocalRing.of_flat_of_isLocalHom`,
`isRegularLocalRing_of_flat_of_closedFibre`). Mathlib and TauCeti don't have the result. -/
theorem isRegularLocalRing_of_smooth_point {O S κ : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing S] [Algebra O S] [Algebra.FiniteType O S]
    [Module.Flat O S] [Field κ] [Algebra O κ]
    (hκ : RingHom.ker (algebraMap O κ) = maximalIdeal O) (p : Ideal S) [p.IsMaximal]
    (𝔫 : Ideal (κ ⊗[O] S)) [𝔫.IsMaximal]
    (h𝔫 : ∀ s, (1 : κ) ⊗ₜ[O] s ∈ 𝔫 ↔ s ∈ p)
    (hsm : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R),
      Nonempty (R ≃+* Localization.AtPrime 𝔫) ∧
      Nonempty (AdicCompletion (maximalIdeal R) R ≃+* PowerSeries κ)) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  obtain ⟨R, _, _, ⟨e₁⟩, ⟨e₂⟩⟩ := hsm
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing O S
  have : IsNoetherianRing (κ ⊗[O] S) := Algebra.FiniteType.isNoetherianRing κ _
  -- the local ring of the geometric special fibre at `𝔫` is regular (Tag 07NY)
  have hT : IsRegularLocalRing (Localization.AtPrime 𝔫) := by
    have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv _ e₁.symm
    have : IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) := .of_ringEquiv e₂.symm
    have : IsRegularLocalRing R := isRegularLocalRing_iff_adicCompletion_maximalIdeal.mpr this
    exact .of_ringEquiv e₁
  -- the special fibre `S ⧸ 𝔪 S` is regular at `p` (Tag 00OF)
  set I : Ideal S := (maximalIdeal O).map (algebraMap O S) with hI
  have hIp : I ≤ p := by
    refine Ideal.map_le_iff_le_comap.mpr fun o ho => ?_
    have h0 : algebraMap O κ o = 0 := by
      rw [← RingHom.mem_ker, hκ]
      exact ho
    rw [Ideal.mem_comap, ← h𝔫, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def, h0, zero_mul, TensorProduct.zero_tmul]
    exact 𝔫.zero_mem
  obtain ⟨f, hf, hfmk⟩ := NodeMiddle.flat_specialFibre (S := S) hκ
  set p' : Ideal (S ⧸ I) := p.map (Ideal.Quotient.mk I) with hp'
  have : p'.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hcomap : p' = 𝔫.comap f := by
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_comap, hfmk, h𝔫, Ideal.mem_quotient_iff_mem hIp]
  have : IsNoetherianRing (Localization.AtPrime p') :=
    IsLocalization.isNoetherianRing p'.primeCompl _ inferInstance
  have hF : IsRegularLocalRing (Localization.AtPrime p') := by
    let g := Localization.localRingHom p' 𝔫 f hcomap
    have hg : g.Flat := hf.localRingHom 𝔫 p' hcomap
    let : Algebra (Localization.AtPrime p') (Localization.AtPrime 𝔫) := g.toAlgebra
    have : Module.Flat (Localization.AtPrime p') (Localization.AtPrime 𝔫) := hg
    have : IsLocalHom (algebraMap (Localization.AtPrime p') (Localization.AtPrime 𝔫)) :=
      Localization.isLocalHom_localRingHom _ _ _ _
    exact IsRegularLocalRing.of_flat_of_isLocalHom (Localization.AtPrime 𝔫)
  -- the closed fibre of `O → S_p` is the local ring of `S ⧸ 𝔪 S` at `p`
  let Sp := Localization.AtPrime p
  have hIm : (maximalIdeal O).map (algebraMap O Sp) = I.map (algebraMap S Sp) := by
    rw [hI, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hle : I ≤ ((maximalIdeal O).map (algebraMap O Sp)).comap (algebraMap S Sp) := by
    rw [hIm]
    exact Ideal.le_comap_map
  let : Algebra (S ⧸ I) (ClosedFibre O Sp) :=
    (Ideal.quotientMap _ (algebraMap S Sp) hle).toAlgebra
  have hM : p.primeCompl.map (Ideal.Quotient.mk I) = p'.primeCompl := by
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨fun ⟨t, ht, hts⟩ => ?_, fun hs => ⟨s, ?_, rfl⟩⟩
    · change Ideal.Quotient.mk I s ∉ p'
      rw [hp', Ideal.mem_quotient_iff_mem hIp]
      intro hs
      apply ht
      have h1 : t - s ∈ I := Ideal.Quotient.eq.mp hts
      simpa using p.add_mem (hIp h1) hs
    · change s ∉ p
      rw [← Ideal.mem_quotient_iff_mem hIp]
      exact hs
  have : IsLocalization.AtPrime (ClosedFibre O Sp) p' := by
    have h := IsLocalization.of_surjective (M := p.primeCompl) (S := Sp) (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O Sp)))
      Ideal.Quotient.mk_surjective
      (RingHom.ext fun _ => rfl) (by rw [Ideal.mk_ker, Ideal.mk_ker, hIm])
    rw [hM] at h
    exact h
  have hC : IsRegularLocalRing (ClosedFibre O Sp) :=
    .of_ringEquiv (IsLocalization.algEquiv p'.primeCompl (Localization.AtPrime p')
      (ClosedFibre O Sp)).toRingEquiv
  -- `S_p` is flat over `O` with a regular closed fibre (Tag 031E)
  have : IsLocalHom (algebraMap O Sp) := by
    refine ⟨fun o ho => ?_⟩
    by_contra h
    have hmem : algebraMap O S o ∈ p := hIp (Ideal.mem_map_of_mem _ ((mem_maximalIdeal o).mpr h))
    rw [IsScalarTower.algebraMap_apply O S Sp] at ho
    exact (IsLocalization.AtPrime.isUnit_to_map_iff Sp p _).mp ho hmem
  have : Module.Flat O Sp := Module.Flat.trans O S Sp
  have : IsNoetherianRing Sp := IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  exact isRegularLocalRing_of_flat_of_closedFibre O Sp inferInstance hC inferInstance

end SectionConjecture.Standard
