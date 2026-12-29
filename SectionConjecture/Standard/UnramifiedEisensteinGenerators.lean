import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import OAI.NumberTheory.Transcendence.Deep.Et.Integral
import SectionConjecture.Standard.UnramifiedEisensteinDVR
import TauCeti.RingTheory.Henselian.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Generators of a finite extension of a complete discretely valued field

Let `K` be complete for a discrete valuation with perfect residue field, of characteristic zero,
and let `L / K` be finite. Then `L = K(α, ϖ)`, where `α` is a root of a monic polynomial over the
valuation ring of `K` with separable reduction, and `ϖ` is a uniformizer of `L`, a root of a
monic polynomial of degree `e = e(L/K)` over `K(α)`
(`exists_unramified_eisenstein_generators`).

The valuation ring `v` of `L` is the integral closure of the valuation ring `A` of `K`
(`UnramifiedEisenstein.mem_iff_isIntegral`), hence a henselian discrete valuation ring, finite over
`A`. So `v = ∑_{j < e} A[α] ϖ ^ j` (`UnramifiedEisenstein.exists_span_pow_eq_top`). This gives
`L = K(α, ϖ)`, and writing `ϖ ^ e` as such a sum gives the polynomial of degree `e`.
-/

namespace SectionConjecture.Standard

open Polynomial IsLocalRing

namespace UnramifiedEisenstein

variable {A K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [HenselianLocalRing A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]

variable (A K L) in
/-- The integral closure of a henselian discrete valuation ring in a finite separable extension of
its field of fractions is a discrete valuation ring. -/
theorem isDiscreteValuationRing_integralClosure [Algebra.IsSeparable K L] :
    IsDiscreteValuationRing (integralClosure A L) := by
  have hD : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  have : IsLocalRing (integralClosure A L) :=
    OAI.NumberTheory.Transcendence.Hensel.local_of_domain A
  have : FaithfulSMul A L := .trans A K L
  have hinj : Function.Injective (algebraMap A (integralClosure A L)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hnf : ¬ IsField (integralClosure A L) := fun h ↦
    IsDiscreteValuationRing.not_isField A (isField_of_isIntegral_of_isField hinj h)
  exact ((IsDiscreteValuationRing.TFAE (integralClosure A L) hnf).out 1 3).mpr hD

variable (K) in
/-- A valuation ring `v` of `L` that contains a henselian discrete valuation ring `A` and not its
field of fractions `K` is the integral closure of `A` in `L`, for `L / K` finite separable. -/
theorem mem_iff_isIntegral [Algebra.IsSeparable K L] (v : ValuationSubring L)
    (hA : ∀ a : A, algebraMap A L a ∈ v) {c : K} (hc : algebraMap K L c ∉ v) {x : L} :
    x ∈ v ↔ x ∈ integralClosure A L := by
  have := isDiscreteValuationRing_integralClosure A K L
  have : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension K L
  have hle {y : L} (hy : IsIntegral A y) : y ∈ v := by
    let f : A →+* v := (algebraMap A L).codRestrict v.toSubring hA
    obtain ⟨z, hz : (z : L) = y⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (hy.map_of_comp_eq f (.id L) rfl)
    exact hz ▸ z.2
  let B : ValuationSubring L :=
    { (integralClosure A L).toSubring with
      mem_or_inv_mem' := fun y ↦ by
        rcases ValuationRing.isInteger_or_isInteger (integralClosure A L) y with ⟨z, hz⟩ | ⟨z, hz⟩
        · exact .inl (hz ▸ z.2)
        · exact .inr (hz ▸ z.2) }
  have : IsDiscreteValuationRing B :=
    inferInstanceAs (IsDiscreteValuationRing (integralClosure A L))
  have hBv : B ≤ v := fun y hy ↦ hle hy
  rcases ValuationSubring.eq_self_or_eq_top_of_le hBv with h | h
  · rw [← h]; rfl
  · exact absurd (h ▸ ValuationSubring.mem_top _) hc

end UnramifiedEisenstein

open UnramifiedEisenstein in
/-- **Standard result.** (Unramified and totally ramified generators over a complete field.)
Let `K` be a field of characteristic zero, `L / K` a finite extension and `v` a valuation subring
of `L` such that `A = v ∩ K` is a complete discrete valuation ring with perfect residue field.
Then there are `α, ϖ ∈ L` with `L = K(α, ϖ)`, a monic `g ∈ A[X]` with separable reduction and
`g(α) = 0`, an integer `e > 0`, a monic polynomial of degree `e` over `K(α)` with root `ϖ`, a
uniformizer `π` of `A` and a unit `u` of `v` with `ϖ ^ e = π u`.

Source: J.-P. Serre, *Local Fields*, Springer GTM 67, 1979. By Chapter II, §2, Proposition 3 and
its Corollary 2, `v` is the integral closure of `A` in `L`, a discrete valuation ring. As the
residue field of `A` is perfect, Chapter III, §5, Corollary 3 to Theorem 3 gives the maximal
unramified subextension `T` of `L / K`, with `e(L/T) = e(L/K) = e`, `f(L/T) = 1`, and residue
field of `T` equal to that of `L`, separable over that of `A`. By Chapter I, §6, Proposition 16,
applied to `T / K` and an element `α` of the valuation ring of `T` whose residue generates the
residue extension, `T = K(α)` and the characteristic polynomial `g` of `α` lies in `A[X]` and
reduces to the minimal polynomial of that residue, which is separable. By Chapter I, §6,
Proposition 18, applied to the totally ramified `L / T`, a uniformizer `ϖ` of `L` has an Eisenstein
characteristic polynomial of degree `e` over `T` and `L = T(ϖ)`. A uniformizer `π` of `A` is one
of `T`, so `ϖ ^ e = π u` with `u` a unit of `v`.

Searched Mathlib, TauCeti, openai/math and Stacks. TauCeti proves both halves for nonarchimedean
local fields only, whose residue fields are finite
(`TauCeti.IsTotallyRamified.exists_eisenstein_adjoin_eq_top`,
`TauCeti.maximalUnramifiedExtension`), openai/math only over `ℚ_p`, and Stacks has the
totally ramified predicate `IsDiscreteValuationRing.IsTotallyRamifiedWithRespectTo` but not the
maximal unramified subextension. -/
theorem exists_unramified_eisenstein_generators {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [FiniteDimensional K L] (v : ValuationSubring L)
    [IsDiscreteValuationRing (v.comap (algebraMap K L))]
    [IsAdicComplete (maximalIdeal (v.comap (algebraMap K L))) (v.comap (algebraMap K L))]
    [PerfectField (ResidueField (v.comap (algebraMap K L)))] :
    ∃ (α ϖ : L) (g : (v.comap (algebraMap K L))[X]) (e : ℕ)
      (h : (IntermediateField.adjoin K {α})[X]) (π : v.comap (algebraMap K L)) (u : vˣ),
      g.Monic ∧ (g.map (residue (v.comap (algebraMap K L)))).Separable ∧
      g.eval₂ ((algebraMap K L).comp (v.comap (algebraMap K L)).subtype) α = 0 ∧
      0 < e ∧ h.Monic ∧ h.natDegree = e ∧ aeval ϖ h = 0 ∧
      Irreducible π ∧ ϖ ^ e = algebraMap K L π * (u : L) ∧
      IntermediateField.adjoin K {α, ϖ} = ⊤ := by
  set A := v.comap (algebraMap K L)
  let S := integralClosure A L
  have : HenselianLocalRing A := TauCeti.HenselianRing.henselianLocalRing A
  have := isDiscreteValuationRing_integralClosure A K L
  have : HenselianLocalRing S :=
    OAI.NumberTheory.Transcendence.Hensel.henselian_of_integral A (B := S)
  have : Module.Finite A S := IsIntegralClosure.finite A K L S
  have : IsFractionRing S L := integralClosure.isFractionRing_of_finite_extension K L
  have : FaithfulSMul A L := .trans A K L
  obtain ⟨α, ϖ, g, e, π, u, hg, hsep, hgα, he, hπ, hϖ, htop⟩ :=
    exists_span_pow_eq_top (A := A) (S := S)
  -- `v` is the integral closure `S` of `A`
  have hc : algebraMap K L (π : K)⁻¹ ∉ v := fun h ↦ hπ.not_isUnit <| by
    refine IsUnit.of_mul_eq_one ⟨(π : K)⁻¹, h⟩ (Subtype.ext ?_)
    exact mul_inv_cancel₀ fun h0 ↦ hπ.ne_zero (Subtype.ext h0)
  have hS {x : L} : x ∈ v ↔ x ∈ S := mem_iff_isIntegral K v (fun a ↦ a.2) hc
  let i : S →+* v := S.val.toRingHom.codRestrict v.toSubring fun x ↦ hS.mpr x.2
  -- the elements of `S` are polynomials in `ϖ` of degree less than `e` over `K(α)`
  let E := IntermediateField.adjoin K {(α : L)}
  have hE {a : S} (ha : a ∈ Algebra.adjoin A {α}) : (a : L) ∈ E := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rw [hx]; exact IntermediateField.mem_adjoin_simple_self K _
    | algebraMap a => exact E.algebraMap_mem (a : K)
    | add x y _ _ hx hy => exact E.add_mem hx hy
    | mul x y _ _ hx hy => exact E.mul_mem hx hy
  have hpoly (x : S) : ∃ p : E[X], p.degree < e ∧ aeval (ϖ : L) p = x := by
    have hx : x ∈ Submodule.span (Algebra.adjoin A {α}) ((fun j ↦ ϖ ^ j) '' Set.Iio e) :=
      htop ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨X ^ j, by simpa using hj, by simp⟩
    | zero => exact ⟨0, by simp [bot_lt_iff_ne_bot], by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, hpx⟩ := hx
      obtain ⟨q, hq, hqy⟩ := hy
      exact ⟨p + q, (degree_add_le _ _).trans_lt (max_lt hp hq), by simp [hpx, hqy]⟩
    | smul a x _ hx =>
      obtain ⟨p, hp, hpx⟩ := hx
      refine ⟨(⟨a, hE a.2⟩ : E) • p, (degree_smul_le _ _).trans_lt hp, ?_⟩
      rw [map_smul, hpx]
      rfl
  obtain ⟨p, hp, hpϖ⟩ := hpoly (ϖ ^ e)
  refine ⟨α, ϖ, g, e, X ^ e - p, π, Units.map i u, hg, hsep, ?_, he, monic_X_pow_sub hp,
    natDegree_eq_of_degree_eq_some ?_, ?_, hπ, ?_, ?_⟩
  · exact (hom_eval₂ g (algebraMap A S) S.val.toRingHom α).symm.trans (congrArg Subtype.val hgα)
  · rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  · simp [hpϖ]
  · exact congrArg Subtype.val hϖ
  · -- `S`, hence `L`, lies in `K(α, ϖ)`
    have hmem (x : S) : (x : L) ∈ IntermediateField.adjoin K {(α : L), (ϖ : L)} := by
      obtain ⟨q, -, hq⟩ := hpoly x
      rw [← hq, aeval_eq_sum_range]
      refine sum_mem fun j _ ↦ ?_
      rw [Algebra.smul_def]
      refine mul_mem ?_ (pow_mem (IntermediateField.subset_adjoin K _ (by simp)) j)
      exact IntermediateField.adjoin.mono K _ _ (by simp) (q.coeff j).2
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    exact div_mem (hmem a) (hmem b)

end SectionConjecture.Standard
