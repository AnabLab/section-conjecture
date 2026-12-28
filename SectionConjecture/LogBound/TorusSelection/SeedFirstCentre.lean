import SectionConjecture.LogBound.TorusCharts.CentredSpread
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase

/-!
# The first centre and the generic desk evaluation

Doubt 13 (#3672), step 1 of `Coverage.ordinary_seed_algebraic` (#4501), in the split of #3672
comment 8138153287. The desk evaluation `δ₀ : A →+* K₁` is given over a finite extension `K₁`
of the function field `K` of the base. Here `A` is any finitely generated `ℚ`-algebra; for the
coordinate ring of a hall, the instance `Hall.finiteType_rat` supplies this.

`Centre.exists_generic_eval` chooses a centre `B₀` whose field is `K₁` itself, together with
`δ : A →+* B₀.ring` such that `B₀.M.e ∘ δ = δ₀` and every test `h ∈ ts` with `δ₀ h ≠ 0`
becomes a unit `δ h`. The proof spreads the images of finitely many `ℚ`-algebra generators of
`A` and of the tests (`Centre.choose`), and then factors `δ₀` through the injective `B₀.M.e`.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open Vertical AV MvPolynomial

/-- The coordinate ring of a hall is a finitely generated `ℚ`-algebra: it is smooth, hence of
finite presentation, over the number field `H.E`. -/
instance Hall.finiteType_rat (H : Hall) : Algebra.FiniteType ℚ H.A :=
  Algebra.FiniteType.trans (S := H.E) inferInstance inferInstance

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family}

namespace Centre

/-- **The first centre with a generic desk evaluation.** Over the field `K₁` itself, choose a
centre `B₀` and a lift `δ` of the desk evaluation `δ₀` to its ring, `B₀.M.e ∘ δ = δ₀`, such
that every test `h ∈ ts` (nonzero under `δ₀`) is a unit on the whole cover. -/
theorem exists_generic_eval [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {P : V.family.B k} (a : U.At P) (hN : 0 < N)
    (K : Type) [Field K] [CharZero K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin n) U.C.R) K]
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (δ₀ : A →+* K₁) (ts : Finset A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    ∃ (B₀ : Centre U N K K₁) (δ : A →+* B₀.ring),
      B₀.M.e.comp δ = δ₀ ∧ ∀ h ∈ ts, IsUnit (δ h) := by
  classical
  have : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap K K₁).injective
  obtain ⟨gens, hgens⟩ := Algebra.FiniteType.out (R := ℚ) (A := A)
  have : Algebra.IsSeparable K K₁ := Algebra.IsSeparable.of_integral K K₁
  obtain ⟨B₀, hs, hu⟩ := Centre.choose (L := K₁) a hN K (δ₀ '' ↑(gens ∪ ts))
    ((Finset.finite_toSet _).image _)
  let e := B₀.M.e
  -- The rationals lie in the range of `e`, through the constants `k` of the base.
  have hrat : ∀ q : ℚ, (algebraMap ℚ K₁ q) ∈ e.range := by
    intro q
    let r : MvPolynomial (Fin n) U.C.R := algebraMap k _ (algebraMap ℚ k q)
    refine ⟨algebraMap (Localization.Away (U.h * B₀.M.b)) _
      (algebraMap (MvPolynomial (Fin n) U.C.R) _ r), ?_⟩
    rw [B₀.M.base r]
    exact congrArg (fun f : ℚ →+* K₁ => f q) (RingHom.ext_rat
      ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin n) U.C.R) K).comp
        ((algebraMap k (MvPolynomial (Fin n) U.C.R)).comp (algebraMap ℚ k))))
      (algebraMap ℚ K₁))
  -- Every value of `δ₀` lies in the range of `e`.
  have hrange : ∀ x : A, δ₀ x ∈ e.range := by
    intro x
    have hx : x ∈ Algebra.adjoin ℚ (↑gens : Set A) := hgens ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact hs ⟨x, Finset.mem_coe.mpr (Finset.mem_union_left _ hx), rfl⟩
    | algebraMap q =>
      rw [RingHom.map_rat_algebraMap]
      exact hrat q
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  let iso : B₀.ring ≃+* e.range :=
    RingEquiv.ofBijective e.rangeRestrict
      ⟨fun x y h => B₀.M.injective (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  let δ : A →+* B₀.ring := iso.symm.toRingHom.comp (δ₀.codRestrict e.range hrange)
  have hδ : ∀ x, e (δ x) = δ₀ x := fun x =>
    congrArg Subtype.val (iso.apply_symm_apply (δ₀.codRestrict e.range hrange x))
  refine ⟨B₀, δ, RingHom.ext hδ, fun h hh => ?_⟩
  obtain ⟨u, hu'⟩ := hu (δ₀ h) ⟨h, Finset.mem_coe.mpr (Finset.mem_union_right _ hh), rfl⟩
    (hts h hh)
  have : δ h = u := B₀.M.injective ((hδ h).trans hu'.symm)
  exact this ▸ u.isUnit

end Centre
end
end SectionConjecture.LogBound.TorusCharts
