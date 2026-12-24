import SectionConjecture.Foundations.ValuativeLift
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Points over a field from a Galois-fixed valuation

Two facts that turn a place with values in an algebraic closure into a point over the base field,
used for the marks in draft §5 (splitglobal.tex l.15–20, `CoverTower.exists_lift_of_markedPlace`).

* `SectionConjecture.eq_of_specMap_comp_eq`: points of a separated scheme over `K` with values in
  a domain are determined by their images under an injective map of `K`-algebras. For a valuation
  ring in its fraction field this is the uniqueness half of the valuative criterion, whose
  existence half is `exists_valuativeLift`. (For a map of fields, `SAV.spec_injective` gives this
  for every scheme over `K`.)
* `SectionConjecture.exists_algHom_comp_eq_of_forall_fixed`: a map of `K`-algebras into the
  algebraic closure of a field `L` of characteristic zero whose values are fixed by `Gal(L̄/L)`
  takes values in `L`.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory

/-- Points of a separated scheme over `K` with values in a domain `L` are determined by their
images under an injective map `L → M` of `K`-algebras. For the inclusion of a valuation ring in its
fraction field this is the uniqueness half of the valuative criterion. -/
theorem eq_of_specMap_comp_eq {K L M : Type} [Field K] [CommRing L] [IsDomain L] [CommRing M]
    [Algebra K L] [Algebra K M] {X : Over (Spec (.of K))} [IsSeparated X.hom]
    (i : L →ₐ[K] M) (hi : Function.Injective i) {x y : SAV.spec K L ⟶ X}
    (h : SAV.specMap i ≫ x = SAV.specMap i ≫ y) : x = y := by
  have : AlgebraicGeometry.IsReduced (SAV.spec K L).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of L)))
  have : IsDominant (SAV.specMap i).left := by
    constructor
    change DenseRange (PrimeSpectrum.comap i.toRingHom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot i.toRingHom).mp hi]
    exact bot_le
  ext1
  exact ext_of_isDominant_of_isSeparated X.hom ((Over.w x).trans (Over.w y).symm)
    (SAV.specMap i).left (congrArg (fun u => u.left) h)

/-- A map of `K`-algebras into the algebraic closure of a field `L` of characteristic zero whose
values are fixed by `Gal(L̄/L)` factors through `L`, since `L̄/L` is Galois. -/
theorem exists_algHom_comp_eq_of_forall_fixed {K A L : Type*} [Field K] [Semiring A]
    [Algebra K A] [Field L] [CharZero L] [Algebra K L] (ψ : A →ₐ[K] AlgebraicClosure L)
    (h : ∀ a (g : Gal(AlgebraicClosure L / L)), g (ψ a) = ψ a) :
    ∃ ψ' : A →ₐ[K] L, (IsScalarTower.toAlgHom K L (AlgebraicClosure L)).comp ψ' = ψ := by
  let j := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  have hr (a : A) : ψ a ∈ j.range := by
    obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (ψ a)).mpr (h a)
    exact ⟨x, hx⟩
  let e := AlgEquiv.ofInjective j (algebraMap L (AlgebraicClosure L)).injective
  refine ⟨e.symm.toAlgHom.comp (ψ.codRestrict j.range hr), AlgHom.ext fun a => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨ψ a, hr a⟩)

end SectionConjecture
