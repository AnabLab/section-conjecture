import SectionConjecture.LogBound.PlaneAnchor.BasisByFibres
import SectionConjecture.LogBound.PlaneAnchor.ReadingBasis
import SectionConjecture.LogBound.PlaneAnchor.MarkedTurn

/-!
# The algebraic rank test on the smooth open

Use the lifted classes themselves as columns in an ambient free module.
Their maximal minors define the bad locus over the base ring. At a marked
point the periods are invertible exactly when one of these minors survives.
Thus the test refers to the original lifts and one can test a geometric
point in any marking above it.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open AlgebraicGeometry Module Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo

namespace PlaneAnchor.Regular

variable {A k n : Type} [CommRing A] [Fintype k] [Fintype n]

/-- The ideal of the locus where the columns lose rank. -/
def rankIdeal (D : Matrix k n A) : Ideal A :=
  Ideal.span (Set.range fun fg : (Fin (Fintype.card n) → k) × (Fin (Fintype.card n) → n) =>
    (D.submatrix fg.1 fg.2).det)

/-- A nonzero maximal minor detects injectivity on the evaluated columns. -/
theorem rankIdeal_test (D : Matrix k n A) (σ : A →+* ℂ) :
    ¬ rankIdeal D ≤ RingHom.ker σ ↔ Function.Injective (D.map σ).mulVec := by
  rw [injective_mulVec_iff_rank, ← (D.map σ).rank_le_card_width.ge_iff_eq,
    le_rank_iff_minor, rankIdeal, Ideal.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, RingHom.mem_ker, Prod.forall, RingHom.map_det, not_forall]
  rfl

open BasisByFibres

omit [Fintype k] in
/-- It suffices to test the columns in any free module. -/
theorem unit_of_injective_columns [DecidableEq n]
    {M V : Type} [AddCommGroup M] [Module A M] [AddCommGroup V] [Module ℂ V]
    {σ : A →+* ℂ} {f : M → V} (h : IsBC σ f) (u : M →ₗ[A] (k → A)) (v : n → M)
    {Q : Matrix n n ℂ} {b : n → V} (e : Expresses Q (f ∘ v) b)
    (hi : Function.Injective ((columns u v).map σ).mulVec) : IsUnit Q := by
  refine mulVec_injective_iff_isUnit.mp (fun x y hxy => hi ?_)
  rw [columns_map_mulVec h, columns_map_mulVec h, e.linearCombination,
    e.linearCombination, hxy]

end PlaneAnchor.Regular

namespace PlaneTest

open PlaneAnchor.Regular PlaneAnchor.Regular.BasisByFibres

variable [Comparison] [CohomologyFiberLaws] {H : Hall}
    {n : Type} [Fintype n] [DecidableEq n]
    {X U : Cell (SchFT H.A)} {j : U ⟶ X} {m : Marking H n X 1} {a : n → U.HN 1}

/-- An algebraic ideal cuts out exactly the singular marked readings. -/
theorem Readings.exists_rankIdeal (r : Readings j m a) (hX : Compatible X) :
    ∃ I : Ideal H.A, ∀ s, IsUnit (r.matrix j m a s) ↔ ¬ I ≤ RingHom.ker (H.eval s) := by
  have h := hX.bundle 1
  let _ := h.finite
  let _ := h.projective
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' H.A (X.HN 1)
  obtain ⟨u, hu⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨rankIdeal (columns u r.lift), fun s => ?_⟩
  rw [rankIdeal_test]
  exact ⟨fun hs => injective_eval (h.period_bc (H.eval s)) u p hu
    (reading_basis j m a r s hs),
    unit_of_injective_columns (h.period_bc (H.eval s)) u r.lift (r.expresses s)⟩

variable (P : MarkedPlane H n)

/-- In particular the criterion can be applied to any one marking over each point. -/
theorem MarkedPlane.exists_rankIdeal :
    ∃ I : Ideal H.A, ∀ s, IsUnit (P.matrix s) ↔ ¬ I ≤ RingHom.ker (H.eval s) :=
  P.readings.exists_rankIdeal P.compat

/-- Invertibility at one lift suffices for all markings above the point. -/
theorem MarkedPlane.unit_of_loc {s t : H.Mark} (e : H.loc s = H.loc t)
    (h : IsUnit (P.matrix s)) : IsUnit (P.matrix t) := by
  obtain ⟨I, hI⟩ := P.exists_rankIdeal
  have he : H.eval s = H.eval t := congrArg (fun x : H.Pt => x.toRingHom) e
  rw [hI, ← he]
  exact (hI s).mp h

/-- The same algebraic lifts give the frame and the coefficients on the common open. -/
theorem MarkedPlane.frame [GeometricPeriods.Tin] [MarkedGeneratorLaws]
    (h : ∀ s, IsUnit (P.matrix s)) :
    Lifted (Cell.singleMap P.j) P.a ∧
      ∃ Q : Panel 2 H n, Nonempty (Realizes (Cell.singleMap P.j) P.m P.a P.readings Q) := by
  obtain ⟨Q, ⟨r⟩⟩ := realizes_of_units _ P.m P.a P.readings P.compat
    (by intro _ _ v V _ _ f hf hv; exact basis_by_fibres v V f hf hv) h
  exact ⟨⟨r.basis, fun i => by rw [r.reps, P.readings.restrict]⟩, Q, ⟨r⟩⟩

end PlaneTest
end SectionConjecture.LogBound
