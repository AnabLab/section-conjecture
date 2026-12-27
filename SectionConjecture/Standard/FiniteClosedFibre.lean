import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Finiteness of a proper scheme over a local base

In N1b.2c of the split of S1, a horizontal closed subscheme has a special
fibre consisting of closed points. Finiteness of this fibre suffices,
since the image of the complement of the quasi-finite locus is closed.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

/-- A proper scheme over a noetherian local ring is finite if every point
over the closed point is closed. This is the closed-fibre argument for
N1b.2c of the split of S1, using the open quasi-finite locus. -/
theorem isFinite_of_closed_special_fibre {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of R)) [IsProper f]
    (h : ∀ y, f y = closedPoint R → IsClosed ({y} : Set Y)) :
    IsFinite f := by
  have : IsNoetherian Y :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  have hf : (f ⁻¹' {closedPoint R}).Finite := by
    obtain ⟨C, hC, hc, hi, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
      (show IsClosed (f ⁻¹' {closedPoint R}) from
        (isClosed_singleton_closedPoint R).preimage f.continuous)
    rw [he]
    refine hC.sUnion fun t ht ↦ ?_
    let y := (hi t ht).genericPoint
    have hy : IsGenericPoint y t := (hi t ht).isGenericPoint_genericPoint (hc t ht)
    have mem : y ∈ f ⁻¹' {closedPoint R} := he.symm ▸ Set.mem_sUnion_of_mem hy.mem ht
    rw [show t = {y} from hy.symm.trans (h y mem).closure_eq]
    exact Set.finite_singleton y
  suffices LocallyQuasiFinite f from IsFinite.of_isProper_of_locallyQuasiFinite f
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  by_contra hn
  obtain ⟨y, hy, hc⟩ := f.quasiFiniteLocus.isOpen.isClosed_compl.exists_closed_singleton
    (Set.nonempty_compl.mpr (fun e ↦ hn (SetLike.coe_injective e)))
  have he : f y = closedPoint R := by
    have hs : IsClosed ({f y} : Set (Spec (.of R))) := by
      simpa only [Set.image_singleton] using f.isClosedMap _ hc
    exact (Set.mem_singleton_iff.mp ((specializes_closedPoint _).mem_closed hs rfl)).symm
  have hf' : (f ⁻¹' {f y}).Finite := he.symm ▸ hf
  have : Finite (f.fiber (f y)) := (f.fiberHomeo (f y)).finite_iff.mpr hf'
  exact hy (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _))

end SectionConjecture.Standard
