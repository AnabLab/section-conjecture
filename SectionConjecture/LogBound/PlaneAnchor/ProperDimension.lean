import OAI.NumberTheory.Transcendence.Geo.An.Arrow
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Relative dimension of a smooth proper family over a connected base

The image of an open and closed part of a smooth proper family is open
and closed in the base. Over a connected base it is empty or everything,
so a nonempty part has a complex point over any given complex point of
the base. Applied to the locus of a given relative dimension this shows
that one complex fibre determines the relative dimension of the family.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence Analytic

section

variable {T : Scheme.{0}} (X : SFT T) [Smooth X.π]

/-- A smooth family has relative dimension zero at every complex point
of a discrete fibre. -/
theorem rdim_eq_zero_of_discrete {t : T.pt ℂ} [DiscreteTopology (X.pt t)] (x : X.pt t) :
    X.π.rdim x.val.support = 0 := by
  obtain ⟨e, hx⟩ := X.π.hasDim_an x
  by_contra h
  have : Nonempty (Fin (X.π.rdim x.val.support)) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
  have ne := Module.punctured_nhds_neBot ℂ (Cn (X.π.rdim x.val.support)) (e x)
  have o : IsOpen {e x} := by
    rw [← Set.image_singleton]
    exact e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (isOpen_discrete {x}) (Set.singleton_subset_iff.mpr hx)
  exact ne.ne ((isOpen_singleton_iff_punctured_nhds _).mp o)

/-- On a connected fibre the relative dimension is constant. -/
theorem rdim_eq_of_connected {t : T.pt ℂ} [PreconnectedSpace (X.pt t)] (x y : X.pt t) :
    X.π.rdim x.val.support = X.π.rdim y.val.support := by
  have lc : IsLocallyConstant (fun x : X.pt t => X.π.rdim x.val.support) :=
    fun u => (X.π.isLocallyConstant_rdim u).preimage
      (Scheme.pt.continuous_support.comp continuous_subtype_val)
  exact lc.apply_eq_of_preconnectedSpace x y

end

variable {A : Type} [CommRing A] [PreconnectedSpace (Sp A)] (X : SchFT A)
  [Smooth X.π] [IsProper X.π]

/-- A nonempty open and closed part of a smooth proper family over a
connected base meets every complex fibre. -/
theorem exists_pt_mem_of_isClopen {W : Set X.X} (hW : IsClopen W) (ne : W.Nonempty)
    (t : (Sp A).pt ℂ) : ∃ y : X.pt t, y.val.support ∈ W := by
  have full : X.π '' W = Set.univ :=
    IsClopen.eq_univ ⟨X.π.isClosedMap _ hW.1, X.π.isOpenMap _ hW.2⟩ (ne.image _)
  obtain ⟨σ, rfl⟩ := Sp.ptEquiv.symm.surjective t
  obtain ⟨z, hz, e⟩ : (Sp.pt σ).support ∈ X.π '' W := full ▸ Set.mem_univ _
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := X.π) (g := Sp.map σ) z (IsLocalRing.closedPoint ℂ) e
  let c := X.cart (Sp.map σ)
  obtain ⟨y, hy⟩ := SFT.exists_ratPt_mem (X := X.baseChange (Sp.map σ))
    (Z := c.hom ⁻¹' W) ⟨w, show c.hom w ∈ W from hw.symm ▸ hz⟩
    (hW.2.preimage c.hom.continuous).isLocallyClosed
  exact ⟨c.ratEquiv y, hy⟩

/-- If one complex fibre has relative dimension d at all its points,
then so does the whole family. -/
theorem rdim_eq_of_fibre {d : ℕ} (t : (Sp A).pt ℂ)
    (h : ∀ y : X.pt t, X.π.rdim y.val.support = d) (x : X.X) : X.π.rdim x = d := by
  by_contra hx
  obtain ⟨y, hy⟩ := exists_pt_mem_of_isClopen X
    (W := {z | X.π.rdim z ≠ d}) (X.π.isLocallyConstant_rdim.isClopen_fiber d).compl ⟨x, hx⟩ t
  exact hy (h y)

/-- A smooth proper family over a connected base with a discrete
complex fibre is étale. -/
theorem etale_of_discrete (t : (Sp A).pt ℂ) [DiscreteTopology (X.pt t)] : Etale X.π :=
  Scheme.Hom.etale_iff_forall_etaleAt.mpr fun x => (X.π.smoothAt x).etaleAt
    (rdim_eq_of_fibre X t (rdim_eq_zero_of_discrete X) x)

/-- Such a family is finite. -/
theorem isFinite_of_discrete (t : (Sp A).pt ℂ) [DiscreteTopology (X.pt t)] :
    IsFinite X.π := by
  have := etale_of_discrete X t
  have : LocallyQuasiFinite X.π := ⟨fun {U} hU {V} hV e => by
    let := (X.π.appLE U V e).hom.toAlgebra
    have := (Etale.etale_appLE (f := X.π) hU hV e).toAlgebra
    exact inferInstanceAs (Algebra.QuasiFinite Γ(Sp A, U) Γ(X.X, V))⟩
  exact .of_isProper_of_locallyQuasiFinite _

end SectionConjecture.LogBound.PlaneAnchor
