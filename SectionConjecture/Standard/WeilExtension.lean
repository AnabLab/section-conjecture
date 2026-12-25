import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import SectionConjecture.Standard.WeilExtension.Difference

/-!
# Weil's extension theorem over a discrete valuation ring

A morphism from a smooth scheme to a smooth separated group scheme over a discrete valuation
ring that is defined at every point of codimension at most one is defined everywhere.
-/

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture

open WeilExtension

universe u

/-- **Standard result** (Weil's extension theorem). Let `R` be a discrete valuation ring, `Z` a
smooth `R`-scheme and `G` a smooth separated `R`-group scheme. An `R`-morphism to `G` from an
open subscheme `U` of `Z` that contains every point of codimension at most one extends to an
`R`-morphism `Z ⟶ G`.
S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, Springer 1990, §4.4, Theorem 1, for
the normal noetherian base `Spec R`. There the map is an `R`-rational map, defined on an open
subscheme that is dense in every fibre. Here `U` contains the generic points of the irreducible
components of both fibres: those of the special fibre have codimension one in `Z`, which is flat
over `R`. The point `z` has codimension `Order.coheight z`, the Krull dimension of its local ring
(`AlgebraicGeometry.ringKrullDim_stalk_eq_coheight`).

Searched Mathlib, TauCeti and openai/math. Mathlib has rational maps and their domain of
definition (`Scheme.RationalMap.domain`) but no extension theorem. In openai/math,
`AbelianScheme.HomExtension.neron_extension_of_abelian_hom` extends homomorphisms between
abelian schemes with the difference map `(x, y) ↦ u(x) u(y)⁻¹`, which needs a group law on
the source. -/
theorem Standard.exists_extension_of_coheight_le_one {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (Z G : Over (Spec (.of R))) [Smooth Z.hom] [GrpObj G]
    [Smooth G.hom] [IsSeparated G.hom] (U : Z.left.Opens)
    (hU : ∀ z : Z.left, Order.coheight z ≤ 1 → z ∈ U) (g : U.toScheme ⟶ G.left)
    (hg : g ≫ G.hom = U.ι ≫ Z.hom) :
    ∃ g' : Z ⟶ G, U.ι ≫ g'.left = g := by
  have : IsReduced Z.left := Smooth.isReduced Z.hom
  have hd : Dense (U : Set Z.left) := by
    intro z
    obtain ⟨t, ht, -, hc⟩ := exists_generalization_of_coheight_le_one Z.hom z
    exact closure_mono (Set.singleton_subset_iff.mpr (hU t hc)) ht.mem_closure
  let h : sub Z U ⟶ G := Over.homMk g hg
  suffices ∃ f : Z.left ⟶ G.left, f ≫ G.hom = Z.hom ∧ U.ι ≫ f = g by
    obtain ⟨f, hf, he⟩ := this
    exact ⟨Over.homMk f hf, he⟩
  apply exists_extension_of_smooth_local Z.hom G.hom U hd g hg
  intro z
  obtain ⟨V, hz, f, he⟩ := exists_difference Z G U hU h z
  obtain ⟨t, ht, hp, hc⟩ := exists_generalization_of_coheight_le_one Z.hom z
  exact smooth_local_map U h V f he z hz t (hU t hc) ht hp

end SectionConjecture
