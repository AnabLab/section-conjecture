import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Weil's extension theorem over a discrete valuation ring

A morphism from a smooth scheme to a smooth separated group scheme over a discrete valuation
ring that is defined at every point of codimension at most one is defined everywhere.
-/

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture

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
  sorry

end SectionConjecture
