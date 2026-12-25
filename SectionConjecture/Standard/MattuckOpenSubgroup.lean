import SectionConjecture.PartI.Defect
import SectionConjecture.PartI.LocalPointTopology
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# An open subgroup of `A(L)` isomorphic to `ℤ_p^{g [L : ℚ_p]}`

The analytic half of Mattuck's theorem, for `L` finite over `ℚ_p` with the point topology
`SectionConjecture.AV.Local.pointTopology`.
-/

open SAV Module
open scoped Topology

namespace SectionConjecture.Standard

/-- **Standard result** (Mattuck's theorem, analytic part). Let `A` be an abelian variety of
dimension `g` over `k`, and `L ⊇ k` a field finite over `ℚ_p`, normed compatibly with `ℚ_p`. Then
`A(L)`, with its topology as an analytic group (`AV.Local.pointTopology`, defined by the norms of
the coordinates of an affine chart at the origin), has an open subgroup isomorphic to
`ℤ_p^{g [L : ℚ_p]}`. A. Mattuck, *Abelian varieties over `p`-adic ground fields*, Ann. of Math. 62
(1955), 92–119, main theorem (p. 92): over a field complete for a non-archimedean absolute value,
`A` has a subgroup of rational points analytically isomorphic and homeomorphic to `𝒪_L^g`; it is
a neighbourhood of `0`, the image of a polydisc under the inverse of the formal group logarithm.
Here `𝒪_L ≅ ℤ_p^{[L : ℚ_p]}` as a group. Equivalently, `A(L)` is a commutative `p`-adic Lie group of
dimension `g [L : ℚ_p]` over `ℚ_p`, and such a group has an open subgroup isomorphic to `ℤ_p^N`,
`N` the dimension (J.-P. Serre, *Lie Algebras and Lie Groups*, Part II, Ch. IV, §8–9, and Ch. V,
§7). Searched Mathlib, TauCeti and openai/math (`Mattuck`, `FormalGroup`, `LieGroup`, `ShaAV`):
openai/math has formal group laws and their logarithms over rings, but none has the formal group
of an abelian variety or an open subgroup of its local points. -/
theorem exists_isOpen_addSubgroup_addEquiv_padicInt (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (A : AbVar k) (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L]
    [FiniteDimensional ℚ_[p] L] [Algebra k L] :
    ∃ U : AddSubgroup (A.Point L), IsOpen[AV.Local.pointTopology A L] (U : Set (A.Point L)) ∧
      Nonempty (U ≃+ (Fin (A.dimNat * finrank ℚ_[p] L) → ℤ_[p])) := by
  sorry

end SectionConjecture.Standard
