import SectionConjecture.Standard.MattuckOpenSubgroup.Chart
import SectionConjecture.Standard.MattuckOpenSubgroup.Lattice
import SectionConjecture.Standard.MattuckOpenSubgroup.Logarithm

/-!
# An open subgroup of `A(L)` isomorphic to `ℤ_p^{g [L : ℚ_p]}`

The analytic half of Mattuck's theorem, for `L` finite over `ℚ_p` with the point topology
`SectionConjecture.AV.Local.pointTopology`. This is the full logarithm lattice used in Lemma 2.2
(`intnorms.tex`, lines 219–228). The local logarithm has a discrete kernel and its image
spans all tangent directions, by taking limits along arcs in a standard smooth chart.
-/

open SAV Module
open scoped Topology

namespace SectionConjecture.Standard

open Mattuck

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
  let : NontriviallyNormedField L := { ‹NormedField L› with
    non_trivial := by
      obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm ℚ_[p]
      exact ⟨algebraMap ℚ_[p] L x, by rwa [norm_algebraMap']⟩ }
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  have hv : ‖(p : L)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨O, hO⟩ := exists_standardSmooth_originChart A
  obtain ⟨u⟩ := O.exists_logarithm (Fact.out : p.Prime) hv
  obtain ⟨a, ha⟩ := exists_arc (n := A.dimNat) O.R (O.atZero L)
  have hs : Submodule.span ℚ_[p] (Set.range (logCoords u a)) = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨y, hy, hd⟩ := ha v
    exact mem_span_of_arc p hv u a v y hy hd
  let _ := AV.Local.pointTopology A L
  have := AV.Local.isTopologicalAddGroup_pointTopology A L
  have : CompactSpace (A.Point L) :=
    AV.Local.compactSpace_chartTopology (AV.Local.adjoin_pointGens A)
  obtain ⟨hf, H, ho, hk⟩ := exists_injective_restriction p hv u a hs
  have hr : finrank ℚ_[p] (Fin A.dimNat → L) = A.dimNat * finrank ℚ_[p] L := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [← hr]
  exact exists_isOpen_of_log p (logCoords u a) hf hs H ho hk

end SectionConjecture.Standard
