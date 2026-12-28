import SectionConjecture.Standard.SIdeles
import SectionConjecture.Standard.SIdelesDivisible

/-!
# Divisibility of the `S`-idèle classes of `K_S`

Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 10.11.5: the `S`-idèle
class group of `K_S` is `p`-divisible for `p ∈ S`. It is deduced here from the `p`-divisibility of
the `S`-idèles, and that from the local statement (loc. cit., Corollary 10.11.6), which is proved in
the directory `IdeleClassDivisibility`:
* `exists_eq_mul_pow_mul_of_orthogonal`: idèles orthogonal to the Kummer extensions of degree `p`
  unramified outside `S`;
* `exists_sIdeles_ideleClassExtension`: the principal ideal theorem in split Hilbert class fields;
* `localPowers_eq_top_or`: divisibility by `p` at one of any two places above `S`;
* `exists_moved_place`: conjugate places in the Hilbert class field of `ℚ(ζ_{p^n})`;
* `exists_pow_eq_of_mem_adjoin_padic_finset`: the local statement.
-/

namespace SectionConjecture.Standard

open PartI

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- **Standard result.** For a finite set `S` containing the prime `p`, multiplication by `p`
on the `S`-idèle classes of `K_S` is surjective.

J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
2008, Theorem 10.11.5, p. 708, proof on pp. 709–710. The places of `K` here are all places
above the rational primes of `S` and all archimedean places. In particular they contain
`S_p ∪ S_∞`. The group is written additively, as the cokernel of `E_S → J_S` in the exact
sequence on p. 710. This also applies at `p = 2`.

The proof is not the one of the book, which uses Poitou–Tate duality and the pro-`p` results of
§10.9. The local fields `(K_S)_𝔭` above `p` have `p`-divisible multiplicative groups by
`exists_pow_eq_of_mem_adjoin_padic_finset`, a consequence of class field theory and of the
unboundedness of the class numbers of the fields `ℚ(ζ_{p^n})`
(`exists_lt_classNumber_cyclotomic`). So the `S`-idèles are `p`-divisible
(`exists_nsmul_eq_of_idelesS_of_mem`), and so is their quotient `C_S`. -/
theorem exists_nsmul_eq_of_ideleClassesS (S : Finset ℕ) (p : ℕ) [Fact p.Prime] (hp : p ∈ S)
    (x : (ideleClassesS K Kb S).obj.V) :
    ∃ y : (ideleClassesS K Kb S).obj.V, p • y = x := by
  let π : idelesS K Kb S ⟶ ideleClassesS K Kb S := (ideleShortComplexS K Kb S).g
  have : CategoryTheory.Epi π := (shortExact_ideleClassesS K Kb S).epi_g
  have hπ : Function.Surjective π.hom.hom :=
    (Rep.epi_iff_surjective ((DiscreteMod.smooth (GalS K Kb S)).ι.map π)).mp
      (by infer_instance)
  obtain ⟨j, rfl⟩ := hπ x
  obtain ⟨y, rfl⟩ := exists_nsmul_eq_of_idelesS_of_mem K Kb S Fact.out hp j
  exact ⟨π.hom.hom y, (map_nsmul _ _ _).symm⟩

end SectionConjecture.Standard
