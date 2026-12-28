import SectionConjecture.Standard.ClassFormation.InvariantChange
import SectionConjecture.Standard.IdeleClassFormation.AlphaBijective
import SectionConjecture.Standard.IdeleClassFormation.AlphaTransport
import SectionConjecture.Standard.IdeleClassFormation.InvariantComparison

/-!
# `α¹` for the `S`-idèle class formation over any algebraic closure

`bijective_alphaMap_one_ideleClassesSInvariant` proves that `α¹(U, ℤ/n)` is bijective for the
class formation `(G_S, C_S)` built over the separable closure of `K`. The invariant maps
`closureInvariant e S` over another algebraic closure `B` are obtained from it by an isomorphism of
coefficient modules and an isomorphism of Galois groups, and bijectivity of `α¹` survives both
(`bijective_alphaMap_transportInvariant`, `bijective_alphaMap_changeGroupInvariant`).
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Abelian PartI DiscreteMod

variable {K B : Type} [Field K] [NumberField K] [Field B] [CharZero B] [Algebra K B]
  [IsAlgClosure K B] (e : SeparableClosure K ≃ₐ[K] B) (S : Finset ℕ)

/-- **`α¹(U, ℤ/n)` is bijective for `closureInvariant`**, for every open subgroup `U` of `G_S`
and every `n ≥ 1`. -/
theorem bijective_alphaMap_one_closureInvariant {p : ℕ} (hpS : p ∈ S) (hp : p.Prime)
    (U : Subgroup (GalS K B S)) (hU : IsOpen (U : Set (GalS K B S))) (n : ℕ) [NeZero n] :
    Function.Bijective (alphaMap (closureInvariant e S U) (trivialZMod U n) 1 (by norm_num)) := by
  have hpre := bijective_alphaMap_one_ideleClassesSInvariant K S hpS hp
    (Subgroup.comap (galSEquiv e S).toMulEquiv.toMonoidHom U)
    (hU.preimage (galSEquiv e S).continuous) n
  have htr := bijective_alphaMap_transportInvariant (ideleClassesSChangeIso e S)
    (ideleClassesSInvariant K S) (Subgroup.comap (galSEquiv e S).toMulEquiv.toMonoidHom U)
    (trivialZMod (Subgroup.comap (galSEquiv e S).toMulEquiv.toMonoidHom U) n) hpre
  exact bijective_alphaMap_changeGroupInvariant (galSEquiv e S) (ideleClassesS K B S)
    (transportInvariant (ideleClassesSChangeIso e S).inv (ideleClassesSInvariant K S)) U n htr

end SectionConjecture.Standard
