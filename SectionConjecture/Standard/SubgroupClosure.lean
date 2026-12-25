import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Standard.SchematicClosure
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.AbelianQuotient

/-!
# The schematic closure of a finite subgroup of the generic fibre

Over a discrete valuation ring `O ⊆ k`, the schematic closure in a proper group scheme `𝒜` of a
finite closed subgroup `H` of the generic fibre is a finite locally free closed subgroup of `𝒜`
with generic fibre `H` (EGA IV₂ 2.8.5). It is the input that lets
`exists_abelian_scheme_quotient` of openai/math quotient a good model by `H`.

Searched Mathlib, TauCeti and openai/math for schematic closures of subgroups, or for flatness of
schematic closures over a discrete valuation ring: Mathlib has the scheme-theoretic image
(`Scheme.Hom.image`, `Scheme.Hom.imageι`), but none has its flatness or its group structure.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.AbelianQuotient.Construction
  (FiniteLocallyFree)

variable {k : Type} [Field k]

/-- **Standard result.** (Schematic closure of a finite subgroup.) Let `O ⊆ k` be a discrete
valuation ring with fraction field `k`, `𝒜` a proper group scheme over `O`, and `j : H → 𝒜_k` a
closed immersion of group schemes over `k` with `H` finite over `k`. Then the schematic closure
`H̄` of `H` in `𝒜` is a closed subgroup scheme of `𝒜`, finite and locally free over `O`, whose
generic fibre is `H` (compatibly with `j`).

Proof in the literature. By EGA IV₂, Proposition 2.8.5, `H̄` is the unique closed subscheme of
`𝒜` that is flat over `O` with generic fibre `H`: A. Grothendieck, J. Dieudonné, *Éléments de
géométrie algébrique IV*, Publ. Math. IHÉS 24 (1965), (2.8.5). It is proper over `O`. Every
irreducible component of the flat `O`-scheme `H̄` meets the generic fibre, which is finite, so
its special fibre has dimension `0`. Hence `H̄` is quasi-finite and proper, so finite, and finite
flat of finite presentation, that is finite locally free. By the same proposition, `H̄ ×_O H̄`
is the closure of `H × H`, and the unit section `Spec O → 𝒜` factors through `H̄`, so
multiplication, inverse and unit restrict to `H̄`.
Proof: from `schematicClosure`, `grpObjSchematicClosure` and `isFinite_schematicClosure_hom`. -/
theorem exists_finiteLocallyFree_closure (O : ValuationSubring k) [IsDiscreteValuationRing O]
    (𝒜 : Over (Spec (.of O))) [GrpObj 𝒜] [IsProper 𝒜.hom] (H : Over (Spec (.of k))) [GrpObj H]
    [IsFinite H.hom] (j : H ⟶ (genericFibre O).obj 𝒜) [IsMonHom j]
    (hj : IsClosedImmersion j.left) :
    ∃ (H' : Over (Spec (.of O))) (_ : GrpObj H') (i : H' ⟶ 𝒜) (e : (genericFibre O).obj H' ≅ H),
      IsMonHom i ∧ IsClosedImmersion i.left ∧ FiniteLocallyFree H'.hom ∧
        (genericFibre O).map i = e.hom ≫ j :=
  ⟨schematicClosure j, inferInstance, schematicClosureι j,
    (asIso (toGenericFibreSchematicClosure j)).symm, inferInstance, inferInstance,
    ⟨isFinite_schematicClosure_hom j, inferInstance, inferInstance⟩,
    (inv_toGenericFibreSchematicClosure_comp j).symm⟩

end SectionConjecture.Standard
