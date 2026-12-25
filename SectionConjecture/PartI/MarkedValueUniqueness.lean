import SectionConjecture.Inputs.Classical
import SectionConjecture.PartI.LevelValues
import SectionConjecture.PartI.MarkedGeometricConjugate

/-!
# Values at marks of sections that agree modulo `closure ⁅Δ, Δ⁆`

Draft Theorem 7.5 (layerfinite.tex l.243–245) uses the marks over the subfield `E` of the
constants after lifting them back to `K` (cutjoint.tex l.170–173: "The `p`-tower over `F` pulls
back to the one over `K`. The lifted marks agree by uniqueness of compatible systems"). A lifted
mark is a mark of a section `f'` that agrees with the original section `f` only modulo the closed
commutator subgroup `closure ⁅Δ, Δ⁆` of the geometric fundamental group `Δ`. We state that the
value of a point of a geometrically abelian cover at such a mark is its value at a mark of `f`.

For two marks of the same section this is `MarkedPlace.reduce_eq_reduce`, but its proof does not
carry over: an `n`-th root `b` of the point need not be fixed by `closure ⁅Δ, Δ⁆`.
-/

noncomputable section

namespace SectionConjecture

open IsDedekindDomain
open scoped _root_.NumberField

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

namespace MarkedPlace

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

/-- **The value at a mark depends only on the section modulo `closure ⁅Δ, Δ⁆`** (draft
Theorem 7.5, layerfinite.tex l.243–245; cutjoint.tex l.173: "The lifted marks agree by uniqueness
of compatible systems", and l.141–144: the geometric centralizer of an abelian section "is zero
over … a finite extension of a local field, by finiteness of rational torsion"). Let `Z` and
`Z'` be marks at a finite place `w` of `K` of sections `f` and `f'` that agree modulo
`closure ⁅Δ, Δ⁆`. Let `a ∈ J(Ω)` be fixed by the preimage of a subgroup `U` of `π₁` that contains
the values of `f` and `closure ⁅Δ, Δ⁆`, such as the subgroup of a geometrically abelian cover.
Then the reductions of `a` at `Z` and at `Z'` agree.

For `f' = f` this is `MarkedPlace.reduce_eq_reduce`. Its proof does not carry over, since an
`n`-th root of `a` need not be fixed by `closure ⁅Δ, Δ⁆`.

Proof sketch. We may take both marks with maximal domain (`MarkedPlace.exists_maximalDomain`).
* The two marks lie over the same `K̄_w`-point of the curve. Over a finite extension of `K` over
  which the curve has a rational point, the Abel map based there detects the residue maps
  (`exists_abel_graph`, as in `MarkedConstantExtension.exists_comparable_mark`). The
  decomposition elements of the two marks agree modulo `closure ⁅Δ, Δ⁆`, so the reductions of
  its generic value agree by local Kummer injectivity (`PointKummer.eq_reduce_of_mod_commutator`,
  `AV.Local.eq_zero_of_forall_nsmul_local`).
* So `Z'` is `Z` after a geometric `δ ∈ Gal(Ω/K̄ F)`: `Z'.W = δ⁻¹ Z.W` and `Z'.r = Z.r ∘ δ`,
  since `Gal(Ω/F)` acts transitively on the places over a place of `F`, and the decomposition
  group on the residue embeddings over it (Bourbaki, *Commutative Algebra*, Ch. V, §2, no. 2,
  Thm. 2). Both marks are the chosen embedding on the constants, so `δ` fixes them.
* Two decomposition elements of `Z'` that act alike through `Z'.r` differ by an element of the
  inertia group, which dies in `π₁`. So `δ⁻¹ f(γ) δ = f'(γ)` for `γ` in the image of `G_{K_w}`,
  and the image of `δ` in `Δ / closure ⁅Δ, Δ⁆ = T̂ J` is fixed by `G_{K_w}`. It vanishes, since
  `J(M)` has finite torsion for every finite extension `M` of `K_w` (Mattuck, *Abelian
  varieties over p-adic ground fields*, Ann. of Math. 62 (1955)).
* So `δ` lies in `U` and fixes `a`, and the reduction of `a` at `Z'` is that of `δ a = a` at
  `Z`.

Proof: from `MarkedPlace.reduce_eq_reduce`, `MarkedPlace.exists_geometric_conj_of_mod_commutator`,
`MarkedPlace.mem_closure_commutator_of_conj` and `PointKummer.reduce_eq_reduce_map`. -/
theorem reduce_eq_reduce_of_mod_commutator (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {f f' : GK K F → Pi1 K F}
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hf' : ∀ g, f' g * (f g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {w : HeightOneSpectrum (𝓞 K)}
    (Z : MarkedPlace φ f (SAV.Place.finite w)) (Z' : MarkedPlace φ f' (SAV.Place.finite w))
    (J : SAV.AbVar K) {U : Subgroup (Pi1 K F)} (hU : ∀ g, f g ∈ U)
    (hUc : (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤ U)
    {a : J.Point (Ω F)}
    (ha : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → J.map (σ.toAlgHom.restrictScalars K) a = a) :
    PointKummer.reduce J Z.r a = PointKummer.reduce J Z'.r a := by
  have _ := hab
  -- take both marks with maximal domain
  obtain ⟨Z₁, hZ₁⟩ := Z.exists_maximalDomain
  obtain ⟨Z₁', hZ₁'⟩ := Z'.exists_maximalDomain
  have hU' (g : GK K F) : f' g ∈ U := by
    have h := U.mul_mem (hUc (hf' g)) (hU g)
    rwa [inv_mul_cancel_right] at h
  rw [Z.reduce_eq_reduce Z₁ J hU ha, Z'.reduce_eq_reduce Z₁' J hU' ha]
  -- `Z₁'` is `Z₁` after a geometric `δ`, which lies in `closure ⁅Δ, Δ⁆ ≤ U`
  obtain ⟨δ, hδ, hδW, hδr⟩ :=
    Z₁.exists_geometric_conj_of_mod_commutator ci hF (by omega) hf' Z₁' hZ₁ hZ₁'
  have hδmem (z : Ω F) (hz : z ∈ Z₁'.W) : δ z ∈ Z₁.W := by
    rw [← hδW, ← AlgEquiv.smul_def]
    exact ValuationSubring.smul_mem_pointwise_smul δ z Z₁'.W hz
  rw [PointKummer.reduce_eq_reduce_map J Z₁.r Z₁'.r δ hδmem fun z hz ↦ hδr z hz _,
    ha δ (hUc (Z₁.mem_closure_commutator_of_conj hF hres hf' Z₁' hδ hδW hδr))]

end MarkedPlace

end SectionConjecture
