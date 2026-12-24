import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.PartI.PermutationLevels
import Mathlib.FieldTheory.Galois.Infinite

/-!
# The index formula `d_j = p^{2gn}[L_j : K]` (draft §5, eq:index)

Item P1 of the proof plan of Theorem 5.1 (#557, #705). In §5 of the draft (`splitglobal.tex`
l.297–310): "Choose `P = p^u T ⋊ H` […] We have `P_j = p^{u+j} T ⋊ H^{p^j}`. […] Set `n = u + j`.
Let `L_j` be the field fixed by the preimage of `H^{p^j}` in `G_K`. Thus
`d_j = [Γ : P_j] = p^{2gn}[L_j : K]`."

Here `Γ = Gamma ρ = T ⋊ G` with `T = Δ^{ab}` and `G = tateImage ρ` the image of an outer action
`ρ` of a group `G'` (for instance `G_{K,S}`) on `Δ`. The group `G'` is a quotient of `G_K` by `q`
(for `G_{K,S}`, `q` is the quotient map). The level `P_j` is
`affineLevel (tateImageAction ρ) (p ^ n) H` for `H = H^{p^j}` (`PartI/PermutationLevels.lean`).

* `levelField q ρ H`: the field `L` fixed by the preimage of `H` in `G_K`.
* `finrank_levelField`: `[L : K] = [G : H]` for an open `H`.
* `index_gamma_affineLevel`: `[Γ : T^{p^n} ⋊ H] = [T : T^{p^n}] · [L : K]`.
* `index_powRange_geomTate` (a goal): `[T : T^{p^n}] = p^{2gn}` for `T = Δ^{ab}`, that is,
  `rank T = 2g`. It follows from `Δ^{ab} ≅ T_p J_X` (#623) and `card_tateModuleLevel_eq` (#627).
* `metro_index`: the index formula (eq:index), `[Γ : P_j] = p^{2gn} [L_j : K]`.
-/

namespace SectionConjecture.PartI

open SectionConjecture TauCeti

section Field

variable {K Kb : Type*} [Field K] [Field Kb] [Algebra K Kb]
variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
variable {G : Type*} [Group G]
variable (q : Gal(Kb/K) →* G) (ρ : G →* ContinuousOut D)

/-- The map `G_K → G = im(G_K → Aut T)` (draft §5, splitglobal.tex l.110–112), through a
quotient `q : G_K → G'` and an outer action `ρ` of `G'` on `Δ`. -/
noncomputable def galToTateImage : Gal(Kb/K) →* tateImage ρ :=
  ((outerAb D).comp ρ).rangeRestrict.comp q

theorem galToTateImage_surjective (hq : Function.Surjective q) :
    Function.Surjective (galToTateImage q ρ) :=
  ((outerAb D).comp ρ).rangeRestrict_surjective.comp hq

theorem continuous_galToTateImage [TopologicalSpace G] (hq : Continuous q)
    (hρ : Continuous ρ) :
    Continuous (galToTateImage q ρ) :=
  Continuous.subtype_mk (((continuous_outerAb D).comp hρ).comp hq) _

/-- **The field `L_j`** (draft §5, splitglobal.tex l.307–308): the field fixed by the preimage
in `G_K` of a subgroup `H` of `G = im(G_K → Aut T)`. For `H = H^{p^j}` this is `L_j`. -/
noncomputable def levelField (H : Subgroup (tateImage ρ)) : IntermediateField K Kb :=
  IntermediateField.fixedField (H.comap (galToTateImage q ρ))

/-- **`[L : K] = [G : H]`** for an open subgroup `H` of `G = im(G_K → Aut T)` (draft §5,
splitglobal.tex l.307–310), by infinite Galois theory: the preimage of `H` in `G_K` is open,
hence closed, so it is the fixing subgroup of its fixed field. -/
theorem finrank_levelField [TopologicalSpace G] [IsGalois K Kb] (hq : Continuous q)
    (hq' : Function.Surjective q) (hρ : Continuous ρ) (H : Subgroup (tateImage ρ))
    (hH : IsOpen (H : Set (tateImage ρ))) :
    Module.finrank K (levelField q ρ H) = H.index := by
  have hopen : IsOpen ((H.comap (galToTateImage q ρ) : Subgroup Gal(Kb/K)) : Set Gal(Kb/K)) :=
    hH.preimage (continuous_galToTateImage q ρ hq hρ)
  have hclosed := Subgroup.isClosed_of_isOpen _ hopen
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, levelField,
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, hclosed⟩,
    Subgroup.index_comap_of_surjective _ (galToTateImage_surjective q ρ hq')]

/-- **The index of `p^n T ⋊ H` in `Γ`** (draft §5, eq:index, splitglobal.tex l.308–310):
`[Γ : p^n T ⋊ H] = [T : p^n T] · [L : K]` for an open subgroup `H` of `G` with fixed field
`L` (`levelField`). -/
theorem index_gamma_affineLevel [TopologicalSpace G] [IsGalois K Kb] (hq : Continuous q)
    (hq' : Function.Surjective q) (hρ : Continuous ρ) (p n : ℕ) (H : Subgroup (tateImage ρ))
    (hH : IsOpen (H : Set (tateImage ρ))) :
    (affineLevel (tateImageAction ρ) (p ^ n) H).index =
      (powMonoidHom (p ^ n) : TopologicalAbelianization D →* _).range.index *
        Module.finrank K (levelField q ρ H) := by
  rw [index_affineLevel, finrank_levelField q ρ hq hq' hρ H hH]

end Field

section Rank

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- **`rank T = 2g`, as an index** (draft §5, splitglobal.tex l.308–310, with l.11–12 and
l.41–43): for the curve `X` with function field `F/K` of genus `g` and `T = Δ^{ab}`, the
abelianization of the maximal pro-`p` quotient of the geometric fundamental group, the subgroup
of `p^n`-th powers has index `p^{2gn}`. Indeed `Δ^{ab} ≅ T_p J_X` (#623), and
`T_p J_X / p^n = J_X[p^n]` has `p^{2gn}` points (`Standard.card_tateModuleLevel_eq`, #627). -/
theorem index_powRange_geomTate [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ)
    [Fact p.Prime] (n : ℕ) :
    (powMonoidHom (p ^ n) : GeomTate K F p →* GeomTate K F p).range.index =
      p ^ (2 * genus K F * n) := by
  sorry

variable {K F} {Kb : Type*} [Field Kb] [Algebra K Kb]
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **The index formula** (draft §5, eq:index, splitglobal.tex l.305–310):
`d_j = [Γ : P_j] = p^{2gn} [L_j : K]`. Here `Γ = T ⋊ G` is `ArithGamma K F p ρ` for an outer
action `ρ` of a quotient `q : G_K → G'` (for instance `G_{K,S}`) on `Δ`, `P_j = p^n T ⋊ H^{p^j}`
is `affineLevel (tateImageAction ρ) (p ^ n) H` for the open subgroup `H = H^{p^j}` of
`G = im(G_K → Aut T)`, and `L_j` is `levelField q ρ H`. -/
theorem metro_index [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ) [Fact p.Prime]
    [IsGalois K Kb] (q : Gal(Kb/K) →* G) (hq : Continuous q) (hq' : Function.Surjective q)
    (ρ : G →* ContinuousOut (GeomProP K F p)) (hρ : Continuous ρ) (n : ℕ)
    (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ))) :
    (affineLevel (tateImageAction ρ) (p ^ n) H).index =
      p ^ (2 * genus K F * n) * Module.finrank K (levelField q ρ H) := by
  rw [index_gamma_affineLevel q ρ hq hq' hρ p n H hH]
  exact congrArg (· * _) (index_powRange_geomTate K F hF p n)

end Rank

end SectionConjecture.PartI
