import SectionConjecture.PartI.LocalInflationLevels
import SectionConjecture.PartI.LevelPoitouTate
import SectionConjecture.PartI.LocalGradedPieces
import SectionConjecture.PartI.LocalLevelEdge
import SectionConjecture.PartI.LocalPairing
import SectionConjecture.PartI.MetroClassesLim
import SectionConjecture.PartI.MetroIndex
import SectionConjecture.PartI.PermutationLevels
import SectionConjecture.PartI.RatPermSpec
import SectionConjecture.PartI.SplitFactor
import SectionConjecture.Standard.CohomologyRationalization
import SectionConjecture.Standard.HochschildSerreCupRational
import SectionConjecture.PartI.ActionContinuity
import SectionConjecture.Standard.OrbitShapiroRestriction
import SectionConjecture.PartI.LocalPermFinite
import SectionConjecture.PartI.LevelOrthogonal

/-!
# The local group of P3: dimension and the bottom filtration step

Inputs for `localH2_finrank_eq` and `exists_global_of_orthogonal` (`GlobalImage.lean`, draft §5,
splitglobal.tex l.331–376). Here `Π_v` is the local group of `LocalPairing.lean` at a finite
extension `k` of `ℚ_p`, `P ≤ Γ` is open of finite index, and the coefficients are `ℚ_p[Γ/P](1)`.

## Dimension (`localH2_finrank_eq`)

* `finrank_H2_ratPermRep_eq_finsum`: Shapiro's lemma. The dimension of
  `H²(Q, ℚ_p[Γ/P](1))` is the sum over the orbits of `Q` on `Γ/P` of the dimensions of
  `H²(Q_x, ℚ_p(1))` on the stabilizers.
* `finrank_H2_ratTwist_of_isOpen`: on an open subgroup `U` of `Π_v`, with image `G_L`
  in `G_k`, `H²(U, ℚ_p(1))` has dimension `2 + 2 g_U [L : ℚ_p]`, where
  `g_U = 1 + (g − 1)[Δ : Δ ∩ U]` (Hochschild–Serre and the local Euler characteristic).
* `finrank_range_resGeom_eq_finsum`: Shapiro's lemma for restriction to `Δ`. Its rank is the
  sum over the orbits of `Π_v` on `Γ/P` of the ranks of restriction on the stabilizers
  (`OrbitShapiro.finrank_range_map_eq_sum`).
* `finrank_range_resGeom_eq_card`: the image of restriction to `Δ` has one dimension for each
  orbit of `Π_v` on `Γ/P` (the top graded pieces), since on each stabilizer it is a line
  (`finrank_range_resGeomTwist`).
* `index_comap_incl_stabilizer`, `finsum_index_map_proj_stabilizer`: for `P = T^{p^n} ⋊ H`, each
  stabilizer meets `Δ` in a subgroup of index `p^{2gn}`, and the degrees `[L_w : k]` of the
  orbits add up to `[G : H]`.

## The bottom filtration step (`exists_global_of_orthogonal`)

* `inflH2`: inflation `H²(G_k, ℚ_p[Γ/PT](1)) → H²(Π_v, ℚ_p[Γ/P](1))`, where
  `ℚ_p[Γ/PT](1)` (`ratPermRepBase`) is the module of `Δ`-invariants. Its image is the bottom step
  `F²` of the Hochschild–Serre filtration.
* `cup_inflH2_eq_zero`: `F²` is orthogonal to the kernel `F¹` of restriction to `Δ`.
* `exists_sub_eq_inflH2`: a class of `F¹` orthogonal to the global image agrees with the
  localization of a global class modulo `F²` (Poitou–Tate on the middle piece). It reduces to
  classes that come from integral ones (`exists_spec_sub_eq_inflH2`), by
  `Standard.exists_pow_smul_eq_cohomologySpecialization`, and these to two steps:
  * `exists_sub_intInflH2_eq_pow_smul_of_orthogonal`: Poitou–Tate at the finite levels `ℤ/p^m`.
    Some `p^a Y − loc X` agrees with an integral inflated class (`intInflH2`) modulo `p^m`, for
    every `m`. It follows from three steps, stated with the local edge classes
    `localLevelEdgeMod` of `LocalLevelEdge.lean` and the dot product at level `m`
    (`levelDotPairing`, `SplitFactor.lean`):
    * `exists_pow_smul_levelDot_cup_eq_zero_of_orthogonal` (`sorry`): a power of `p` that does
      not depend on `m` makes the reductions of `Y` orthogonal to the localizations of all
      classes of geometric degree zero at level `m`.
    * `exists_localLevelEdgeMod_sub_eq_zero_of_forall_levelDot_cup_eq_zero`: Poitou–Tate for
      the finite modules `H¹(Δ, ℤ/p^m[Γ/P](1))`. Then `Y − loc X` has zero edge classes at every
      level, for an integral global `X`. Proved in `LevelPoitouTate.lean` from Poitou–Tate at
      each level (`exists_localizeLevelEdge_eq_edge_of_forall_levelDot_cup_eq_zero`, `sorry`)
      and compactness (`exists_localizeLevelEdge_levelEdgeMod_eq`).
    * `exists_sub_intInflH2_eq_pow_smul_of_localLevelEdgeMod_eq_zero`: a class with
      zero edge class at level `m` is integrally inflated modulo `p^m`.
  * `exists_inflH2_eq_of_forall_sub_intInflH2_eq_pow_smul`: a class that is integrally inflated
    modulo every `p^m` is rationally inflated, since `H²(Π_v, ℤ_p[Γ/P](1))` is finitely generated
    (`finite_continuousCohomology_localTwistPermRep`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

open scoped Semidirect

section Index

/-- For `N` normal, `[U ⊔ N : U] = [N : U ⊓ N]`. -/
theorem Subgroup.relIndex_sup_of_normal {A : Type*} [Group A] (U N : Subgroup A) [hN : N.Normal] :
    U.relIndex (U ⊔ N) = U.relIndex N := by
  unfold Subgroup.relIndex Subgroup.index
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.map' (fun n : N ↦
    (⟨n, Subgroup.mem_sup_right n.2⟩ : ↥(U ⊔ N))) fun a b h ↦ ?_) ⟨?_, ?_⟩
  · rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [Subgroup.mem_subgroupOf] using h
  · rintro ⟨a⟩ ⟨b⟩ h
    have h' := Quotient.exact' h
    refine Quotient.sound' ?_
    rw [QuotientGroup.leftRel_apply] at h' ⊢
    simpa [Subgroup.mem_subgroupOf] using h'
  · rintro ⟨x⟩
    have hx : (x : A) ∈ ((U ⊔ N : Subgroup A) : Set A) := x.2
    rw [Subgroup.mul_normal] at hx
    obtain ⟨u, hu, n, hn, hun⟩ := hx
    refine ⟨Quotient.mk'' ⟨u * n * u⁻¹, hN.conj_mem n hn u⟩, Quotient.sound' ?_⟩
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← hun]
    simpa [mul_assoc] using U.inv_mem hu

/-- For a surjection `f`, `[A : U] = [B : f(U)] [ker f : U ∩ ker f]`. -/
theorem Subgroup.index_eq_index_map_mul_relIndex_ker {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (U : Subgroup A) :
    U.index = (U.map f).index * U.relIndex f.ker := by
  rw [Subgroup.index_map, MonoidHom.range_eq_top.mpr hf, Subgroup.index_top, mul_one,
    ← Subgroup.relIndex_sup_of_normal, mul_comm, Subgroup.relIndex_mul_index le_sup_left]

end Index

section Shapiro

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **Shapiro's lemma for the dimension of `H²(Q, ℚ_p[Γ/P](1))`** (draft §5, splitglobal.tex
l.320–324: "By Shapiro the rational cohomology in degree two is computed over `L_j` […] Locally
it is the corresponding sum over all `w ∣ v`"). Let `Q` be a profinite group with a homomorphism
`w : Q → Π` such that the stabilizers `Q_x` of the action of `Q` on `Γ/P` are open, the
character `χ` is continuous on `Q`, and `H²(U, ℚ_p(χ))` is finite dimensional for every open
subgroup `U` of `Q`. Then `dim H²(Q, ℚ_p[Γ/P](χ))` is the sum over the orbits of `Q` on `Γ/P` of
`dim H²(Q_x, ℚ_p(χ))`, for any representative `x` of the orbit. The orbits are finite in number,
so the `finsum` is an honest sum.

Proof: `ℚ_p[Γ/P](χ)` is the direct sum over the orbits `Q x` of `ℚ_p[Q/Q_x](χ)`, which is induced
from `ℚ_p(χ)` on the open subgroup `Q_x`. By Shapiro's lemma (J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Prop. 1.6.4),
`H²(Q, ℚ_p[Q/Q_x](χ)) ≅ H²(Q_x, ℚ_p(χ))`. This is the dimension count of the decomposition in
`dotPairing_res_perfect_of_forall_isOpen` (#1107). -/
theorem finrank_H2_ratPermRep_eq_finsum (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)]
    {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    [T2Space Q] [TotallyDisconnectedSpace Q] (w : Q →* OuterPullback ρ)
    (hχw : Continuous fun q ↦ ((ratChar p χ (OuterPullback.proj ρ (w q)) : ℚ_[p]ˣ) : ℚ_[p]))
    (hw : ∀ x : Gamma ρ ⧸ P,
      IsOpen (((MulAction.stabilizer (Gamma ρ) x).comap ((AbelianSplitting.toGammaHom ρ s).comp
        w) : Subgroup Q) : Set Q))
    (hfin : ∀ U : Subgroup Q, IsOpen (U : Set Q) →
      FiniteDimensional ℚ_[p]
        (continuousCohomology 2 (TopRep.res (w.comp U.subtype) (ratTwistRep p χ 1)))) :
    Module.finrank ℚ_[p] (continuousCohomology 2 (TopRep.res w (ratPermRep p s χ P))) =
      ∑ᶠ O : MulAction.orbitRel.Quotient ((AbelianSplitting.toGammaHom ρ s).comp w).range
          (Gamma ρ ⧸ P),
        Module.finrank ℚ_[p] (continuousCohomology 2 (TopRep.res
          (w.comp ((MulAction.stabilizer (Gamma ρ) (Quotient.out O)).comap
            ((AbelianSplitting.toGammaHom ρ s).comp w)).subtype) (ratTwistRep p χ 1))) := by
  classical
  let I := Gamma ρ ⧸ P
  let g := (AbelianSplitting.toGammaHom ρ s).comp w
  let _ : MulAction Q I := MulAction.compHom I g
  let X := TopRep.res w (ratTwistRep p χ 1)
  let Y := TopRep.res w (ratPermRep p s χ P)
  let d : OrbitShapiro.Coordinates Q I X Y :=
    { e := ContinuousLinearEquiv.refl ℚ_[p] (I → ℚ_[p])
      comm := fun q i y ↦ by
        change ((ratChar p χ (OuterPullback.proj ρ (w q)) : ℚ_[p]ˣ) : ℚ_[p]) •
          (y ((g q)⁻¹ • (g q • i))) =
            (((ratChar p χ ^ 1) (OuterPullback.proj ρ (w q)) : ℚ_[p]ˣ) : ℚ_[p]) • (y i)
        rw [inv_smul_smul, pow_one] }
  -- The orbits of `Q` on `Γ/P` are those of the image of `Q` in `Γ`.
  have horbit (i j : I) : i ∈ MulAction.orbit Q j ↔ i ∈ MulAction.orbit g.range j :=
    ⟨fun ⟨q, hq⟩ ↦ ⟨⟨g q, q, rfl⟩, hq⟩, fun ⟨⟨_, q, rfl⟩, hq⟩ ↦ ⟨q, hq⟩⟩
  let _ : Fintype (MulAction.orbitRel.Quotient g.range I) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine OrbitShapiro.finrank_eq_sum d (fun O ↦ Quotient.out O) hw (fun i ↦ ?_)
    (fun O O' h ↦ ?_) 2 (fun O ↦ hfin _ (hw _))
  · refine ⟨Quotient.mk _ i, (horbit _ _).mpr ?_⟩
    exact MulAction.mem_orbit_symm.mp (Quotient.mk_out (s := MulAction.orbitRel g.range I) i)
  · rw [← Quotient.out_eq O, ← Quotient.out_eq O']
    exact Quotient.sound ((horbit _ _).mp h)

end Shapiro

section Local

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (π : GK K F →* G)
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- **The dimension of `H²(U, ℚ_p(1))` on an open subgroup of `Π_v`** (draft §5,
splitglobal.tex l.337–346 and l.372–374). Let `F/K` be the function field of a curve of genus
`g ≥ 2`, `k` a finite extension of `ℚ_p` over `K`, and `U` an open subgroup of the local group
`Π_v`, with image `G_L` in `G_k` for a finite extension `L` of `k`. Then
`dim H²(U, ℚ_p(1)) = 2 + 2 g_U [L : ℚ_p]`, where `g_U = 1 + (g − 1)[Δ : Δ ∩ U]` and
`[L : ℚ_p] = [G_k : G_L][k : ℚ_p]`.

`Δ ∩ U` is open of index `d` in the pro-`p` surface group `Δ`, so it is a pro-`p` surface group
of genus `g_U = 1 + (g − 1)d`: the geometric pro-`p` fundamental group of a curve `C` over `L`,
with Jacobian `J`. Its cohomology with `ℚ_p(1)` is `ℚ_p(1)`, `V_p J` and `ℚ_p` in degrees
`0, 1, 2`. Hochschild–Serre along `U → G_L` has the graded pieces `H²(L, ℚ_p(1)) ≅ ℚ_p`,
`H¹(L, V_p J)` and `H⁰(L, ℚ_p) = ℚ_p`: no differential is nonzero, since `H⁰(L, V_p J) = 0`
(local torsion is finite), `H²(L, V_p J) = 0` (by duality) and `cd_p G_L = 2`. By the local
Euler characteristic formula (J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number
Fields*, 2nd ed., Theorem 7.3.1; `Standard.card_continuousCohomology_one_padic`, #609),
`dim H¹(L, V_p J) = 2 g_U [L : ℚ_p]`. For `g = 1` the statement fails: `Δ` is abelian and its
image in `Π_v` is trivial. Needs further decomposition. -/
theorem finrank_H2_ratTwist_of_isOpen (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
    (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
    Module.finrank ℚ_[p] (continuousCohomology 2
        (TopRep.res ((localToGlobal (ρ := ρ) p π k ι).comp U.subtype) (ratTwistRep p χ 1))) =
      2 + 2 * ((1 + (genus K F - 1) * (U.comap (OuterPullback.incl _)).index) *
        (U.map (OuterPullback.proj _)).index * Module.finrank ℚ_[p] k) := by
  let φ := (ratChar p χ).comp (π.comp (Standard.decompHom ι).toMonoidHom)
  have hφ (σ : Field.absoluteGaloisGroup k) : (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [← hcyc]
    rfl
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have := OuterPullback.compactSpace (localOuter p π k ι (ρ := ρ)) hD
    (continuous_localOuter p π k ι hF hπ)
  -- `finrank_range_resGeomTwist` assumes `ρ` continuous; the topology on `G` does not enter
  -- `Π_v`, so take it discrete.
  have ha : Module.finrank ℚ_[p] (LinearMap.range (resGeomTwist p π k ι φ U)) = 1 := by
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    exact finrank_range_resGeomTwist p π k ι φ p hF hg continuous_of_discreteTopology hπ hφ U hU
  have hb2 := finrank_ker_resGeomTwist_quotient p π k ι φ hF hg hπ hφ U hU
  have hN := (Submodule.comapSubtypeEquivOfLe (range_inflTwist_le_ker p π k ι φ U)).finrank_eq.trans
    (finrank_range_inflTwist p π k ι φ hF hg hπ hφ U hU)
  have hU0 : U.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen U hU
    exact Subgroup.index_ne_zero_of_finite
  have hL0 : (U.map (OuterPullback.proj _)).index ≠ 0 := fun h ↦
    hU0 (Nat.eq_zero_of_zero_dvd
      (h ▸ Subgroup.index_map_dvd (H := U) (OuterPullback.proj_surjective _)))
  have hΔ0 : (U.comap (OuterPullback.incl _)).index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen (U.comap (OuterPullback.incl _))
      (hU.preimage (OuterPullback.continuous_incl (localOuter p π k ι (ρ := ρ))))
    exact Subgroup.index_ne_zero_of_finite
  have hk0 : Module.finrank ℚ_[p] k ≠ 0 := Module.finrank_pos.ne'
  have hmid : 0 < 2 * ((1 + (genus K F - 1) * (U.comap (OuterPullback.incl _)).index) *
      (U.map (OuterPullback.proj _)).index * Module.finrank ℚ_[p] k) :=
    Nat.pos_of_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero (by omega) hL0) hk0))
  have : FiniteDimensional ℚ_[p] (LinearMap.range (resGeomTwist p π k ι φ U)) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℚ_[p]
      ((LinearMap.range (inflTwist p π k ι φ U)).comap
        (LinearMap.ker (resGeomTwist p π k ι φ U)).subtype) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℚ_[p] (LinearMap.ker (resGeomTwist p π k ι φ U) ⧸
      ((LinearMap.range (inflTwist p π k ι φ U)).comap
        (LinearMap.ker (resGeomTwist p π k ι φ U)).subtype)) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℚ_[p] (LinearMap.ker (resGeomTwist p π k ι φ U)) :=
    Module.Finite.of_submodule_quotient
      ((LinearMap.range (inflTwist p π k ι φ U)).comap
        (LinearMap.ker (resGeomTwist p π k ι φ U)).subtype)
  have : FiniteDimensional ℚ_[p] (continuousCohomology 2 (twistOpen p π k ι φ U 1)) :=
    Module.Finite.of_exact (f := (LinearMap.ker (resGeomTwist p π k ι φ U)).subtype)
      (g := (resGeomTwist p π k ι φ U).rangeRestrict)
      (LinearMap.exact_iff.mpr (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]))
      (LinearMap.surjective_rangeRestrict _)
  have e0 : Module.finrank ℚ_[p] (continuousCohomology 2
      (TopRep.res ((localToGlobal (ρ := ρ) p π k ι).comp U.subtype) (ratTwistRep p χ 1))) =
      Module.finrank ℚ_[p] (continuousCohomology 2 (twistOpen p π k ι φ U 1)) := rfl
  have e1 := LinearMap.finrank_range_add_finrank_ker (resGeomTwist p π k ι φ U)
  have e2 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (inflTwist p π k ι φ U)).comap
        (LinearMap.ker (resGeomTwist p π k ι φ U)).subtype)
  omega

omit [IsTopologicalGroup G] [FiniteDimensional ℚ_[p] k] in
/-- `finrank_range_resGeom_eq_finsum`, without the section variables `[IsTopologicalGroup G]` and
`[FiniteDimensional ℚ_[p] k]`, which it does not use: the `unusedSectionVars` linter would
otherwise search this long proof for them in vain, which is slow. -/
private theorem finrank_range_resGeom_eq_finsum_aux (hF : IsCurveFunctionField K F)
    (hρ : Continuous ρ)
    (hπc : Continuous π)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (P : Subgroup (Gamma ρ)) (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)]
    (hfin : ∀ U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))),
      IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ)))) →
        FiniteDimensional ℚ_[p] (continuousCohomology 2
          (TopRep.res ((localToGlobal (ρ := ρ) p π k ι).comp U.subtype) (ratTwistRep p χ 1)))) :
    Module.finrank ℚ_[p] (LinearMap.range
      (ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
        (X := TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratPermRep p s χ P)) (𝟙 _)
        2).hom.toLinearMap) =
      ∑ᶠ O : MulAction.orbitRel.Quotient ((AbelianSplitting.toGammaHom ρ s).comp
          (localToGlobal (ρ := ρ) p π k ι)).range (Gamma ρ ⧸ P),
        Module.finrank ℚ_[p] (LinearMap.range (resGeomTwist p π k ι
          ((ratChar p χ).comp (π.comp (Standard.decompHom ι).toMonoidHom))
          ((MulAction.stabilizer (Gamma ρ) (Quotient.out O)).comap
            ((AbelianSplitting.toGammaHom ρ s).comp (localToGlobal (ρ := ρ) p π k ι))))) := by
  classical
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have hloc : Continuous (localOuter p π k ι (ρ := ρ)) :=
    hρ.comp (hπc.comp (Standard.decompHom ι).continuous)
  have := OuterPullback.compactSpace (localOuter p π k ι (ρ := ρ)) hD hloc
  have := OuterPullback.t2Space (localOuter p π k ι (ρ := ρ)) hD
  have := OuterPullback.totallyDisconnectedSpace (localOuter p π k ι (ρ := ρ)) hD
  have := isTopologicalGroup_gamma ρ hD
  let w := localToGlobal (ρ := ρ) p π k ι
  let g := (AbelianSplitting.toGammaHom ρ s).comp w
  have hgc : Continuous g :=
    (AbelianSplitting.continuous_toGammaHom ρ s hρ).comp
      (OuterPullback.continuous_comap _ _ (hπc.comp (Standard.decompHom ι).continuous))
  let I := Gamma ρ ⧸ P
  let _ : MulAction (OuterPullback (localOuter p π k ι (ρ := ρ))) I := MulAction.compHom I g
  let d : OrbitShapiro.Coordinates (OuterPullback (localOuter p π k ι (ρ := ρ))) I
      (TopRep.res w (ratTwistRep p χ 1)) (TopRep.res w (ratPermRep p s χ P)) :=
    { e := ContinuousLinearEquiv.refl ℚ_[p] (I → ℚ_[p])
      comm := fun q i y ↦ by
        change ((ratChar p χ (OuterPullback.proj ρ (w q)) : ℚ_[p]ˣ) : ℚ_[p]) •
          (y ((g q)⁻¹ • (g q • i))) =
            (((ratChar p χ ^ 1) (OuterPullback.proj ρ (w q)) : ℚ_[p]ˣ) : ℚ_[p]) • (y i)
        rw [inv_smul_smul, pow_one] }
  -- The orbits of `Π_v` on `Γ/P` are those of its image in `Γ`.
  have horbit (i j : I) : i ∈ MulAction.orbit (OuterPullback (localOuter p π k ι (ρ := ρ))) j ↔
      i ∈ MulAction.orbit g.range j :=
    ⟨fun ⟨q, hq⟩ ↦ ⟨⟨g q, q, rfl⟩, hq⟩, fun ⟨⟨_, q, rfl⟩, hq⟩ ↦ ⟨q, hq⟩⟩
  have hopen (x : I) : IsOpen (((MulAction.stabilizer (Gamma ρ) x).comap g :
      Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ)))) :
        Set (OuterPullback (localOuter p π k ι (ρ := ρ)))) :=
    (isOpen_stabilizer_quotient hP x).preimage hgc
  let _ : Fintype (MulAction.orbitRel.Quotient g.range I) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine OrbitShapiro.finrank_range_map_eq_sum d (OuterPullback.inclHom _)
    (fun q ↦ (OuterPullback.act _ q⁻¹ : GeomProP K F p →ₜ* GeomProP K F p)) (fun q x ↦ ?_)
    (fun O ↦ Quotient.out O) hopen (fun i ↦ ?_) (fun O O' h ↦ ?_)
    (fun O ↦ inclOpen p π k ι _) (fun _ _ ↦ rfl) 2 (fun O ↦ hfin _ (hopen _))
  · change OuterPullback.incl _ (OuterPullback.act _ q⁻¹ x) = _
    rw [← OuterPullback.mul_incl_mul_inv, inv_inv]
    rfl
  · refine ⟨Quotient.mk _ i, (horbit _ _).mpr ?_⟩
    exact MulAction.mem_orbit_symm.mp (Quotient.mk_out (s := MulAction.orbitRel g.range I) i)
  · rw [← Quotient.out_eq O, ← Quotient.out_eq O']
    exact Quotient.sound ((horbit _ _).mp h)

/-- **Restriction to `Δ`, orbit by orbit** (draft §5, splitglobal.tex l.320–324 and l.338–346,
"By Shapiro … Locally it is the corresponding sum over all `w ∣ v`"). Let `P ≤ Γ` be open of
finite index, and suppose that `H²(U, ℚ_p(1))` is finite dimensional for every open subgroup `U`
of `Π_v`. Then the rank of restriction `H²(Π_v, ℚ_p[Γ/P](1)) → H²(Δ, ℚ_p[Γ/P](1))` is the sum,
over the orbits `O` of `Π_v` on `Γ/P`, of the rank of restriction
`H²(U_O, ℚ_p(1)) → H²(Δ ∩ U_O, ℚ_p(1))` (`resGeomTwist`) on the stabilizer `U_O` of a point
`x ∈ O`.

`ℚ_p[Γ/P](1)` is the direct sum over the orbits `O` of `ℚ_p[O](1)`, compatibly with restriction
to `Δ`, and the image of a direct sum of maps is the direct sum of their images. On one orbit,
Shapiro's lemma for `Π_v` identifies `H²(Π_v, ℚ_p[O](1))` with `H²(U_O, ℚ_p(1))` (restriction to
`U_O`, then evaluation at `x`). `Δ` is normal in `Π_v`, so the orbits of `Δ` on `O` are the
`Δ q x` for `q ∈ Π_v`, with stabilizers `Δ ∩ q U_O q⁻¹`, and Shapiro's lemma for `Δ` identifies
`H²(Δ, ℚ_p[O](1))` with the sum over these orbits of `H²(Δ ∩ q U_O q⁻¹, ℚ_p(1))`. Under these
identifications the component of restriction at the orbit of `q x` is restriction
`H²(U_O, ℚ_p(1)) → H²(Δ ∩ U_O, ℚ_p(1))` followed by conjugation by `q`, an isomorphism (evaluation
at `q x` is restriction to `q U_O q⁻¹` and evaluation at `q x`, and the two Shapiro maps at `x`
and at `q x` differ by conjugation by `q`). So the image on `O` has the dimension of the image of
restriction on `U_O`. J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*,
2nd ed., Prop. 1.6.4 (Shapiro's lemma); the decomposition into orbits is that of
`finrank_H2_ratPermRep_eq_finsum`. -/
theorem finrank_range_resGeom_eq_finsum (hF : IsCurveFunctionField K F) (hρ : Continuous ρ)
    (hπc : Continuous π)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (P : Subgroup (Gamma ρ)) (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)]
    (hfin : ∀ U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))),
      IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ)))) →
        FiniteDimensional ℚ_[p] (continuousCohomology 2
          (TopRep.res ((localToGlobal (ρ := ρ) p π k ι).comp U.subtype) (ratTwistRep p χ 1)))) :
    Module.finrank ℚ_[p] (LinearMap.range
      (ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
        (X := TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratPermRep p s χ P)) (𝟙 _)
        2).hom.toLinearMap) =
      ∑ᶠ O : MulAction.orbitRel.Quotient ((AbelianSplitting.toGammaHom ρ s).comp
          (localToGlobal (ρ := ρ) p π k ι)).range (Gamma ρ ⧸ P),
        Module.finrank ℚ_[p] (LinearMap.range (resGeomTwist p π k ι
          ((ratChar p χ).comp (π.comp (Standard.decompHom ι).toMonoidHom))
          ((MulAction.stabilizer (Gamma ρ) (Quotient.out O)).comap
            ((AbelianSplitting.toGammaHom ρ s).comp (localToGlobal (ρ := ρ) p π k ι))))) :=
  finrank_range_resGeom_eq_finsum_aux p s χ π k ι hF hρ hπc hcyc P hP hfin

/-- **The top graded pieces: the image of restriction to `Δ`** (draft §5, splitglobal.tex
l.338–346, "in each summand the two outside graded pieces are one-dimensional"). Let `P ≤ Γ` be
open of finite index. The image of restriction
`H²(Π_v, ℚ_p[Γ/P](1)) → H²(Δ, ℚ_p[Γ/P](1))` has dimension the number of orbits of `Π_v` on
`Γ/P`, that is the number of places `w ∣ v` of the field cut out by `P`.

By Shapiro's lemma for `Π_v` and for `Δ`, the target is the sum over the orbits `O` of the sums
over the `Δ`-orbits in `O` of `H²(Δ_x, ℚ_p(1)) ≅ ℚ_p` (the trace of the open pro-`p` surface group
`Δ_x`). The image lies in the invariants of `Π_v`, which permutes the `Δ`-orbits in `O`
transitively and acts trivially on these lines, so it lies in a space of dimension the number of
orbits. It is all of it: in Hochschild–Serre for the stabilizer `U` of a point the edge map
`H²(U, ℚ_p(1)) → H⁰(L, H²(Δ ∩ U, ℚ_p(1))) = ℚ_p` is onto, since `H²(L, V_p J) = 0` and
`cd_p G_L = 2` (J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Theorem 2.4.1 and Theorem 7.2.6).

Proof: the rank is the sum over the orbits of the ranks of restriction on the stabilizers
(`finrank_range_resGeom_eq_finsum`, with `finiteDimensional_H2_twistOpen`), and each of these is
one (`finrank_range_resGeomTwist`). -/
theorem finrank_range_resGeom_eq_card (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπc : Continuous π) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (P : Subgroup (Gamma ρ)) (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)] :
    Module.finrank ℚ_[p] (LinearMap.range
      (ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
        (X := TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratPermRep p s χ P)) (𝟙 _)
        2).hom.toLinearMap) =
      Nat.card (MulAction.orbitRel.Quotient
        ((AbelianSplitting.toGammaHom ρ s).comp (localToGlobal (ρ := ρ) p π k ι)).range
        (Gamma ρ ⧸ P)) := by
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have := isTopologicalGroup_gamma ρ hD
  have hφc : Continuous ((AbelianSplitting.toGammaHom ρ s).comp
      (localToGlobal (ρ := ρ) p π k ι)) :=
    (AbelianSplitting.continuous_toGammaHom ρ s hρ).comp
      (OuterPullback.continuous_comap _ _ (hπc.comp (Standard.decompHom ι).continuous))
  let φ := (ratChar p χ).comp (π.comp (Standard.decompHom ι).toMonoidHom)
  have hφ (σ : Field.absoluteGaloisGroup k) : (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [← hcyc]
    rfl
  -- Before the long terms below: the `unusedSectionVars` linter, which looks for
  -- `[IsTopologicalGroup G]` and `[FiniteDimensional ℚ_[p] k]` in this proof, finds them here.
  have hfin := finiteDimensional_H2_twistOpen p π k ι φ p hF hg hρ hπ hφ
  rw [finrank_range_resGeom_eq_finsum p s χ π k ι hF hρ hπc hcyc P hP
    (fun U hU ↦ hfin U hU)]
  rw [finsum_congr fun O ↦ finrank_range_resGeomTwist p π k ι φ p hF hg hρ hπ hφ _
    ((isOpen_stabilizer_quotient hP (Quotient.out O)).preimage hφc)]
  have : Finite (MulAction.orbitRel.Quotient ((AbelianSplitting.toGammaHom ρ s).comp
      (localToGlobal (ρ := ρ) p π k ι)).range (Gamma ρ ⧸ P)) := Quotient.finite _
  let _ : Fintype (MulAction.orbitRel.Quotient ((AbelianSplitting.toGammaHom ρ s).comp
      (localToGlobal (ρ := ρ) p π k ι)).range (Gamma ρ ⧸ P)) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

omit [CharZero F] [IsTopologicalGroup G] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] in
/-- **The geometric part of a stabilizer** (draft §5, splitglobal.tex l.308–314). For
`P = T^{p^n} ⋊ H`, the stabilizer in `Π_v` of a point of `Γ/P` meets `Δ` in a subgroup of index
`p^{2gn}`: `Δ` acts on `Γ/P = T_n × G/H` through translation by `T` on the first factor
(`affineLevelQuotientEquiv_smul`), and `[T : T^{p^n}] = p^{2gn}` (`index_powRange_geomTate`). -/
theorem index_comap_incl_stabilizer (hF : IsCurveFunctionField K F) (n : ℕ)
    (H : Subgroup (tateImage ρ)) (x : Gamma ρ ⧸ affineLevel (tateImageAction ρ) (p ^ n) H) :
    (((MulAction.stabilizer (Gamma ρ) x).comap ((AbelianSplitting.toGammaHom ρ s).comp
      (localToGlobal (ρ := ρ) p π k ι))).comap (OuterPullback.incl _)).index =
        p ^ (2 * genus K F * n) := by
  have hc : ((AbelianSplitting.toGammaHom ρ s).comp (localToGlobal (ρ := ρ) p π k ι)).comp
      (OuterPullback.incl (localOuter p π k ι (ρ := ρ))) =
        (SemidirectProduct.inl : GeomTate K F p →* Gamma ρ).comp (QuotientGroup.mk' _) := by
    refine MonoidHom.ext fun d ↦ ?_
    simp only [MonoidHom.comp_apply, AbelianSplitting.toGammaHom, OuterPullback.comap_incl,
      AbelianSplitting.toHom_incl, toGamma, QuotientGroup.mk'_apply]
    exact (SemidirectProduct.map_inl _ _ _ _).trans rfl
  rw [Subgroup.comap_comap, hc, ← Subgroup.comap_comap,
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have hs : (MulAction.stabilizer (Gamma ρ) x).comap
      (SemidirectProduct.inl : GeomTate K F p →* Gamma ρ) =
        (powMonoidHom (p ^ n) : GeomTate K F p →* GeomTate K F p).range := by
    induction x using QuotientGroup.induction_on with
    | H γ =>
      ext t
      rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff,
        ← (affineLevelQuotientEquiv (tateImageAction ρ) (p ^ n) H).injective.eq_iff,
        affineLevelQuotientEquiv_smul, affineLevelQuotientEquiv_mk]
      simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one,
        MulAut.one_apply, one_mul, Prod.mk.injEq, and_true, QuotientGroup.eq]
      rw [mul_comm t, mul_inv_rev, inv_mul_cancel_right, Subgroup.inv_mem_iff]
  rw [hs, index_powRange_geomTate K F hF p n]

omit [CharZero F] [IsTopologicalGroup G] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] in
/-- **The degrees of the places over `v` add up to `[G : H]`** (draft §5, splitglobal.tex
l.320–324). For `P = T^{p^n} ⋊ H`, the indices `[G_k : G_{L_w}]` of the images in `G_k` of the
stabilizers of the orbits of `Π_v` on `Γ/P` add up to `[G : H]`. Each orbit has
`[Π_v : U] = [G_k : G_{L_w}] [Δ : Δ ∩ U] = [G_k : G_{L_w}] p^{2gn}` points
(`index_comap_incl_stabilizer`), and there are `[Γ : P] = p^{2gn} [G : H]` points in all. -/
theorem finsum_index_map_proj_stabilizer (hF : IsCurveFunctionField K F) (n : ℕ)
    (H : Subgroup (tateImage ρ)) [Finite (Gamma ρ ⧸ affineLevel (tateImageAction ρ) (p ^ n) H)] :
    ∑ᶠ O : MulAction.orbitRel.Quotient ((AbelianSplitting.toGammaHom ρ s).comp
        (localToGlobal (ρ := ρ) p π k ι)).range
          (Gamma ρ ⧸ affineLevel (tateImageAction ρ) (p ^ n) H),
      (((MulAction.stabilizer (Gamma ρ) (Quotient.out O)).comap
        ((AbelianSplitting.toGammaHom ρ s).comp (localToGlobal (ρ := ρ) p π k ι))).map
          (OuterPullback.proj _)).index = H.index := by
  set φ := (AbelianSplitting.toGammaHom ρ s).comp (localToGlobal (ρ := ρ) p π k ι)
  set X := Gamma ρ ⧸ affineLevel (tateImageAction ρ) (p ^ n) H
  have hpos : 0 < p ^ (2 * genus K F * n) := pow_pos (Fact.out : p.Prime).pos _
  have hU (x : X) : ((MulAction.stabilizer (Gamma ρ) x).comap φ).index =
      (((MulAction.stabilizer (Gamma ρ) x).comap φ).map (OuterPullback.proj _)).index *
        p ^ (2 * genus K F * n) := by
    rw [Subgroup.index_eq_index_map_mul_relIndex_ker _ (OuterPullback.proj_surjective _),
      OuterPullback.ker_proj, ← Subgroup.index_comap,
      index_comap_incl_stabilizer p s π k ι hF n H x]
  have horb (x : X) : ((MulAction.stabilizer (Gamma ρ) x).comap φ).index =
      Nat.card (MulAction.orbit φ.range x) := by
    have : (MulAction.stabilizer (Gamma ρ) x).comap φ =
        (MulAction.stabilizer φ.range x).comap φ.rangeRestrict := Subgroup.ext fun g ↦ Iff.rfl
    rw [this, Subgroup.index_comap_of_surjective _ φ.rangeRestrict_surjective,
      MulAction.index_stabilizer, Nat.card_coe_set_eq]
  have hcard : Nat.card X = p ^ (2 * genus K F * n) * H.index := by
    rw [← Subgroup.index_eq_card, index_affineLevel, index_powRange_geomTate K F hF p n]
  have : Finite (MulAction.orbitRel.Quotient φ.range X) := Quotient.finite _
  let _ : Fintype (MulAction.orbitRel.Quotient φ.range X) := Fintype.ofFinite _
  have hsum : Nat.card X = ∑ O : MulAction.orbitRel.Quotient φ.range X,
      Nat.card (MulAction.orbit φ.range (Quotient.out O)) := by
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits φ.range X), Nat.card_sigma]
  rw [finsum_eq_sum_of_fintype]
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [Finset.sum_mul, mul_comm H.index, ← hcard, hsum]
  exact Finset.sum_congr rfl fun O _ ↦ by rw [← hU, horb]

/-- `Π_v → Π` as a continuous homomorphism, for continuous `π` (`localToGlobalHom` in
`GlobalImage.lean` is the case `G = G_{K,S}`). -/
def localToGlobalCont (hπc : Continuous π) :
    OuterPullback (localOuter p π k ι (ρ := ρ)) →ₜ* OuterPullback ρ where
  toMonoidHom := localToGlobal (ρ := ρ) p π k ι
  continuous_toFun := OuterPullback.continuous_comap _ _
    (hπc.comp (Standard.decompHom ι).continuous)

/-- The projection `Π_v → G_k` as a continuous homomorphism. -/
def localProjHom :
    OuterPullback (localOuter p π k ι (ρ := ρ)) →ₜ* Field.absoluteGaloisGroup k :=
  ⟨OuterPullback.proj _, OuterPullback.continuous_proj _⟩

/-- **The dimension of the local group** (`localH2_finrank_eq` in `GlobalImage.lean`, draft §5,
splitglobal.tex l.331–351 and l.374–376), for any continuous `π`. By Shapiro
(`finrank_H2_ratPermRep_eq_finsum`), `dim H²(Π_v, ℚ_p[Γ/P](1))` is the sum over the orbits `w ∣ v`
of `2 + 2 g_n [L_w : ℚ_p]` (`finrank_H2_ratTwist_of_isOpen`, `index_comap_incl_stabilizer`). The
degrees add up to `[G : H]` (`finsum_index_map_proj_stabilizer`), and the orbits are counted by
the rank of restriction to `Δ` (`finrank_range_resGeom_eq_card`). -/
theorem finrank_localH2_eq (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hχ : Continuous χ) (hπc : Continuous π)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (n : ℕ) (H : Subgroup (tateImage ρ))
    (hP : IsOpen (affineLevel (tateImageAction ρ) (p ^ n) H : Set (Gamma ρ)))
    [Finite (Gamma ρ ⧸ affineLevel (tateImageAction ρ) (p ^ n) H)] :
    Module.finrank ℚ_[p] (continuousCohomology 2 (TopRep.res (localToGlobal (ρ := ρ) p π k ι)
        (ratPermRep p s χ (affineLevel (tateImageAction ρ) (p ^ n) H)))) =
      2 * ((1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index * Module.finrank ℚ_[p] k) +
        2 * Module.finrank ℚ_[p] (LinearMap.range
          (ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
            (X := TopRep.res (localToGlobal (ρ := ρ) p π k ι)
              (ratPermRep p s χ (affineLevel (tateImageAction ρ) (p ^ n) H))) (𝟙 _)
            2).hom.toLinearMap) := by
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have hloc : Continuous (localOuter p π k ι (ρ := ρ)) :=
    hρ.comp (hπc.comp (Standard.decompHom ι).continuous)
  have := OuterPullback.compactSpace (localOuter p π k ι (ρ := ρ)) hD hloc
  have := OuterPullback.t2Space (localOuter p π k ι (ρ := ρ)) hD
  have := OuterPullback.totallyDisconnectedSpace (localOuter p π k ι (ρ := ρ)) hD
  have := isTopologicalGroup_gamma ρ hD
  have hwc : Continuous (localToGlobal (ρ := ρ) p π k ι) :=
    (localToGlobalCont p π k ι hπc).continuous
  have hφ : Continuous ((AbelianSplitting.toGammaHom ρ s).comp (localToGlobal (ρ := ρ) p π k ι)) :=
    (AbelianSplitting.continuous_toGammaHom ρ s hρ).comp hwc
  have hw (x : Gamma ρ ⧸ affineLevel (tateImageAction ρ) (p ^ n) H) :
      IsOpen (((MulAction.stabilizer (Gamma ρ) x).comap ((AbelianSplitting.toGammaHom ρ s).comp
        (localToGlobal (ρ := ρ) p π k ι)) : Subgroup _) :
          Set (OuterPullback (localOuter p π k ι (ρ := ρ)))) :=
    (isOpen_stabilizer_quotient hP x).preimage hφ
  have hχw : Continuous fun q ↦
      ((ratChar p χ (OuterPullback.proj ρ (localToGlobal (ρ := ρ) p π k ι q)) : ℚ_[p]ˣ) :
        ℚ_[p]) := by
    have h1 : Continuous fun q ↦
        ((χ (OuterPullback.proj ρ (localToGlobal (ρ := ρ) p π k ι q)) : ℤ_[p]ˣ) : ℤ_[p]) :=
      Units.continuous_val.comp (hχ.comp ((OuterPullback.continuous_proj ρ).comp hwc))
    exact continuous_subtype_val.comp h1
  have hC := finrank_H2_ratTwist_of_isOpen p χ π k ι hF hg hπ hcyc
  have hfin (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
      (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
      FiniteDimensional ℚ_[p] (continuousCohomology 2
        (TopRep.res ((localToGlobal (ρ := ρ) p π k ι).comp U.subtype) (ratTwistRep p χ 1))) :=
    Module.finite_of_finrank_pos (by rw [hC U hU]; omega)
  rw [finrank_H2_ratPermRep_eq_finsum p s χ _ _ hχw hw hfin,
    finrank_range_resGeom_eq_card p s χ π k ι hF hg hρ hπc hπ hcyc _ hP]
  have hO (O : MulAction.orbitRel.Quotient ((AbelianSplitting.toGammaHom ρ s).comp
      (localToGlobal (ρ := ρ) p π k ι)).range
        (Gamma ρ ⧸ affineLevel (tateImageAction ρ) (p ^ n) H)) :
      Module.finrank ℚ_[p] (continuousCohomology 2 (TopRep.res
        ((localToGlobal (ρ := ρ) p π k ι).comp ((MulAction.stabilizer (Gamma ρ)
          (Quotient.out O)).comap ((AbelianSplitting.toGammaHom ρ s).comp
            (localToGlobal (ρ := ρ) p π k ι))).subtype) (ratTwistRep p χ 1))) =
        2 + 2 * (1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * Module.finrank ℚ_[p] k *
          (((MulAction.stabilizer (Gamma ρ) (Quotient.out O)).comap
            ((AbelianSplitting.toGammaHom ρ s).comp (localToGlobal (ρ := ρ) p π k ι))).map
              (OuterPullback.proj _)).index := by
    rw [hC _ (hw _), index_comap_incl_stabilizer p s π k ι hF n H]
    ring
  have hsum := finsum_index_map_proj_stabilizer p s π k ι hF n H
  have : Finite (MulAction.orbitRel.Quotient ((AbelianSplitting.toGammaHom ρ s).comp
      (localToGlobal (ρ := ρ) p π k ι)).range
        (Gamma ρ ⧸ affineLevel (tateImageAction ρ) (p ^ n) H)) := Quotient.finite _
  let _ : Fintype (MulAction.orbitRel.Quotient ((AbelianSplitting.toGammaHom ρ s).comp
      (localToGlobal (ρ := ρ) p π k ι)).range
        (Gamma ρ ⧸ affineLevel (tateImageAction ρ) (p ^ n) H)) := Fintype.ofFinite _
  rw [finsum_congr hO, finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_fintype] at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul]
  ring

end Local

section Inflation

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}

/-- `PT`, the subgroup of `Γ` generated by `P` and `T`. The functions on `Γ/PT` are the functions
on `Γ/P` invariant under `T`, which is the image of `Δ` in `Γ`. -/
def geomSup (P : Subgroup (Gamma ρ)) : Subgroup (Gamma ρ) :=
  P ⊔ (SemidirectProduct.inl : TopologicalAbelianization D →* Gamma ρ).range

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem inl_smul_geomSup (P : Subgroup (Gamma ρ)) (t : TopologicalAbelianization D)
    (x : Gamma ρ ⧸ geomSup P) : (SemidirectProduct.inl t : Gamma ρ) • x = x := by
  induction x using QuotientGroup.induction_on with
  | H γ =>
    have hn : (SemidirectProduct.inl : TopologicalAbelianization D →* Gamma ρ).range.Normal := by
      rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      infer_instance
    refine (QuotientGroup.eq.mpr ?_).symm
    refine Subgroup.mem_sup_right ?_
    have := hn.conj_mem _ ⟨t, rfl⟩ γ⁻¹
    simpa [mul_assoc] using this

omit [IsTopologicalGroup G] in
/-- The right component of `Π → Γ` is the image of `G` in `Aut T`. -/
theorem toGammaHom_right (s : AbelianSplitting ρ) (y : OuterPullback ρ) :
    (AbelianSplitting.toGammaHom ρ s y).right =
      ((outerAb D).comp ρ).rangeRestrict (OuterPullback.proj ρ y) :=
  Subtype.ext (by simp [AbelianSplitting.toGammaHom])

omit [IsTopologicalGroup G] in
theorem toGammaHom_inv_smul_geomSup (s : AbelianSplitting ρ) (P : Subgroup (Gamma ρ))
    (y : OuterPullback ρ) (x : Gamma ρ ⧸ geomSup P) :
    (AbelianSplitting.toGammaHom ρ s y)⁻¹ • x =
      (SemidirectProduct.inr (((outerAb D).comp ρ).rangeRestrict (OuterPullback.proj ρ y)) :
        Gamma ρ)⁻¹ • x := by
  calc (AbelianSplitting.toGammaHom ρ s y)⁻¹ • x
      = (SemidirectProduct.inl (AbelianSplitting.toGammaHom ρ s y).left *
          SemidirectProduct.inr (AbelianSplitting.toGammaHom ρ s y).right)⁻¹ • x := by
        rw [SemidirectProduct.inl_left_mul_inr_right]
    _ = (SemidirectProduct.inr (AbelianSplitting.toGammaHom ρ s y).right : Gamma ρ)⁻¹ • x := by
        rw [mul_inv_rev, mul_smul,
          ← map_inv (SemidirectProduct.inl : TopologicalAbelianization D →* Gamma ρ),
          inl_smul_geomSup]
    _ = _ := by rw [toGammaHom_right]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **The fibres of `Γ/P → Γ/PT` are the orbits of `T`**: two points of `Γ/P` with the same image
in `Γ/PT` differ by the action of an element of `T`. -/
theorem exists_inl_smul_eq_of_quotientMapOfLE_eq (P : Subgroup (Gamma ρ)) {y₁ y₂ : Gamma ρ ⧸ P}
    (h : Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) y₁ =
      Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) y₂) :
    ∃ t : TopologicalAbelianization D, (SemidirectProduct.inl t : Gamma ρ) • y₁ = y₂ := by
  induction y₁ using QuotientGroup.induction_on with
  | H γ₁ =>
  induction y₂ using QuotientGroup.induction_on with
  | H γ₂ =>
  have hn : (SemidirectProduct.inl : TopologicalAbelianization D →* Gamma ρ).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  rw [Subgroup.quotientMapOfLE_apply_mk, Subgroup.quotientMapOfLE_apply_mk] at h
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_right.mp (QuotientGroup.eq.mp h)
  obtain ⟨t, ht⟩ := hn.conj_mem b hb (γ₁ * a)
  refine ⟨t, ?_⟩
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, ht,
    show γ₂ = γ₁ * (a * b) by rw [hab, mul_inv_cancel_left]]
  convert ha using 1
  group

end Inflation

section LocalInflation

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (π : GK K F →* G)
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- **The `Δ`-invariants `ℚ_p[Γ/PT](1)` as a representation of `G_k`** (draft §5, splitglobal.tex
l.338–344): functions on `Γ/PT`, with `G_k` acting through its image in `G = Im(G → Aut T) ≤ Γ`
by translation, twisted by `χ`. For `P = T^{p^n} ⋊ H` this is `ℚ_p[G/H](1)`. -/
abbrev ratPermRepBase (P : Subgroup (Gamma ρ)) : TopRep ℚ_[p] (Field.absoluteGaloisGroup k) :=
  twistRep ((ratChar p χ).comp (π.comp (Standard.decompHom ι).toMonoidHom))
    (TopRep.res ((SemidirectProduct.inr : tateImage ρ →* Gamma ρ).comp
        (((outerAb _).comp ρ).rangeRestrict.comp (π.comp (Standard.decompHom ι).toMonoidHom)))
      (TopRep.of (ContRepresentation.ofMonoidHom (ratPermAction p (geomSup P)))))

/-- The inclusion of the `Δ`-invariants `ℚ_p[Γ/PT](1) → ℚ_p[Γ/P](1)`, `φ ↦ φ ∘ (Γ/P → Γ/PT)`,
as a map of representations of `Π_v` along `Π_v → G_k`. -/
def inflCoeff (P : Subgroup (Gamma ρ)) :
    TopRep.res (OuterPullback.proj (localOuter p π k ι (ρ := ρ))) (ratPermRepBase p χ π k ι P) ⟶
      TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratPermRep p s χ P) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun x : Gamma ρ ⧸ P ↦
        ContinuousLinearMap.proj (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) x)
      isIntertwining' := fun y ↦ ContinuousLinearMap.ext fun φ ↦ funext fun x ↦ by
        change ((ratChar p χ (π (Standard.decompHom ι (OuterPullback.proj _ y))) : ℚ_[p]ˣ) :
            ℚ_[p]) * φ ((SemidirectProduct.inr (((outerAb _).comp ρ).rangeRestrict
              (π (Standard.decompHom ι (OuterPullback.proj _ y)))) : Gamma ρ)⁻¹ •
                Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) x) =
          ((ratChar p χ (OuterPullback.proj ρ (localToGlobal (ρ := ρ) p π k ι y)) : ℚ_[p]ˣ) :
            ℚ_[p]) * φ (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P)
              ((AbelianSplitting.toGammaHom ρ s (localToGlobal (ρ := ρ) p π k ι y))⁻¹ • x))
        have h1 := quotientMapOfLE_smul (le_sup_left : P ≤ geomSup P)
          (AbelianSplitting.toGammaHom ρ s (localToGlobal (ρ := ρ) p π k ι y))⁻¹ x
        have h2 := toGammaHom_inv_smul_geomSup s P (localToGlobal (ρ := ρ) p π k ι y)
          (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) x)
        exact (congrArg (HMul.hMul _) (congrArg φ (h1.trans h2))).symm }

/-- **Inflation** `H²(G_k, ℚ_p[Γ/PT](1)) → H²(Π_v, ℚ_p[Γ/P](1))` along `Π_v → G_k`. Its image
is the bottom step `F²` of the Hochschild–Serre filtration (draft §5, splitglobal.tex
l.338–346). -/
abbrev inflH2 (P : Subgroup (Gamma ρ)) :
    continuousCohomology 2 (ratPermRepBase p χ π k ι P) ⟶
      continuousCohomology 2 (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratPermRep p s χ P)) :=
  ContinuousCohomology.map (localProjHom p π k ι) (inflCoeff p s χ π k ι P) 2

/-- **The `Δ`-invariants `ℤ_p[Γ/PT](1)` as a representation of `G_k`**, the integral form of
`ratPermRepBase`: functions `Γ/PT → ℤ_p`, with `G_k` acting through its image in
`G = Im(G → Aut T) ≤ Γ` by translation, twisted by `χ`. -/
abbrev intPermRepBase (P : Subgroup (Gamma ρ)) : TopRep ℤ_[p] (Field.absoluteGaloisGroup k) :=
  twistRep (χ.comp (π.comp (Standard.decompHom ι).toMonoidHom))
    (TopRep.res ((SemidirectProduct.inr : tateImage ρ →* Gamma ρ).comp
        (((outerAb _).comp ρ).rangeRestrict.comp (π.comp (Standard.decompHom ι).toMonoidHom)))
      (gammaPermRep ρ p (geomSup P)))

/-- The inclusion of the `Δ`-invariants `ℤ_p[Γ/PT](1) → ℤ_p[Γ/P](1)`, `φ ↦ φ ∘ (Γ/P → Γ/PT)`,
as a map of representations of `Π_v` along `Π_v → G_k`; the integral form of `inflCoeff`. -/
def intInflCoeff (P : Subgroup (Gamma ρ)) :
    TopRep.res (OuterPullback.proj (localOuter p π k ι (ρ := ρ))) (intPermRepBase p χ π k ι P) ⟶
      TopRep.res (localToGlobal (ρ := ρ) p π k ι) (twistPermRep p s χ P) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun x : Gamma ρ ⧸ P ↦
        ContinuousLinearMap.proj (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) x)
      isIntertwining' := fun y ↦ ContinuousLinearMap.ext fun φ ↦ funext fun x ↦ by
        change ((χ (π (Standard.decompHom ι (OuterPullback.proj _ y))) : ℤ_[p]ˣ) :
            ℤ_[p]) * φ ((SemidirectProduct.inr (((outerAb _).comp ρ).rangeRestrict
              (π (Standard.decompHom ι (OuterPullback.proj _ y)))) : Gamma ρ)⁻¹ •
                Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) x) =
          ((χ (OuterPullback.proj ρ (localToGlobal (ρ := ρ) p π k ι y)) : ℤ_[p]ˣ) :
            ℤ_[p]) * φ (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P)
              ((AbelianSplitting.toGammaHom ρ s (localToGlobal (ρ := ρ) p π k ι y))⁻¹ • x))
        have h1 := quotientMapOfLE_smul (le_sup_left : P ≤ geomSup P)
          (AbelianSplitting.toGammaHom ρ s (localToGlobal (ρ := ρ) p π k ι y))⁻¹ x
        have h2 := toGammaHom_inv_smul_geomSup s P (localToGlobal (ρ := ρ) p π k ι y)
          (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) x)
        exact (congrArg (HMul.hMul _) (congrArg φ (h1.trans h2))).symm }

/-- **Integral inflation** `H²(G_k, ℤ_p[Γ/PT](1)) → H²(Π_v, ℤ_p[Γ/P](1))` along `Π_v → G_k`, the
integral form of `inflH2`. -/
abbrev intInflH2 (P : Subgroup (Gamma ρ)) :
    continuousCohomology 2 (intPermRepBase p χ π k ι P) ⟶
      continuousCohomology 2 (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (twistPermRep p s χ P)) :=
  ContinuousCohomology.map (localProjHom p π k ι) (intInflCoeff p s χ π k ι P) 2

/-- **The bottom filtration step is orthogonal to the classes of geometric degree zero** (draft
§5, splitglobal.tex l.331–346, "Only bidegree `(2,2)` occurs"). Let `P ≤ Γ` be open of finite
index. If `z ∈ H²(Π_v, ℚ_p[Γ/P](1))` restricts to zero on `Δ`, its cup product (for the dot
product) with an inflated class `infl u`, `u ∈ H²(G_k, ℚ_p[Γ/PT](1))`, is zero.

In the Hochschild–Serre filtration of `Π_v → G_k`, `infl u ∈ F²` and `z ∈ F¹`, and the cup product
respects the filtrations, so `infl u ∪ z ∈ F³H⁴(Π_v, ℚ_p(2))`. This is zero, since
`H⁴(Π_v, ℚ_p(2)) = H²(k, H²(Δ, ℚ_p(2)))` sits in bidegree `(2, 2)` (`cd_p G_k = 2` and
`cd_p Δ = 2`). J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Theorem 2.4.1; the spectral sequence is multiplicative (G. Hochschild and J.-P. Serre,
*Cohomology of group extensions*, Trans. Amer. Math. Soc. 74 (1953), 110–134). -/
theorem cup_inflH2_eq_zero (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπc : Continuous π) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (P : Subgroup (Gamma ρ)) (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)]
    (u : continuousCohomology 2 (ratPermRepBase p χ π k ι P))
    (z : continuousCohomology 2 (TopRep.res (localToGlobal (ρ := ρ) p π k ι)
      (ratPermRep p s χ P)))
    (hz : (ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (X := TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratPermRep p s χ P)) (𝟙 _)
        2).hom.toLinearMap z = 0) :
    ((dotPairing p s χ P).res (localToGlobal (ρ := ρ) p π k ι)).cup 2 2
      ((inflH2 p s χ π k ι P).hom u) z = 0 := by
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have hloc : Continuous (localOuter p π k ι (ρ := ρ)) :=
    hρ.comp (hπc.comp (Standard.decompHom ι).continuous)
  have := OuterPullback.compactSpace (localOuter p π k ι (ρ := ρ)) hD hloc
  have := OuterPullback.t2Space (localOuter p π k ι (ρ := ρ)) hD
  have := OuterPullback.totallyDisconnectedSpace (localOuter p π k ι (ρ := ρ)) hD
  have : Finite (Gamma ρ ⧸ geomSup P) :=
    Finite.of_surjective (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P)) fun x ↦ by
      induction x using QuotientGroup.induction_on with
      | H γ => exact ⟨(γ : Gamma ρ ⧸ P), rfl⟩
  have : FiniteDimensional ℚ_[p]
      (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratPermRep p s χ P)).V :=
    inferInstanceAs (FiniteDimensional ℚ_[p] (Gamma ρ ⧸ P → ℚ_[p]))
  have : T2Space (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratPermRep p s χ P)).V :=
    inferInstanceAs (T2Space (Gamma ρ ⧸ P → ℚ_[p]))
  have : FiniteDimensional ℚ_[p]
      (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratTwistRep p χ 2)).V :=
    inferInstanceAs (FiniteDimensional ℚ_[p] ℚ_[p])
  have : T2Space (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratTwistRep p χ 2)).V :=
    inferInstanceAs (T2Space ℚ_[p])
  have : FiniteDimensional ℚ_[p] (ratPermRepBase p χ π k ι P).V :=
    inferInstanceAs (FiniteDimensional ℚ_[p] (Gamma ρ ⧸ geomSup P → ℚ_[p]))
  have : T2Space (ratPermRepBase p χ π k ι P).V :=
    inferInstanceAs (T2Space (Gamma ρ ⧸ geomSup P → ℚ_[p]))
  -- The actions on the coefficients are continuous. `Γ` acts continuously on `ℚ_p[Γ/P]` as `P`
  -- is open, and the character `χ ∘ π` is the cyclotomic character on `G_k` (`hcyc`).
  have : IsTopologicalGroup (Gamma ρ) := isTopologicalGroup_gamma ρ hD
  have hdec : Continuous (π.comp (Standard.decompHom ι).toMonoidHom) :=
    hπc.comp (Standard.decompHom ι).continuous
  have hv : Continuous (localToGlobal (ρ := ρ) p π k ι) := OuterPullback.continuous_comap _ _ hdec
  have hχk : Continuous fun σ ↦
      (((ratChar p χ).comp (π.comp (Standard.decompHom ι).toMonoidHom) σ : ℚ_[p]ˣ) : ℚ_[p]) := by
    have hc : Continuous fun g : GK K F ↦
        ((cyclotomicCharacter (Kbar K F) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) :=
      Units.continuous_val.comp (cyclotomicCharacter.continuous p K (Kbar K F))
    refine (continuous_subtype_val.comp (hc.comp (Standard.decompHom ι).continuous)).congr
      fun σ ↦ ?_
    change (((cyclotomicCharacter (Kbar K F) p (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) :
      ℤ_[p]) : ℚ_[p]) = _
    rw [← hcyc]
    rfl
  have hχv := hχk.comp (OuterPullback.continuous_proj (localOuter p π k ι (ρ := ρ)))
  have hA : Continuous fun x : OuterPullback (localOuter p π k ι (ρ := ρ)) ×
      (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratPermRep p s χ P)).V ↦
        (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratPermRep p s χ P)).ρ x.1 x.2 :=
    continuous_res_twistRep_action (localToGlobal (ρ := ρ) p π k ι) _ _ hχv
      (continuous_res_action _ hv (continuous_res_action _
        (AbelianSplitting.continuous_toGammaHom ρ s hρ) (continuous_ratPermAction p P hP)))
  have hC : Continuous fun x : OuterPullback (localOuter p π k ι (ρ := ρ)) ×
      (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratTwistRep p χ 2)).V ↦
        (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratTwistRep p χ 2)).ρ x.1 x.2 :=
    continuous_res_twistRep_action (localToGlobal (ρ := ρ) p π k ι) _ _
      ((hχv.pow 2).congr fun y ↦ (Units.val_pow_eq_pow_val _ 2).symm) continuous_snd
  have hB₀ : Continuous fun x : Field.absoluteGaloisGroup k × (ratPermRepBase p χ π k ι P).V ↦
      (ratPermRepBase p χ π k ι P).ρ x.1 x.2 :=
    continuous_twistRep_action _ _ hχk (continuous_res_action _
      (SemidirectTop.continuous_inr.comp
        ((((continuous_outerAb _).comp hρ).comp hdec).subtype_mk _))
      (continuous_ratPermAction p (geomSup P)
        (Subgroup.isOpen_mono (le_sup_left : P ≤ geomSup P) hP)))
  exact Standard.rat_cup_inflation_eq_zero_of_restriction_eq_zero_local p k
    (localProjHom p π k ι) (OuterPullback.proj_surjective _) (OuterPullback.inclHom _)
    (OuterPullback.incl_injective _ (center_geomProP_eq_bot hF hg p))
    (OuterPullback.ker_proj _).symm p hA hC (ratPermRepBase p χ π k ι P) hB₀
    (inflCoeff p s χ π k ι P) _ u z hz

/-- `ℤ_p[Γ/PT](1) → ℚ_p[Γ/PT](1)`, `φ ↦ φ` with values in `ℚ_p`: the coefficient map that
specializes integral inflated classes (`intInflH2`) to rational ones (`inflH2`). -/
def ratPermBaseCLM (P : Subgroup (Gamma ρ)) :
    intPermRepBase p χ π k ι P →SL[algebraMap ℤ_[p] ℚ_[p]] ratPermRepBase p χ π k ι P where
  toFun φ x := algebraMap ℤ_[p] ℚ_[p] ((φ : Gamma ρ ⧸ geomSup P → ℤ_[p]) x)
  map_add' _ _ := funext fun _ ↦ map_add (algebraMap ℤ_[p] ℚ_[p]) _ _
  map_smul' _ _ := funext fun _ ↦ map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _
  cont := continuous_pi fun x ↦ continuous_subtype_val.comp (continuous_apply x)

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] in
/-- `ratPermBaseCLM` is equivariant. -/
theorem ratPermBaseCLM_equivariant (P : Subgroup (Gamma ρ)) (g : Field.absoluteGaloisGroup k)
    (φ : intPermRepBase p χ π k ι P) :
    ratPermBaseCLM p χ π k ι P ((intPermRepBase p χ π k ι P).ρ g φ) =
      (ratPermRepBase p χ π k ι P).ρ g (ratPermBaseCLM p χ π k ι P φ) :=
  funext fun _ ↦ map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _

/-- **Inflated at every finite level gives inflated rationally** (draft §5, splitglobal.tex
l.338–346 and l.372–375). Let `Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` be congruent modulo `p^m`, for every
`m`, to an integral inflated class `infl z` with `z ∈ H²(G_k, ℤ_p[Γ/PT](1))`. Then `Y ⊗ 1` lies in
the image of `inflH2`.

`H²(Π_v, ℤ_p[Γ/P](1))` is a finitely generated `ℤ_p`-module. Indeed `Π_v` is an extension of `G_k`
by the finitely generated pro-`p` group `Δ`, so `H²(Π_v, -)` of a finite module is finite
(`Standard.HochschildSerreFinite.finite_continuousCohomology_of_normal`), and
`H²(Π_v, ℤ_p[Γ/P](1)) = lim_m H²(Π_v, ℤ/p^m[Γ/P](1))` (J. Tate, *Relations between K₂ and Galois
cohomology*, Invent. Math. 36 (1976), 257–274, §2). In a finitely generated module over the
noetherian local ring `ℤ_p` every submodule is closed for the `p`-adic topology (Krull's
intersection theorem, M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*,
Chapter 10). So `Y` is an integral inflated class, and specialization commutes with inflation
(`cohomologySpecialization_map`).
Proof: from `finite_continuousCohomology_localTwistPermRep` and `cohomologySpecialization_map`. -/
theorem exists_inflH2_eq_of_forall_sub_intInflH2_eq_pow_smul (hF : IsCurveFunctionField K F)
    (hρ : Continuous ρ) (hχ : Continuous χ) (hπc : Continuous π) (P : Subgroup (Gamma ρ))
    (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)]
    (Y : continuousCohomology 2
      (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (twistPermRep p s χ P)))
    (hY : ∀ m : ℕ, ∃ z W, Y - (intInflH2 p s χ π k ι P).hom z = (p : ℤ_[p]) ^ m • W) :
    ∃ u, cohomologySpecialization (X := TopRep.res (localToGlobal (ρ := ρ) p π k ι)
        (twistPermRep p s χ P)) (Y := TopRep.res (localToGlobal (ρ := ρ) p π k ι)
          (ratPermRep p s χ P)) (ratPermCLM p s χ P)
        (fun g φ ↦ ratPermCLM_equivariant p s χ P (localToGlobal (ρ := ρ) p π k ι g) φ) 2 Y =
      (inflH2 p s χ π k ι P).hom u := by
  have := finite_continuousCohomology_localTwistPermRep p s χ π k ι hF hρ hχ hπc P hP 2
  -- Krull: the image of `Y` in the finitely generated `H² / Im(intInflH2)` is divisible by every
  -- `p^m`, hence zero
  set N := LinearMap.range (intInflH2 p s χ π k ι P).hom.toLinearMap
  have hYN : Y ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero]
    refine ((PadicCochains.isHausdorff_iff_forall (p := p)).1 inferInstance) _ fun n ↦ ?_
    obtain ⟨z, W, h⟩ := hY n
    have h0 : (Submodule.Quotient.mk ((intInflH2 p s χ π k ι P).hom z) : _ ⧸ N) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ z)
    refine (PadicCochains.mem_pow_smul_top_iff n _).2 ⟨Submodule.Quotient.mk W, ?_⟩
    rw [← Submodule.Quotient.mk_smul, ← h, Submodule.Quotient.mk_sub, h0, sub_zero]
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.1 hYN
  -- specialization commutes with inflation
  exact ⟨_, cohomologySpecialization_map (localProjHom p π k ι) (ratPermBaseCLM p χ π k ι P)
    (ratPermBaseCLM_equivariant p χ π k ι P) (intInflCoeff p s χ π k ι P)
    (inflCoeff p s χ π k ι P) (ratPermCLM p s χ P)
    (fun g φ ↦ ratPermCLM_equivariant p s χ P (localToGlobal (ρ := ρ) p π k ι g) φ)
    (fun _ ↦ rfl) 2 z⟩

/-- `G_k → Γ`, through the image of `G_k` in `G = Im(G → Aut T) ≤ Γ`: the action of `G_k` on
`Γ/PT` in `intPermRepBase`. -/
abbrev localGammaHom : Field.absoluteGaloisGroup k →* Gamma ρ :=
  (SemidirectProduct.inr : tateImage ρ →* Gamma ρ).comp
    (((outerAb _).comp ρ).rangeRestrict.comp (π.comp (Standard.decompHom ι).toMonoidHom))

/-- **`ℤ/p^m[Γ/PT](1)` inside `ℤ/p^m[Γ/P](1)`**: pulling back along `Γ/P → Γ/PT`,
`f ↦ f ∘ (Γ/P → Γ/PT)`, the reduction modulo `p^m` of `intInflCoeff`. -/
def baseLevelPull (P : Subgroup (Gamma ρ)) (m : ℕ) :
    BaseLevelMod p (localGammaHom p π k ι (ρ := ρ))
        (χ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) (geomSup P) m →+
      LocalLevelMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m where
  toFun f := LevelMod.mk p s χ P m fun y ↦
    BaseLevelMod.toFun p _ _ (geomSup P) m f (Subgroup.quotientMapOfLE le_sup_left y)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NumberField K] [CharZero F] [IsTopologicalGroup G] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] in
/-- The pullback `baseLevelPull` is equivariant along `Π_v → G_k`. -/
theorem baseLevelPull_smul (P : Subgroup (Gamma ρ)) (m : ℕ)
    (x : OuterPullback (localOuter p π k ι (ρ := ρ)))
    (f : BaseLevelMod p (localGammaHom p π k ι (ρ := ρ))
      (χ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) (geomSup P) m) :
    baseLevelPull p s χ π k ι P m (OuterPullback.proj _ x • f) =
      x • baseLevelPull p s χ π k ι P m f :=
  funext fun y ↦ by
    change PadicInt.toZModPow m ((χ (π (Standard.decompHom ι (OuterPullback.proj _ x))) :
        ℤ_[p]ˣ) : ℤ_[p]) * BaseLevelMod.toFun p _ _ (geomSup P) m f
          ((SemidirectProduct.inr (((outerAb _).comp ρ).rangeRestrict
            (π (Standard.decompHom ι (OuterPullback.proj _ x)))) : Gamma ρ)⁻¹ •
              Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) y) =
      PadicInt.toZModPow m ((χ (OuterPullback.proj ρ (localToGlobal (ρ := ρ) p π k ι x)) :
        ℤ_[p]ˣ) : ℤ_[p]) * BaseLevelMod.toFun p _ _ (geomSup P) m f
          (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P)
            ((AbelianSplitting.toGammaHom ρ s (localToGlobal (ρ := ρ) p π k ι x))⁻¹ • y))
    have h1 := quotientMapOfLE_smul (le_sup_left : P ≤ geomSup P)
      (AbelianSplitting.toGammaHom ρ s (localToGlobal (ρ := ρ) p π k ι x))⁻¹ y
    have h2 := toGammaHom_inv_smul_geomSup s P (localToGlobal (ρ := ρ) p π k ι x)
      (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) y)
    exact (congrArg (HMul.hMul _)
      (congrArg (BaseLevelMod.toFun p _ _ (geomSup P) m f) (h1.trans h2))).symm

/-- **Inflation of coefficients** `ℤ/p^m[Γ/PT](1) → ℤ/p^m[Γ/P](1)` along `Π_v → G_k`
(`baseLevelPull`), the reduction modulo `p^m` of `intInflCoeff`. -/
def baseLevelInfl (P : Subgroup (Gamma ρ)) (m : ℕ) :
    TopRep.res (localProjHom (ρ := ρ) p π k ι :
        OuterPullback (localOuter p π k ι (ρ := ρ)) →* Field.absoluteGaloisGroup k)
        (ofDiscreteModule ℤ (Field.absoluteGaloisGroup k)
          (BaseLevelMod p (localGammaHom p π k ι (ρ := ρ))
            (χ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) (geomSup P) m)) ⟶
      ofDiscreteModule ℤ (OuterPullback (localOuter p π k ι (ρ := ρ)))
        (LocalLevelMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m) :=
  ofDiscreteModulePair (localProjHom (ρ := ρ) p π k ι :
      OuterPullback (localOuter p π k ι (ρ := ρ)) →* Field.absoluteGaloisGroup k)
    (baseLevelPull p s χ π k ι P m).toIntLinearMap (baseLevelPull_smul p s χ π k ι P m)

omit [NumberField K] [CharZero F] [IsTopologicalGroup G] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] in
/-- **Reduction commutes with inflation of coefficients**: `intInflCoeff` followed by reduction
modulo `p^m` is reduction modulo `p^m` followed by `baseLevelInfl`. -/
theorem baseLevelReduce_comp_baseLevelInfl (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)]
    [Finite (Gamma ρ ⧸ geomSup P)] (m : ℕ) :
    (TopRep.resFunctor (localProjHom (ρ := ρ) p π k ι :
        OuterPullback (localOuter p π k ι (ρ := ρ)) →* Field.absoluteGaloisGroup k)).map
        (baseLevelReduce p (localGammaHom p π k ι (ρ := ρ))
          (χ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) (geomSup P) m) ≫
      baseLevelInfl p s χ π k ι P m =
    TopRep.resRestrictScalarsIntMap (localProjHom (ρ := ρ) p π k ι :
        OuterPullback (localOuter p π k ι (ρ := ρ)) →* Field.absoluteGaloisGroup k)
        (intInflCoeff p s χ π k ι P) ≫
      localLevelReduce (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m :=
  TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun _ ↦ rfl))

omit [NumberField K] [CharZero F] [IsTopologicalGroup G] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] in
/-- The pullback `baseLevelPull` lands in the `Δ`-invariants, as `Δ` acts on `Γ/P` through
translations by `T`, which are trivial on `Γ/PT`. -/
theorem baseLevelPull_mem_fixedPoints (P : Subgroup (Gamma ρ)) (m : ℕ)
    (f : BaseLevelMod p (localGammaHom p π k ι (ρ := ρ))
      (χ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) (geomSup P) m) :
    baseLevelPull p s χ π k ι P m f ∈ FixedPoints.addSubgroup
      (geomKernel (localOuter p π k ι (ρ := ρ)))
      (LocalLevelMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m) := by
  rw [FixedPoints.mem_addSubgroup]
  rintro ⟨_, d, rfl⟩
  refine funext fun y ↦ ?_
  change PadicInt.toZModPow m ((χ (OuterPullback.proj ρ (localToGlobal (ρ := ρ) p π k ι
      (OuterPullback.incl (localOuter p π k ι (ρ := ρ)) d))) : ℤ_[p]ˣ) : ℤ_[p]) *
      BaseLevelMod.toFun p _ _ (geomSup P) m f (Subgroup.quotientMapOfLE
        (le_sup_left : P ≤ geomSup P) ((AbelianSplitting.toGammaHom ρ s (localToGlobal (ρ := ρ)
          p π k ι (OuterPullback.incl (localOuter p π k ι (ρ := ρ)) d)))⁻¹ • y)) =
    BaseLevelMod.toFun p _ _ (geomSup P) m f
      (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) y)
  simp only [OuterPullback.comap_incl, OuterPullback.proj_incl, toGammaHom_incl, map_one,
    Units.val_one, one_mul]
  have h : ∀ x : Gamma ρ ⧸ geomSup P,
      (SemidirectProduct.inl (d : TopologicalAbelianization (GeomProP K F p)) : Gamma ρ)⁻¹ • x =
        x := fun x ↦ by
    rw [← map_inv]
    exact inl_smul_geomSup P _ x
  exact congrArg (BaseLevelMod.toFun p _ _ (geomSup P) m f)
    ((quotientMapOfLE_smul (le_sup_left : P ≤ geomSup P) _ y).trans (h _))

omit [NumberField K] [CharZero F] [IsTopologicalGroup G] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] in
/-- **`M^Δ = ℤ/p^m[Γ/PT](1)`** (draft §5, splitglobal.tex l.338–344): the pullback along
`Γ/P → Γ/PT` is a bijection onto the `Δ`-invariants of `M = ℤ/p^m[Γ/P](1)`, since the fibres of
`Γ/P → Γ/PT` are the orbits of `T` (`exists_inl_smul_eq_of_quotientMapOfLE_eq`). -/
theorem bijective_baseLevelPull (P : Subgroup (Gamma ρ)) (m : ℕ) :
    Function.Bijective ((baseLevelPull p s χ π k ι P m).codRestrict
      (FixedPoints.addSubgroup (geomKernel (localOuter p π k ι (ρ := ρ)))
        (LocalLevelMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m))
      (baseLevelPull_mem_fixedPoints p s χ π k ι P m)) := by
  have hq : Function.Surjective (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P)) :=
    fun x ↦ by
      induction x using QuotientGroup.induction_on with
      | H γ => exact ⟨(γ : Gamma ρ ⧸ P), rfl⟩
  constructor
  · intro f f' hf
    funext y'
    obtain ⟨y, rfl⟩ := hq y'
    exact congrFun (congrArg Subtype.val hf) y
  · rintro ⟨u, hu⟩
    have hd (d : GeomProP K F p) (y : Gamma ρ ⧸ P) :
        LevelMod.toFun p s χ P m u ((SemidirectProduct.inl
          (d : TopologicalAbelianization (GeomProP K F p)) : Gamma ρ)⁻¹ • y) =
          LevelMod.toFun p s χ P m u y := by
      have h := congrFun ((FixedPoints.mem_addSubgroup _ _ u).mp hu
        ⟨OuterPullback.incl (localOuter p π k ι (ρ := ρ)) d, d, rfl⟩) y
      change PadicInt.toZModPow m ((χ (OuterPullback.proj ρ (localToGlobal (ρ := ρ) p π k ι
          (OuterPullback.incl (localOuter p π k ι (ρ := ρ)) d))) : ℤ_[p]ˣ) : ℤ_[p]) *
          LevelMod.toFun p s χ P m u ((AbelianSplitting.toGammaHom ρ s (localToGlobal (ρ := ρ)
            p π k ι (OuterPullback.incl (localOuter p π k ι (ρ := ρ)) d)))⁻¹ • y) =
        LevelMod.toFun p s χ P m u y at h
      simpa only [OuterPullback.comap_incl, OuterPullback.proj_incl, toGammaHom_incl, map_one,
        Units.val_one, one_mul] using h
    have hT (t : TopologicalAbelianization (GeomProP K F p)) (y : Gamma ρ ⧸ P) :
        LevelMod.toFun p s χ P m u ((SemidirectProduct.inl t : Gamma ρ) • y) =
          LevelMod.toFun p s χ P m u y := by
      obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective t
      have := hd d⁻¹ y
      rwa [QuotientGroup.mk_inv, map_inv, inv_inv] at this
    refine ⟨BaseLevelMod.mk p _ _ (geomSup P) m fun y' ↦
      LevelMod.toFun p s χ P m u (Function.surjInv hq y'), Subtype.ext (funext fun y ↦ ?_)⟩
    obtain ⟨t, ht⟩ := exists_inl_smul_eq_of_quotientMapOfLE_eq P
      (Function.surjInv_eq hq (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) y)).symm
    change LevelMod.toFun p s χ P m u (Function.surjInv hq
      (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P) y)) = LevelMod.toFun p s χ P m u y
    rw [← ht, hT]

omit [NumberField K] [CharZero F] [IsTopologicalGroup G] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] in
/-- **Inflated classes at level `m` come from `ℤ/p^m[Γ/PT](1)`** (draft §5, splitglobal.tex
l.338–344). Every class inflated from `H²(Π_v ⧸ incl(Δ), M^Δ)`, `M = ℤ/p^m[Γ/P](1)`, is the
image of a class of `H²(G_k, ℤ/p^m[Γ/PT](1))` under `baseLevelInfl`: `Π_v ⧸ incl(Δ) ≅ G_k`
(`toQuotientGeomKernel`) and `M^Δ ≅ ℤ/p^m[Γ/PT](1)` (`bijective_baseLevelPull`). -/
theorem exists_map_baseLevelInfl_eq_inflation (P : Subgroup (Gamma ρ)) (m : ℕ)
    [CompactSpace (OuterPullback (localOuter p π k ι (ρ := ρ)))]
    (z₀ : continuousCohomology 2 (ofDiscreteModule ℤ
      (OuterPullback (localOuter p π k ι (ρ := ρ)) ⧸ geomKernel (localOuter p π k ι (ρ := ρ)))
      (FixedPoints.addSubgroup (geomKernel (localOuter p π k ι (ρ := ρ)))
        (LocalLevelMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m)))) :
    ∃ z₁, ContinuousCohomology.map (localProjHom p π k ι) (baseLevelInfl p s χ π k ι P m) 2 z₁ =
      Foundations.HochschildSerre.inflation (OuterPullback (localOuter p π k ι (ρ := ρ)))
        (LocalLevelMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m)
        (geomKernel (localOuter p π k ι (ρ := ρ))) 2 z₀ := by
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  exact exists_map_ofDiscreteModulePair_eq_inflation (localProjHom (ρ := ρ) p π k ι)
    (OuterPullback.proj_surjective _) (toQuotientGeomKernel (localOuter p π k ι (ρ := ρ)))
    (fun x ↦ (quotientGeomKernelEquiv _).symm_apply_apply
      (x : OuterPullback (localOuter p π k ι (ρ := ρ)) ⧸ geomKernel (localOuter p π k ι (ρ := ρ))))
    (baseLevelPull p s χ π k ι P m) (baseLevelPull_smul p s χ π k ι P m)
    (baseLevelPull_mem_fixedPoints p s χ π k ι P m) (bijective_baseLevelPull p s χ π k ι P m) 2 z₀

/-- **A class with zero edge classes at level `m` is integrally inflated modulo `p^m`** (draft §5,
splitglobal.tex l.338–346, the bottom graded piece). Let `Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` restrict to
zero on `Δ`, and let the edge class of its reduction modulo `p^m` vanish (`localLevelEdgeMod`).
Then `Y ≡ infl z` modulo `p^m` for some `z ∈ H²(G_k, ℤ_p[Γ/PT](1))` (`intInflH2`).

Proof sketch. As `Δ` is centre-free (`center_geomProP_eq_bot`), the reduction of `Y` lies in
`H²(Π_v, M)₁`, `M = ℤ/p^m[Γ/P](1)` (`res_geomKernel_eq_zero`), so it is inflated from
`H²(Π_v ⧸ incl(Δ), M^Δ)` (`Foundations.HochschildSerre.edge_eq_zero_iff`). Here
`Π_v ⧸ incl(Δ) = G_k`, and `Δ` acts on `Γ/P` by translations by `T`, whose orbits are the fibres
of `Γ/P → Γ/PT`, with trivial twist. So `M^Δ = ℤ/p^m[Γ/PT](1)`, pulled back along
`Γ/P → Γ/PT` as in `intInflCoeff`. Since `cd_p G_k = 2`
(`Standard.subsingleton_continuousCohomology_padic`), the maps
`H²(G_k, ℤ/p^{m'}[Γ/PT](1)) → H²(G_k, ℤ/p^m[Γ/PT](1))` are onto, so the class lifts to a
compatible system and then to `z ∈ H²(G_k, ℤ_p[Γ/PT](1))`
(`Standard.exists_map_eq_of_isInverseLimit`). Then `Y − infl z` reduces to zero modulo `p^m`, so
it is divisible by `p^m`: the sequence `0 → ℤ_p[Γ/P](1) → ℤ_p[Γ/P](1) → ℤ/p^m[Γ/P](1) → 0`
(multiplication by `p^m`, then reduction) is exact on continuous cochains, as the reduction has a
continuous section, so its cohomology sequence is exact.
Proof: from `localReduceH_mem_restrictionKernel`, `Foundations.HochschildSerre.edge_eq_zero_iff`,
`exists_map_baseLevelInfl_eq_inflation`, `exists_reduceCohomology_baseLevelReduce_eq` and
`exists_eq_pow_smul_of_localReduceH_eq_zero`. -/
theorem exists_sub_intInflH2_eq_pow_smul_of_localLevelEdgeMod_eq_zero
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hρ : Continuous ρ)
    (hχ : Continuous χ) (hπc : Continuous π) (P : Subgroup (Gamma ρ))
    (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)]
    [CompactSpace (OuterPullback (localOuter p π k ι (ρ := ρ)))]
    [TotallyDisconnectedSpace (OuterPullback (localOuter p π k ι (ρ := ρ)))] (m : ℕ)
    (Y : continuousCohomology 2 (TopRep.res (localToGlobal (ρ := ρ) p π k ι)
      (twistPermRep p s χ P)))
    (hY : ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (X := TopRep.res (localToGlobal (ρ := ρ) p π k ι) (twistPermRep p s χ P)) (𝟙 _) 2 Y = 0)
    (he : localLevelEdgeMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP
      (hπc.comp (Standard.decompHom ι).continuous) Y = 0) :
    ∃ z W, Y - (intInflH2 p s χ π k ι P).hom z = (p : ℤ_[p]) ^ m • W := by
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have := isTopologicalGroup_gamma ρ hD
  have hιv : Continuous (π.comp (Standard.decompHom ι).toMonoidHom) :=
    hπc.comp (Standard.decompHom ι).continuous
  have := LevelEdgeLim.t2Space_outerPullback (localOuter p π k ι (ρ := ρ))
  have := LocalLevelMod.continuousSMul (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m
    hρ hχ hP hιv
  have : Finite (Gamma ρ ⧸ geomSup P) :=
    Finite.of_surjective (Subgroup.quotientMapOfLE (le_sup_left : P ≤ geomSup P)) fun x ↦ by
      induction x using QuotientGroup.induction_on with
      | H γ => exact ⟨(γ : Gamma ρ ⧸ P), rfl⟩
  -- 1. the reduction of `Y` is inflated from `Π_v ⧸ incl(Δ)`
  obtain ⟨z₀, hz₀⟩ := (Foundations.HochschildSerre.edge_eq_zero_iff
    (C := localLevelEdgeCoeffs (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP hιv)
    (LevelEdgeLim.isClosed_geomKernel (localOuter p π k ι (ρ := ρ)))
    (localReduceH_mem_restrictionKernel (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P
      (center_geomProP_eq_bot hF hg p) m Y hY)).mp he
  -- 2. `M^Δ = ℤ/p^m[Γ/PT](1)`
  obtain ⟨z₁, hz₁⟩ := exists_map_baseLevelInfl_eq_inflation p s χ π k ι P m z₀
  -- 3. lift to `ℤ_p` coefficients through `cd_p G_k = 2`
  obtain ⟨z, hz⟩ := exists_reduceCohomology_baseLevelReduce_eq p (geomSup P) p k
    (localGammaHom p π k ι (ρ := ρ)) (χ.comp (π.comp (Standard.decompHom ι).toMonoidHom))
    (SemidirectTop.continuous_inr.comp ((((continuous_outerAb _).comp hρ).comp hιv).subtype_mk _))
    (hχ.comp hιv) (Subgroup.isOpen_mono le_sup_left hP) m z₁
  -- 4. `Y − infl z` reduces to zero modulo `p^m`, so it is divisible by `p^m`
  refine ⟨z, exists_eq_pow_smul_of_localReduceH_eq_zero (π.comp (Standard.decompHom ι).toMonoidHom)
    p s χ P m hρ hχ hP hιv 2 _ ?_⟩
  have h1 : Standard.reduceCohomology
      (localLevelReduce (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m) 2
        ((intInflH2 p s χ π k ι P).hom z) =
      Standard.reduceCohomology
        (localLevelReduce (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m) 2 Y :=
    (Standard.reduceCohomology_natural _ _ (localProjHom p π k ι) (intInflCoeff p s χ π k ι P)
      (baseLevelInfl p s χ π k ι P m) (baseLevelReduce_comp_baseLevelInfl p s χ π k ι P m)
        2 z).symm.trans ((congrArg _ hz).trans (hz₁.trans hz₀))
  change Standard.reduceCohomology
    (localLevelReduce (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m) 2
      (Y - (intInflH2 p s χ π k ι P).hom z) = 0
  rw [map_sub, h1, sub_self]

end LocalInflation

/-- The step from `exists_sub_eq_inflH2` and `cup_inflH2_eq_zero` to
`exists_global_of_orthogonal`. -/
theorem exists_forall_sub_of_exists_sub_eq {Y X U Z E : Type*} [AddGroup Y] [Zero Z] [Zero E]
    (r : Y → Z) (f : X → Y) (g : U → Y) (B : Y → Y → E)
    (hkey : ∀ y, r y = 0 → (∀ x, B y (f x) = 0) → ∃ x u, y - f x = g u)
    (hcup : ∀ u z, r z = 0 → B (g u) z = 0) :
    ∀ y, r y = 0 → (∀ x, B y (f x) = 0) → ∃ x, ∀ z, r z = 0 → B (y - f x) z = 0 := by
  intro y hy hyo
  obtain ⟨x, u, hxu⟩ := hkey y hy hyo
  exact ⟨x, fun z hz ↦ hxu ▸ hcup u z hz⟩

/-- If `c • y − f x = g u` with `c ≠ 0`, then `y − f (c⁻¹ • x) = g (c⁻¹ • u)`. -/
theorem sub_map_inv_smul_eq {R V W U : Type*} [Field R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U] {F₁ F₂ : Type*} [FunLike F₁ W V]
    [LinearMapClass F₁ R W V] [FunLike F₂ U V] [LinearMapClass F₂ R U V] (f : F₁) (g : F₂) {c : R}
    (hc : c ≠ 0) {y : V} {x : W} {u : U} (h : c • y - f x = g u) :
    y - f (c⁻¹ • x) = g (c⁻¹ • u) := by
  rw [map_smul, map_smul, ← h, smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- A `ℤ_p`-semilinear map to a `ℚ_p`-module turns `p^a •` into `p^a •`. -/
theorem pow_smul_eq_map_pow_smul {p : ℕ} [Fact p.Prime] {M N : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] [AddCommGroup N] [Module ℚ_[p] N] (g : M →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] N)
    (a : ℕ) (Y : M) : (p : ℚ_[p]) ^ a • g Y = g ((p : ℤ_[p]) ^ a • Y) := by
  rw [g.map_smulₛₗ, map_pow, map_natCast]

section GlobalInflation

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- **A uniform power of `p` makes the reductions orthogonal at every finite level** (draft §5,
splitglobal.tex l.331–333 and l.362–369). Let `Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` be integral, and let
`y = Y ⊗ 1` restrict to zero on `Δ` and be orthogonal, for the cup product of the dot product, to
the localizations of all global classes. Then for some `a`, `p^a Y` restricts to zero on `Δ`
integrally, and for every `m` its reduction modulo `p^m` is orthogonal, for the dot product at
level `m` (`levelDotPairing`), to the localizations of all classes of geometric degree zero in
`H²(Π, ℤ/p^m[Γ/P](1))`, not only to those of the reductions of integral classes.

Proof sketch. Some `p^b Y` restricts to zero on `Δ`
(`Standard.exists_pow_smul_eq_zero_of_cohomologySpecialization_eq_zero`; specialization commutes
with restriction, `cohomologySpecialization_map`). For an integral global class `X''` of
geometric degree zero, `p^b Y ⌣ loc X''` lies in `H⁴(Π_v, ℤ_p(2)) ≅ ℤ_p` ("The trace exists also
over `ℤ_p`", l.333), which is torsion free, and it vanishes rationally, so it vanishes, and so
does its reduction, the cup product at level `m`. A class `X'` of geometric degree zero at level
`m` need not lift to `ℤ_p`. Its edge class lies in `H¹(G_{K,S}, A_m)`,
`A_m = H¹(Δ, ℤ/p^m[Γ/P](1))`, and the obstruction to lifting it to `H¹(G_{K,S}, lim_{m'} A_{m'})`
lies in `H²(G_{K,S}, lim_{m'} A_{m'})`, which is finitely generated over `ℤ_p` (l.366–369;
J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2). So
a power `p^e` that does not depend on `m` kills it, and `p^e` times the edge class of `X'` is the
edge class of an integral class `X''` of geometric degree zero (`exists_levelEdgeMod_eq`). Then
`p^e X'` minus the reduction of `X''` has zero edge class, so it is inflated from `G_{K,S}`
(`Foundations.HochschildSerre.edge_eq_zero_iff`). Its localization is inflated from `G_k`, and
pairs to zero with the reduction of `p^b Y` because filtration three vanishes
(`Standard.cup_inflation_eq_zero_of_restriction_eq_zero`). So `a = b + e` works. -/
theorem exists_pow_smul_levelDot_cup_eq_zero_of_orthogonal (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (s : AbelianSplitting ρ)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
      (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom g) =
      cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (n : ℕ) (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ)))
    (hP : IsOpen (PartI.affineLevel (tateImageAction ρ) (p ^ n) H : Set (Gamma ρ)))
    [Finite (Gamma ρ ⧸ PartI.affineLevel (tateImageAction ρ) (p ^ n) H)] :
    let π := (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom
    let P := PartI.affineLevel (tateImageAction ρ) (p ^ n) H
    let v := localToGlobal (ρ := ρ) p π k ι
    let M := ratPermRep p s χ P
    let r := (ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (X := TopRep.res v M) (𝟙 _) 2).hom.toLinearMap
    let f := (ContinuousCohomology.map (localToGlobalCont p π k ι
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous) (X := M)
        (Y := TopRep.res v M) (𝟙 _) 2).hom.toLinearMap
    let B := ((dotPairing p s χ P).res v).cup 2 2
    let sp := cohomologySpecialization (X := TopRep.res v (twistPermRep p s χ P))
      (Y := TopRep.res v M) (ratPermCLM p s χ P)
      (fun g φ ↦ ratPermCLM_equivariant p s χ P (v g) φ) 2
    ∀ Y, r (sp Y) = 0 → (∀ x, B (sp Y) (f x) = 0) →
      ∃ a : ℕ, ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
          (X := TopRep.res v (twistPermRep p s χ P)) (𝟙 _) 2 ((p : ℤ_[p]) ^ a • Y) = 0 ∧
        ∀ (m : ℕ) (X' : continuousCohomology 2 (levelModRep p s χ P m)),
          ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 X' = 0 →
          ((levelDotPairing p s χ P m).res v).cup 2 2
            (localReduceH (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m 2
              ((p : ℤ_[p]) ^ a • Y))
            (ContinuousCohomology.map (localToGlobalCont p π k ι
              (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous)
              (X := levelModRep p s χ P m) (Y := TopRep.res v (levelModRep p s χ P m))
              (𝟙 _) 2 X') = 0 := by
  intro π P v M r f B sp Y hr ho
  have hιv : Continuous (π.comp (Standard.decompHom ι).toMonoidHom) :=
    (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous.comp
      (Standard.decompHom ι).continuous
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have hloc : Continuous (localOuter p π k ι (ρ := ρ)) := hρ.comp hιv
  have := OuterPullback.compactSpace (localOuter p π k ι (ρ := ρ)) hD hloc
  have := OuterPullback.t2Space (localOuter p π k ι (ρ := ρ)) hD
  have := OuterPullback.totallyDisconnectedSpace (localOuter p π k ι (ρ := ρ)) hD
  have := OuterPullback.compactSpace ρ hD hρ
  have := OuterPullback.t2Space ρ hD
  have := OuterPullback.totallyDisconnectedSpace ρ hD
  exact exists_pow_smul_levelDot_cup_eq_zero_of_rat (Kbar K F) S p
    (π.comp (Standard.decompHom ι).toMonoidHom) hιv s χ P hF hg hp hpS hρ hχ hP Y hr ho

/-- **Poitou–Tate on the middle graded piece, at the finite levels** (draft §5, splitglobal.tex
l.333–346 and l.355–372). Let `Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` restrict to zero on `Δ`, and let its
reduction modulo every `p^m` be orthogonal, for the dot product at level `m`
(`levelDotPairing`), to the localizations of all classes of geometric degree zero in
`H²(Π, ℤ/p^m[Γ/P](1))`. Then for some integral global class `X` of geometric degree zero,
`Y − loc X` has zero edge class at every level `m` (`localLevelEdgeMod`).

Proof sketch. Let `A_m = H¹(Δ, ℤ/p^m[Γ/P](1))`, a finite `G_{K,S}`-module
(`Π ⧸ incl(Δ) ≅ G_{K,S}`). Poincaré duality of `Δ` and the dot product make it self-dual into
`μ_{p^m}` (by Shapiro, the sum of the Weil pairings on the `J_n[p^m]` over the fields `L_j`). The
edge classes at level `m` of classes of geometric degree zero are additive and compatible with
localization (`Foundations.HochschildSerre.map_edge`), and every class of `H¹(G_{K,S}, A_m)` is
one (`levelEdge_surjective`, `p` odd). By the multiplicativity of the Hochschild–Serre spectral
sequence, the cup product of two classes of geometric degree zero on `Π_v` vanishes only if the
local Tate pairing of their edge classes does, since `H⁴(Π_v, ℤ/p^m(2))` is the bidegree `(2, 2)`
term (l.333, "Only bidegree `(2,2)` occurs"; G. Hochschild and J.-P. Serre, *Cohomology of group
extensions*, Trans. Amer. Math. Soc. 74 (1953), 110–134). So the edge class of `Y` at level `m`
is orthogonal to the localizations of `H¹(G_{K,S}, A_m)`, and by Poitou–Tate for the finite
module `A_m` (J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
(8.6.10); J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I.4.10), extended by zero to the
other places of `S` (l.369–372), it is the localization of a global class. These global classes
form finite nonempty sets, compatible in `m`, so a compatible system exists, and it is the edge
system of an integral class `X` of geometric degree zero (`exists_levelEdgeMod_eq`). Needs
further decomposition. -/
theorem exists_localLevelEdgeMod_sub_eq_zero_of_forall_levelDot_cup_eq_zero
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (s : AbelianSplitting ρ)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
      (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom g) =
      cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (n : ℕ) (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ)))
    (hP : IsOpen (PartI.affineLevel (tateImageAction ρ) (p ^ n) H : Set (Gamma ρ)))
    [Finite (Gamma ρ ⧸ PartI.affineLevel (tateImageAction ρ) (p ^ n) H)]
    [CompactSpace (OuterPullback (localOuter p
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom k ι (ρ := ρ)))]
    [TotallyDisconnectedSpace (OuterPullback (localOuter p
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom k ι (ρ := ρ)))] :
    let π := (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom
    let P := PartI.affineLevel (tateImageAction ρ) (p ^ n) H
    let v := localToGlobal (ρ := ρ) p π k ι
    let fZ := (ContinuousCohomology.map (localToGlobalCont p π k ι
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous)
        (X := twistPermRep p s χ P) (Y := TopRep.res v (twistPermRep p s χ P)) (𝟙 _) 2).hom
    ∀ Y, ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
          (X := TopRep.res v (twistPermRep p s χ P)) (𝟙 _) 2 Y = 0 →
        (∀ (m : ℕ) (X' : continuousCohomology 2 (levelModRep p s χ P m)),
          ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 X' = 0 →
          ((levelDotPairing p s χ P m).res v).cup 2 2
            (localReduceH (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m 2 Y)
            (ContinuousCohomology.map (localToGlobalCont p π k ι
              (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous)
              (X := levelModRep p s χ P m) (Y := TopRep.res v (levelModRep p s χ P m))
              (𝟙 _) 2 X') = 0) →
      ∃ X : continuousCohomology 2 (twistPermRep p s χ P),
        ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 X = 0 ∧
        ∀ m, localLevelEdgeMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP
          ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous.comp
            (Standard.decompHom ι).continuous) (Y - fZ X) = 0 := by
  intro π P v fZ Y hY hcup
  have hπc := (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous
  have hιv : Continuous (π.comp (Standard.decompHom ι).toMonoidHom) :=
    hπc.comp (Standard.decompHom ι).continuous
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have hc := center_geomProP_eq_bot hF hg p
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have := OuterPullback.compactSpace ρ hD hρ
  have := OuterPullback.totallyDisconnectedSpace ρ hD
  have := LevelEdgeLim.t2Space_outerPullback ρ
  have := LevelEdgeLim.t2Space_outerPullback (localOuter p π k ι (ρ := ρ))
  have hN : IsClosed ((geomKernel (localOuter p π k ι (ρ := ρ)) :
      Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ)))) :
      Set (OuterPullback (localOuter p π k ι (ρ := ρ)))) :=
    (isCompact_iff_compactSpace.mpr (compactSpace_geomKernel _)).isClosed
  -- the local edge classes of `Y` are compatible, and each is a localization (Poitou–Tate)
  have he : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'),
      localLevelEdgeCast (π.comp (Standard.decompHom ι).toMonoidHom) hιv p s χ P h hρ hχ hP
        (localLevelEdgeMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m' hρ hχ hP
          hιv Y) =
      localLevelEdgeMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP hιv Y :=
    fun m m' h ↦ localLevelEdgeCast_localLevelEdgeMod _ hιv p s χ P h hρ hχ hP hc Y hY
  have hex : ∀ m, ∃ c, localizeLevelEdge (π.comp (Standard.decompHom ι).toMonoidHom) hιv p s χ
      P m hρ hχ hP c =
      localLevelEdgeMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP hιv Y :=
    fun m ↦ exists_localizeLevelEdge_eq_edge_of_forall_levelDot_cup_eq_zero S p k ι hF hg hp hpS
      s χ hρ hχ hπ hcyc hk P hP m _
      (map_incl_localReduceH_eq_zero _ p s χ P m 2 Y hY) fun X' hX' ↦ hcup m X' hX'
  have hz := exists_localizeLevelEdge_levelEdgeMod_eq S p s χ P
    (π.comp (Standard.decompHom ι).toMonoidHom) hιv hρ hχ hP
    (fun m ↦ localLevelEdgeMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP
      hιv Y) hF hp hpS he hex
  -- so they are the localizations of the edge classes of one integral class (compactness)
  obtain ⟨X, hX, hXe⟩ := hz
  refine ⟨X, hX, fun m ↦ ?_⟩
  -- the localization of `X` has geometric degree zero, as `Δ → Π_v → Π` is `Δ → Π`
  have hθ : (localToGlobalCont p π k ι hπc).comp
      (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ))) =
      (OuterPullback.inclHom ρ).comp (ContinuousMonoidHom.id _) :=
    ContinuousMonoidHom.ext fun d ↦ OuterPullback.comap_incl ρ _ d
  have hfZ : ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (X := TopRep.res v (twistPermRep p s χ P)) (𝟙 _) 2 (fZ X) = 0 := by
    have h := congrArg (fun F ↦ F X) (ContinuousCohomology.map_comp
      (localToGlobalCont p π k ι hπc) (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (𝟙 (TopRep.res v (twistPermRep p s χ P))) (𝟙 _) 2)
    simp only [CategoryTheory.comp_apply] at h
    exact h.symm.trans (map_id_eq_zero_of_eq_comp (OuterPullback.inclHom ρ)
      (ContinuousMonoidHom.id _) _ hθ (twistPermRep p s χ P) 2 X hX)
  have hYX : ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (X := TopRep.res v (twistPermRep p s χ P)) (𝟙 _) 2 (Y - fZ X) = 0 := by
    rw [map_sub, hY, hfZ, sub_zero]
  -- the local edge class of `loc X` is the localization of the edge class of `X`
  have hloc := (localLevelEdgeMod_comap _ hιv p s χ P m hρ hχ hP hc X hX).symm.trans (hXe m)
  have hsum : localReduceH (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m 2 Y =
      localReduceH (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m 2 (Y - fZ X) +
        localReduceH (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m 2 (fZ X) := by
    simp only [localReduceH, ← map_add, sub_add_cancel]
  have hadd := Foundations.HochschildSerre.edge_add
    (C := localLevelEdgeCoeffs (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP
      hιv) hN
    (localReduceH_mem_restrictionKernel _ p s χ P hc m _ hYX)
    (localReduceH_mem_restrictionKernel _ p s χ P hc m _ hfZ)
  -- stated with explicit types: rewriting `hsum` into `hadd` is slow
  have key : localLevelEdgeMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP hιv
      Y =
      localLevelEdgeMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP hιv
        (Y - fZ X) +
      localLevelEdgeMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP hιv
        (fZ X) :=
    (congrArg (Foundations.HochschildSerre.edge (localLevelEdgeCoeffs
      (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP hιv)) hsum).trans hadd
  have hloc' : localLevelEdgeMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP hιv
      (fZ X) =
      localLevelEdgeMod (π.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP hιv Y :=
    hloc
  exact add_eq_right.mp (key.symm.trans hloc'.symm)

set_option maxHeartbeats 400000 in
/-- **Poitou–Tate on the middle graded piece, at finite levels** (draft §5, splitglobal.tex
l.352–375). Let `Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` be integral, and let `y = Y ⊗ 1` restrict to zero on
`Δ` and be orthogonal, for the cup product of the dot product, to the localizations of all
global classes. Then for some `a` and some global integral class `X`, `p^a Y − loc X` is
congruent modulo `p^m` to an integral inflated class `infl z`, `z ∈ H²(G_k, ℤ_p[Γ/PT](1))`, for
every `m`.

Proof: some `p^a Y` restricts to zero on `Δ` and its reductions are orthogonal at every level to
the localizations of all classes of geometric degree zero
(`exists_pow_smul_levelDot_cup_eq_zero_of_orthogonal`). By Poitou–Tate at the finite levels
(`exists_localLevelEdgeMod_sub_eq_zero_of_forall_levelDot_cup_eq_zero`), `p^a Y − loc X` has
zero edge classes for an integral global `X` of geometric degree zero, whose localization has
geometric degree zero too, as `Δ → Π_v → Π` is the inclusion of `Δ`. So at each level it is
integrally inflated modulo `p^m`
(`exists_sub_intInflH2_eq_pow_smul_of_localLevelEdgeMod_eq_zero`). -/
theorem exists_sub_intInflH2_eq_pow_smul_of_orthogonal (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (s : AbelianSplitting ρ)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
      (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom g) =
      cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (n : ℕ) (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ)))
    (hP : IsOpen (PartI.affineLevel (tateImageAction ρ) (p ^ n) H : Set (Gamma ρ)))
    [Finite (Gamma ρ ⧸ PartI.affineLevel (tateImageAction ρ) (p ^ n) H)] :
    let π := (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom
    let P := PartI.affineLevel (tateImageAction ρ) (p ^ n) H
    let v := localToGlobal (ρ := ρ) p π k ι
    let M := ratPermRep p s χ P
    let r := (ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (X := TopRep.res v M) (𝟙 _) 2).hom.toLinearMap
    let f := (ContinuousCohomology.map (localToGlobalCont p π k ι
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous) (X := M)
        (Y := TopRep.res v M) (𝟙 _) 2).hom.toLinearMap
    let B := ((dotPairing p s χ P).res v).cup 2 2
    let sp := cohomologySpecialization (X := TopRep.res v (twistPermRep p s χ P))
      (Y := TopRep.res v M) (ratPermCLM p s χ P)
      (fun g φ ↦ ratPermCLM_equivariant p s χ P (v g) φ) 2
    let fZ := (ContinuousCohomology.map (localToGlobalCont p π k ι
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous)
        (X := twistPermRep p s χ P) (Y := TopRep.res v (twistPermRep p s χ P)) (𝟙 _) 2).hom
    ∀ Y, r (sp Y) = 0 → (∀ x, B (sp Y) (f x) = 0) →
      ∃ (a : ℕ) (X : continuousCohomology 2 (twistPermRep p s χ P)), ∀ m : ℕ, ∃ z W,
        (p : ℤ_[p]) ^ a • Y - fZ X - (intInflH2 p s χ π k ι P).hom z = (p : ℤ_[p]) ^ m • W := by
  intro π P v M r f B sp fZ Y hr ho
  have hπc := (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have hloc : Continuous (localOuter p π k ι (ρ := ρ)) :=
    hρ.comp (hπc.comp (Standard.decompHom ι).continuous)
  have := OuterPullback.compactSpace (localOuter p π k ι (ρ := ρ)) hD hloc
  have := OuterPullback.totallyDisconnectedSpace (localOuter p π k ι (ρ := ρ)) hD
  obtain ⟨a, hYa, hcup⟩ := exists_pow_smul_levelDot_cup_eq_zero_of_orthogonal S p k ι hF hg hp
    hpS s χ hρ hχ hπ hcyc hk n H hH hP Y hr ho
  obtain ⟨X, hX, hXe⟩ := exists_localLevelEdgeMod_sub_eq_zero_of_forall_levelDot_cup_eq_zero S p
    k ι hF hg hp hpS s χ hρ hχ hπ hcyc hk n H hH hP _ hYa hcup
  refine ⟨a, X, fun m ↦ ?_⟩
  -- the localization of `X` has geometric degree zero, as `Δ → Π_v → Π` is `Δ → Π`
  have hθ : (localToGlobalCont p π k ι hπc).comp
      (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ))) =
      (OuterPullback.inclHom ρ).comp (ContinuousMonoidHom.id _) :=
    ContinuousMonoidHom.ext fun d ↦ OuterPullback.comap_incl ρ _ d
  have hfZ : ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (X := TopRep.res v (twistPermRep p s χ P)) (𝟙 _) 2 (fZ X) = 0 := by
    have h := congrArg (fun F ↦ F X) (ContinuousCohomology.map_comp
      (localToGlobalCont p π k ι hπc) (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (𝟙 (TopRep.res v (twistPermRep p s χ P))) (𝟙 _) 2)
    simp only [CategoryTheory.comp_apply] at h
    exact h.symm.trans (map_id_eq_zero_of_eq_comp (OuterPullback.inclHom ρ)
      (ContinuousMonoidHom.id _) _ hθ (twistPermRep p s χ P) 2 X hX)
  have hres : ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (X := TopRep.res v (twistPermRep p s χ P)) (𝟙 _) 2 ((p : ℤ_[p]) ^ a • Y - fZ X) = 0 := by
    rw [map_sub, hYa, hfZ, sub_zero]
  exact exists_sub_intInflH2_eq_pow_smul_of_localLevelEdgeMod_eq_zero p s χ π k ι hF hg hρ hχ hπc
    P hP m ((p : ℤ_[p]) ^ a • Y - fZ X) hres (hXe m)

set_option maxHeartbeats 400000 in
/-- **Poitou–Tate on the middle graded piece, for integral classes** (draft §5, splitglobal.tex
l.352–375). `exists_sub_eq_inflH2` for the classes `y = Y ⊗ 1` that come from integral classes
`Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` by specialization (`ratPermCLM`): if such a `y` restricts to zero on
`Δ` and is orthogonal to the localizations of all global classes, then it is the localization of
a global class modulo the image of inflation from `H²(G_k, ℚ_p[Γ/PT](1))`. Every class is
`p^{-a}` times such a `y` (`Standard.exists_pow_smul_eq_cohomologySpecialization`), so this is
`exists_sub_eq_inflH2`.

Proof: by Poitou–Tate at finite levels (`exists_sub_intInflH2_eq_pow_smul_of_orthogonal`), some
`p^a Y − loc X` is congruent modulo every `p^m` to an integral inflated class, so its
specialization `p^a y − loc (X ⊗ 1)` is inflated
(`exists_inflH2_eq_of_forall_sub_intInflH2_eq_pow_smul`). -/
theorem exists_spec_sub_eq_inflH2 (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (s : AbelianSplitting ρ)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
      (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom g) =
      cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (n : ℕ) (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ)))
    (hP : IsOpen (PartI.affineLevel (tateImageAction ρ) (p ^ n) H : Set (Gamma ρ)))
    [Finite (Gamma ρ ⧸ PartI.affineLevel (tateImageAction ρ) (p ^ n) H)] :
    let π := (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom
    let P := PartI.affineLevel (tateImageAction ρ) (p ^ n) H
    let v := localToGlobal (ρ := ρ) p π k ι
    let M := ratPermRep p s χ P
    let r := (ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (X := TopRep.res v M) (𝟙 _) 2).hom.toLinearMap
    let f := (ContinuousCohomology.map (localToGlobalCont p π k ι
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous) (X := M)
        (Y := TopRep.res v M) (𝟙 _) 2).hom.toLinearMap
    let B := ((dotPairing p s χ P).res v).cup 2 2
    let sp := cohomologySpecialization (X := TopRep.res v (twistPermRep p s χ P))
      (Y := TopRep.res v M) (ratPermCLM p s χ P)
      (fun g φ ↦ ratPermCLM_equivariant p s χ P (v g) φ) 2
    ∀ y, (∃ Y, sp Y = y) → r y = 0 → (∀ x, B y (f x) = 0) →
      ∃ x u, y - f x = (inflH2 p s χ π k ι P).hom u := by
  have key := exists_sub_intInflH2_eq_pow_smul_of_orthogonal S p k ι hF hg hp hpS s χ hρ hχ hπ
    hcyc hk n H hH hP
  dsimp only at key ⊢
  rintro y ⟨Y, hY⟩ hr ho
  have hπc := (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous
  obtain ⟨a, X, hX⟩ := key Y (by rw [hY]; exact hr) (by rw [hY]; exact ho)
  obtain ⟨u, hu⟩ := exists_inflH2_eq_of_forall_sub_intInflH2_eq_pow_smul p s χ
    (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom k ι hF hρ hχ hπc _ hP _ hX
  -- specialization commutes with localization
  have hnat := cohomologySpecialization_map (localToGlobalCont p
    (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom k ι hπc)
    (ratPermCLM p s χ (PartI.affineLevel (tateImageAction ρ) (p ^ n) H))
    (fun g φ ↦ ratPermCLM_equivariant p s χ _ g φ) (𝟙 _) (𝟙 _)
    (ratPermCLM p s χ (PartI.affineLevel (tateImageAction ρ) (p ^ n) H))
    (fun g φ ↦ ratPermCLM_equivariant p s χ _ (localToGlobal (ρ := ρ) p
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom k ι g) φ)
    (fun _ ↦ rfl) 2 X
  have hc0 : (p : ℚ_[p]) ^ a ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  refine ⟨((p : ℚ_[p]) ^ a)⁻¹ • cohomologySpecialization
    (ratPermCLM p s χ (PartI.affineLevel (tateImageAction ρ) (p ^ n) H))
    (fun g φ ↦ ratPermCLM_equivariant p s χ _ g φ) 2 X, ((p : ℚ_[p]) ^ a)⁻¹ • u,
    sub_map_inv_smul_eq _ _ hc0 ?_⟩
  refine Eq.trans ?_ hu
  refine Eq.trans ?_ (map_sub _ _ _).symm
  refine congrArg₂ (· - ·) ?_ hnat.symm
  exact (congrArg (fun t ↦ (p : ℚ_[p]) ^ a • t) hY).symm.trans (pow_smul_eq_map_pow_smul _ a Y)

set_option maxHeartbeats 400000 in
/-- **Poitou–Tate on the middle graded piece** (draft §5, splitglobal.tex l.352–375). In the
setting of `exists_global_of_orthogonal`, let `y ∈ H²(Π_v, ℚ_p[Γ/P](1))` restrict to zero on `Δ`
and be orthogonal, for the cup product of the dot product, to the localizations of all global
classes. Then `y` is the localization of a global class modulo the image of inflation from
`H²(G_k, ℚ_p[Γ/PT](1))`, the bottom step of the Hochschild–Serre filtration.

Proof sketch (l.355–375). By Shapiro, the middle graded piece of `y` is a class `ȳ` in
`⊕_{w ∣ v} H¹(L_w, V_p J_n)`, and the cup product of two classes of geometric degree zero is the
sum of the local Tate pairings of their middle pieces. The global classes of geometric degree zero
surject onto `H¹(G_{L,S}, V_p J_n)` (`exists_levelEdgeMod_eq`, G3), compatibly with
localization, so `ȳ` annihilates the image of `H¹(G_{L,S}, V_p J_n)`. Extended by zero to the
other places of `S`, it annihilates the image in `⊕_{w ∈ S} H¹(L_w, V_p J_n)`, which is its own
annihilator by Poitou–Tate duality and the Weil self-duality of `V_p J_n` (J. Neukirch,
A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 8.6.10; J. S. Milne,
*Arithmetic Duality Theorems*, 2nd ed., Chapter I, Theorem 4.10;
`Standard.exists_locTate_eq_nsmul_of_forall_finsum_cycloInv_cup_eq_zero`, #988). So `ȳ` is the
localization of a global class `x` of geometric degree zero, and `y − loc x` has middle piece
zero, so it lies in the image of inflation. Here `k = ℚ_p · K` is the completion at `v ∣ p`.

Proof: some `p^a y` is the specialization of an integral class
(`Standard.exists_pow_smul_eq_cohomologySpecialization`), and `exists_spec_sub_eq_inflH2` applies
to it. -/
theorem exists_sub_eq_inflH2 (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (s : AbelianSplitting ρ)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
      (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom g) =
      cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (n : ℕ) (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ)))
    (hP : IsOpen (PartI.affineLevel (tateImageAction ρ) (p ^ n) H : Set (Gamma ρ)))
    [Finite (Gamma ρ ⧸ PartI.affineLevel (tateImageAction ρ) (p ^ n) H)] :
    let π := (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom
    let P := PartI.affineLevel (tateImageAction ρ) (p ^ n) H
    let v := localToGlobal (ρ := ρ) p π k ι
    let M := ratPermRep p s χ P
    let r := (ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
      (X := TopRep.res v M) (𝟙 _) 2).hom.toLinearMap
    let f := (ContinuousCohomology.map (localToGlobalCont p π k ι
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous) (X := M)
        (Y := TopRep.res v M) (𝟙 _) 2).hom.toLinearMap
    let B := ((dotPairing p s χ P).res v).cup 2 2
    ∀ y, r y = 0 → (∀ x, B y (f x) = 0) →
      ∃ x u, y - f x = (inflH2 p s χ π k ι P).hom u := by
  have key := exists_spec_sub_eq_inflH2 S p k ι hF hg hp hpS s χ hρ hχ hπ hcyc hk n H hH hP
  dsimp only at key ⊢
  intro y hy hyo
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have hloc : Continuous (localOuter p
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom k ι (ρ := ρ)) :=
    hρ.comp ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous.comp
      (Standard.decompHom ι).continuous)
  have hc := OuterPullback.compactSpace _ hD hloc
  obtain ⟨a, Y, hY⟩ := @Standard.exists_pow_smul_eq_cohomologySpecialization p _ _ _ _ _ hc
    (TopRep.res (localToGlobal (ρ := ρ) p
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom k ι)
      (twistPermRep p s χ (PartI.affineLevel (tateImageAction ρ) (p ^ n) H)))
    (TopRep.res (localToGlobal (ρ := ρ) p
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom k ι)
      (ratPermRep p s χ (PartI.affineLevel (tateImageAction ρ) (p ^ n) H)))
    (ratPermCLM p s χ (PartI.affineLevel (tateImageAction ρ) (p ^ n) H))
    (fun g φ ↦ ratPermCLM_equivariant p s χ _ (localToGlobal (ρ := ρ) p
      (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom k ι g) φ)
    (isOpenEmbedding_ratPermCLM p s χ _) (exists_pow_smul_mem_range_ratPermCLM p s χ _) 2 y
  have hc0 : (p : ℚ_[p]) ^ a ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have k1 := key (((p : ℚ_[p]) ^ a) • y) ⟨Y, hY.symm⟩
  have k2 := k1 ((LinearMap.map_smul _ _ _).trans (by rw [hy, smul_zero]))
  obtain ⟨x, u, hxu⟩ := k2 fun x ↦ (LinearMap.map_smul₂ _ _ _ _).trans (by rw [hyo x, smul_zero])
  exact ⟨((p : ℚ_[p]) ^ a)⁻¹ • x, ((p : ℚ_[p]) ^ a)⁻¹ • u, sub_map_inv_smul_eq _ _ hc0 hxu⟩

end GlobalInflation

end SectionConjecture

end
