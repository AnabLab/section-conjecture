import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.PartI.AbelianCovers
import SectionConjecture.PartI.HermiteMinkowski
import SectionConjecture.PartI.CurveRestriction
import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Standard.InertiaSpecialization
import SectionConjecture.Standard.SurfaceGroupRegular

/-!
# The descended extension `Π` of `G_{K,S}`

Item B11 of the Theorem 5.1 work list (#557, #593). Draft §5, `splitglobal.tex` l.88–108:
"The extension of `G_K` with kernel `Δ` descends to an extension `Π` of `G_{K,S}` with that
kernel. […] A geometric pro-`p` surface group of genus at least two has trivial center. […] By
conjugation the desired extension is the pullback of `Aut Δ → Out Δ`. […] Outside `S` this outer
action is unramified by prime-to-residue-characteristic specialization [SGA 1, Exp. X]."

* `center_geomProP_eq_bot`: `Δ` has trivial centre (standard result). With
  `OuterPullback.incl_injective` this makes `Δ` the kernel of `Π → G_{K,S}`
  (`injective_incl_outerGalS`).
* `outerGK`: the outer action of `π₁(X)` on `Δ` factors through `G_K`, because `Δ_X` acts by
  inner automorphisms.
* `outerGK_inertia`: at a place of `K̄` with residue characteristic `≠ p` over a place of good
  reduction of `X`, inertia acts on `Δ` by inner automorphisms (standard result).
* `ramKernel_le_ker_outerGK` and `outerGalS`: for `S ∋ p` containing the residue
  characteristics of the places of bad reduction, the outer action of `G_K` factors through
  `G_{K,S}`. `outerGalS` takes the containment as an argument, so that it depends on no goal.
  The group `Π` of the draft is `DescendedGroup p (outerGalS …)`, and `toDescended` with
  `r = mk ∘ pi1Res` maps `π₁(X)` to it.

The places of `K` are given by valuation subrings `W` of `K̄`, through `W ∩ K`, as in
`ramKernel`.
-/

noncomputable section

namespace SectionConjecture

open TauCeti AlgebraicGeometry CategoryTheory
open PartI (GalS ramKernel)

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **Pro-`p` surface groups of genus at least two have trivial centre** (draft §5,
splitglobal.tex l.92–102). A nontrivial central element survives in a finite quotient and acts
trivially on the rational first homology of the corresponding open subgroup, which contains the
regular representation of the quotient. -/
theorem center_geomProP_eq_bot [CharZero K] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (p : ℕ) [Fact p.Prime] : Subgroup.center (GeomProP K F p) = ⊥ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  refine (Subgroup.eq_bot_iff_forall _).mpr fun z hz => ?_
  by_contra hz1
  -- `Δ` is profinite, so some open normal subgroup `U` avoids `z`.
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := z)) (Set.mem_compl_singleton_iff.mpr (Ne.symm hz1))
  -- The class of the central element `z` acts trivially on `U^ab`.
  have hact (y : TopologicalAbelianization U.toSubgroup) :
      (z : GeomProP K F p ⧸ U.toSubgroup) • y = y := by
    induction y using QuotientGroup.induction_on with | H u => ?_
    have hu : MulAut.conjNormal z u = u := Subtype.ext <| by
      rw [MulAut.conjNormal_apply, ← Subgroup.mem_center_iff.mp hz u, mul_inv_cancel_right]
    rw [TopologicalAbelianization.mk_smul_mk, hu]
  -- But `U^ab` contains `2g - 2 > 0` copies of the regular representation of `Δ ⧸ U`.
  obtain ⟨x, hx⟩ := Standard.exists_linearIndependent_smul_geomProP hF p U.toSubgroup
    U.toOpenSubgroup.isOpen
  obtain ⟨i⟩ : Nonempty (Fin (2 * genus K F - 2)) := ⟨⟨0, by omega⟩⟩
  have heq : Additive.ofMul ((z : GeomProP K F p ⧸ U.toSubgroup) • x i) =
      Additive.ofMul ((1 : GeomProP K F p ⧸ U.toSubgroup) • x i) := by
    rw [hact, one_smul]
  have h : (z : GeomProP K F p ⧸ U.toSubgroup) = 1 := congrArg Prod.snd <|
    hx.injective (a₁ := (i, (z : GeomProP K F p ⧸ U.toSubgroup))) (a₂ := (i, 1)) heq
  exact Set.mem_compl_singleton_iff.mp (hU ((QuotientGroup.eq_one_iff z).mp h)) rfl

theorem surjective_pi1Res [CharZero K] (hF : IsCurveFunctionField K F) :
    Function.Surjective (pi1Res K F) := by
  intro g
  obtain ⟨σ, rfl⟩ := surjective_res_of_curve hF g
  exact ⟨σ, rfl⟩

/-- Restriction to the constants `π₁(X) → G_K` is a quotient map. -/
theorem isQuotientMap_pi1Res [CharZero K] (hF : IsCurveFunctionField K F) :
    Topology.IsQuotientMap (pi1Res K F) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := compactSpace_pi1 K F
  have : T2Space (GK K F) := krullTopology_t2
  exact continuous_pi1Res.isClosedMap.isQuotientMap continuous_pi1Res
    (surjective_pi1Res hF)

/-- **The outer action of `G_K` on `Δ`** (draft §5, splitglobal.tex l.103–108): `π₁(X)` acts on
`Δ` by conjugation, and `Δ_X` by inner automorphisms. -/
def outerGK [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ) :
    GK K F →* ContinuousOut (GeomProP K F p) :=
  (pi1Res K F).liftOfRightInverse (Function.surjInv (surjective_pi1Res hF))
    (Function.rightInverse_surjInv _)
    ⟨outerPi1 K F p, fun d hd => outerPi1_of_mem K F p ⟨d, hd⟩⟩

@[simp]
theorem outerGK_pi1Res [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ) (x : Pi1 K F) :
    outerGK hF p (pi1Res K F x) = outerPi1 K F p x :=
  (pi1Res K F).liftOfRightInverse_comp_apply _ _ _ x

theorem outerGK_comp [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ) :
    (outerGK hF p).comp (pi1Res K F) = outerPi1 K F p :=
  MonoidHom.ext (outerGK_pi1Res hF p)

theorem continuous_outerGK [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ) :
    Continuous (outerGK hF p) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  refine (isQuotientMap_pi1Res hF).continuous_iff.mpr ?_
  have h : ⇑(outerGK hF p) ∘ ⇑(pi1Res K F) = ⇑(outerPi1 K F p) :=
    funext (outerGK_pi1Res hF p)
  rw [h]
  exact continuous_outerPi1 K F p

/-- **The outer action is unramified at good places of residue characteristic `≠ p`** (draft §5,
splitglobal.tex l.103–106; A. Grothendieck, *SGA 1*, Exp. X, Thm 3.8 and Cor 3.9). If `X` has
good reduction at `W ∩ K` and the residue characteristic of `W` is not `p`, the inertia group of
`W` acts on the geometric pro-`p` fundamental group by inner automorphisms: `Δ` is the pro-`p`
fundamental group of the geometric special fibre, on which inertia acts trivially. Here `X` is a
model of `F`, with `ηX` the inclusion of its generic point. -/
theorem outerGK_inertia [NumberField K] (hF : IsCurveFunctionField K F) (p : ℕ) [Fact p.Prime]
    (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver) (hflat : Flat ηX.left)
    (hmono : Mono ηX.left) (W : ValuationSubring (Kbar K F))
    (hW : ringChar (IsLocalRing.ResidueField W) ≠ p)
    (hgood : X.HasGoodReduction (W.comap (algebraMap K (Kbar K F))))
    (τ : W.decompositionSubgroup K) (hτ : τ ∈ ValuationSubring.inertiaSubgroup K W) :
    outerGK hF p (τ : GK K F) = 1 := by
  obtain ⟨r, -, hr⟩ :=
    Standard.exists_retraction_inertiaPreimage hF p X ηX hflat hmono W hW hgood
  obtain ⟨x, hx⟩ := surjective_pi1Res hF (τ : GK K F)
  have hxD : x ∈ Standard.inertiaPreimage K F W := ⟨τ, hτ, hx.symm⟩
  obtain ⟨d, hd⟩ := geomProPMk_surjective K F p (r ⟨x, hxD⟩)
  have hle := Standard.ker_pi1Res_le_inertiaPreimage (K := K) (F := F) W
  -- `y = x d⁻¹` lifts `τ` and lies in the kernel of the retraction.
  set y : Standard.inertiaPreimage K F W := ⟨x, hxD⟩ * (Subgroup.inclusion hle d)⁻¹
  have hry : r y = 1 := by simp [y, hr, hd]
  have hy : pi1Res K F (y : Pi1 K F) = τ := by simp [y, hx, MonoidHom.mem_ker.mp d.2]
  have hconj : conjAut K F p (y : Pi1 K F) = 1 := by
    ext z
    obtain ⟨e, rfl⟩ := geomProPMk_surjective K F p z
    rw [conjAut_mk, ContinuousAut.one_apply, ← hr, ← hr]
    have : Subgroup.inclusion hle (conjGeom K F y e) =
        y * Subgroup.inclusion hle e * y⁻¹ := Subtype.ext rfl
    rw [this, map_mul, map_mul, map_inv, hry]
    simp
  rw [← hy, outerGK_pi1Res]
  simp [outerPi1, hconj]

/-- The inertia groups outside `S` act on `Δ` by inner automorphisms, when `p ∈ S` and `X` has
good reduction at the places whose residue characteristic is not in `S`. -/
theorem ramKernel_le_ker_outerGK [NumberField K] (hF : IsCurveFunctionField K F) (p : ℕ)
    [Fact p.Prime] (hfg : IsTopologicallyFinitelyGenerated (pi1Res K F).ker)
    (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver) (hflat : Flat ηX.left)
    (hmono : Mono ηX.left) (S : Set ℕ) (hpS : p ∈ S)
    (hgood : ∀ W : ValuationSubring (Kbar K F), ringChar (IsLocalRing.ResidueField W) ∉ S →
      X.HasGoodReduction (W.comap (algebraMap K (Kbar K F)))) :
    ramKernel K (Kbar K F) S ≤ (outerGK hF p).ker := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (ContinuousOut (GeomProP K F p)) :=
    ContinuousOut.t2Space (isTopologicallyFinitelyGenerated_geomProP K F p hfg)
  have hcl : IsClosed ((outerGK hF p).ker : Set (GK K F)) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage (continuous_outerGK hF p)
  refine Subgroup.topologicalClosure_minimal _ ?_ hcl
  refine Subgroup.normalClosure_le_normal ?_
  rintro σ ⟨W, hW, τ, hτ, rfl⟩
  exact outerGK_inertia hF p X ηX hflat hmono W (fun h => hW (h ▸ hpS)) (hgood W hW) τ hτ

/-- **The outer action of `G_{K,S}` on `Δ`** (draft §5, splitglobal.tex l.103–106): the descent
of `outerGK` along `G_K → G_{K,S}`, given that the inertia groups outside `S` act by inner
automorphisms. `ramKernel_le_ker_outerGK` gives this for `S ∋ p` containing the residue
characteristics of the places of bad reduction. The descended extension `Π` of the draft is
`DescendedGroup p (outerGalS hF p S h)`. -/
def outerGalS [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ) (S : Set ℕ)
    (h : ramKernel K (Kbar K F) S ≤ (outerGK hF p).ker) :
    GalS K (Kbar K F) S →* ContinuousOut (GeomProP K F p) :=
  QuotientGroup.lift _ (outerGK hF p) h

section OuterGalS

variable [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ) (S : Set ℕ)
  (h : ramKernel K (Kbar K F) S ≤ (outerGK hF p).ker)

@[simp]
theorem outerGalS_mk (g : GK K F) :
    outerGalS hF p S h (g : GalS K (Kbar K F) S) = outerGK hF p g :=
  rfl

/-- The outer action of `π₁(X)` on `Δ` descends to `outerGalS` along `π₁(X) → G_{K,S}`, so
`toDescended` gives the map `π₁(X) → Π`. -/
theorem outerGalS_comp :
    (outerGalS hF p S h).comp
      ((QuotientGroup.mk' (ramKernel K (Kbar K F) S)).comp (pi1Res K F)) = outerPi1 K F p :=
  MonoidHom.ext (outerGK_pi1Res hF p)

theorem continuous_outerGalS : Continuous (outerGalS hF p S h) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_outerGK hF p)

/-- `Δ` is the kernel of `Π → G_{K,S}`: it injects into `Π` (draft §5, splitglobal.tex
l.92–104). -/
theorem injective_incl_outerGalS (hg : 2 ≤ genus K F) [Fact p.Prime] :
    Function.Injective (OuterPullback.incl (outerGalS hF p S h)) :=
  OuterPullback.incl_injective _ (center_geomProP_eq_bot hF hg p)

end OuterGalS

end SectionConjecture
