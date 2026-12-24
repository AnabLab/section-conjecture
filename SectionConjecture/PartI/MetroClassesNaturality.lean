import SectionConjecture.Foundations.HochschildSerreRestriction
import SectionConjecture.PartI.MetroComparisonCompat
import SectionConjecture.PartI.MetroClassesLim

/-!
# Restriction and push-forward of the classes at finite level

Draft §5, `splitglobal.tex` l.156–183. Restricting to the local group and then taking
the norm to the local quotient commutes with the Hochschild–Serre edge map on classes
of geometric degree zero.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre
open scoped Semidirect

section Push

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)
  {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)] [Finite (Gamma ρ ⧸ H')]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))
  (hH' : IsOpen (H' : Set (Gamma ρ)))

/-- The norm on the geometric middle group carries the edge class to the edge class of
the push-forward (draft §5, `splitglobal.tex` l.169–177). -/
theorem levelEdgeMod_push (hc : Subgroup.center D = ⊥)
    (z : continuousCohomology 2 (twistPermRep p s χ H))
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) :
    TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (levelEdgeCoeffsPush p s χ m h hρ hχ hH hH').u.toIntLinearMap
          fun g v ↦ (levelEdgeCoeffsPush p s χ m h hρ hχ hH hH').u_smul g v) 1
        (levelEdgeMod p s χ H hρ hχ hH m z) =
      levelEdgeMod p s χ H' hρ hχ hH' m
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (twistPermPush p s χ h) 2 z) := by
  have hN := (isCompact_iff_compactSpace.mpr (compactSpace_geomKernel ρ)).isClosed
  have hx := reduceH_mem_restrictionKernel p s χ H hc m z hz
  exact (edge_coeffMap hN (levelEdgeCoeffsPush p s χ m h hρ hχ hH hH') hx).symm.trans
    (congrArg _ (levelModPush_reduceH p s χ m h 2 z))

end Push

section Restriction

open TauCeti.ContCohomology

private theorem restrictScalarsInt_map_symm {k : Type} [CommRing k] [TopologicalSpace k]
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X : TopRep.{0} k G}
    {Y : TopRep.{0} k H} (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (n : ℕ) (z : continuousCohomology n X) :
    ContinuousCohomology.map φ (TopRep.resRestrictScalarsIntMap (φ : H →* G) f) n
        ((restrictScalarsIntEquiv X n).symm z) =
      (restrictScalarsIntEquiv Y n).symm (ContinuousCohomology.map φ f n z) := by
  apply (restrictScalarsIntEquiv Y n).injective
  rw [AddEquiv.apply_symm_apply, restrictScalarsIntEquiv_apply]
  have h := congrArg (fun F ↦ F ((restrictScalarsIntEquiv X n).symm z))
    (map_comp_restrictScalarsIntIso_hom_of_hom φ f n)
  simp only [CategoryTheory.comp_apply] at h
  refine h.trans ?_
  change (ContinuousCohomology.map φ f n) ((restrictScalarsIntEquiv X n)
    ((restrictScalarsIntEquiv X n).symm z)) = _
  rw [AddEquiv.apply_symm_apply]

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ι : H →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ) (q : ℕ)

omit [CompactSpace D] in
/-- The arithmetic quotient map `Π_v / Δ → Π / Δ` induced by restriction. -/
def quotientGeomKernelComap :
    (OuterPullback (ρ.comp ι) ⧸ geomKernel (ρ.comp ι)) →ₜ* (OuterPullback ρ ⧸ geomKernel ρ) where
  toMonoidHom := QuotientGroup.map _ _ (OuterPullback.comapHom ρ ι hι).toMonoidHom
    (fun x hx ↦ comapHom_mem_geomKernel ι hι ⟨x, hx⟩)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk (geomKernel (ρ.comp ι))).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp (OuterPullback.comapHom ρ ι hι).continuous)

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- The map of arithmetic quotients corresponds to `ι` under the identifications
`Π_v / Δ ≃ H` and `Π / Δ ≃ G`. This is the square used to restrict a Tate system. -/
theorem quotientGeomKernelComap_toQuotientGeomKernel [CompactSpace (OuterPullback ρ)]
    [CompactSpace (OuterPullback (ρ.comp ι))] [T2Space H] [T2Space G] (x : H) :
    quotientGeomKernelComap (ρ := ρ) ι hι (toQuotientGeomKernel (ρ.comp ι) x) =
      toQuotientGeomKernel ρ (ι x) := by
  have he (y : OuterPullback (ρ.comp ι) ⧸ geomKernel (ρ.comp ι)) :
      quotientGeomKernelEquiv ρ (quotientGeomKernelComap ι hι y) =
        ι (quotientGeomKernelEquiv (ρ.comp ι) y) := by
    induction y using QuotientGroup.induction_on with
    | H g => exact OuterPullback.proj_comap ρ ι g
  apply (quotientGeomKernelEquiv ρ).injective
  rw [he]
  change ι (quotientGeomKernelEquiv (ρ.comp ι) ((quotientGeomKernelEquiv (ρ.comp ι)).symm x)) =
    quotientGeomKernelEquiv ρ ((quotientGeomKernelEquiv ρ).symm (ι x))
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

private theorem map_eq_zero_of_res_eq_zero {k : Type} [CommRing k] [TopologicalSpace k]
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X : TopRep.{0} k G}
    {Y : TopRep.{0} k H} (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (n : ℕ) (z : continuousCohomology n X)
    (hz : ContinuousCohomology.map φ (𝟙 _) n z = 0) :
    ContinuousCohomology.map φ f n z = 0 := by
  have h := congrArg (fun F ↦ F z) (ContinuousCohomology.map_comp φ
    (ContinuousMonoidHom.id H) (𝟙 (TopRep.res (φ : H →* G) X)) f n)
  rw [CategoryTheory.comp_apply, hz, map_zero] at h
  exact h

omit [CompactSpace D] in
/-- Restricting to `Π_v` preserves geometric degree zero, so the local edge can be
pushed forward to the quotient of the local cover (draft §5, l.174–177). -/
theorem resLevelPull_geom_eq_zero (z : continuousCohomology 2 (twistPermRep p s χ (gammaLevel ρ q)))
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) :
    ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ι)) (𝟙 _) 2
      (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι)
        (resLevelPull ι hι p s χ q) 2 z) = 0 := by
  rw [← CategoryTheory.comp_apply, ← ContinuousCohomology.map_comp]
  apply map_eq_zero_of_res_eq_zero
  have h : (OuterPullback.comapHom ρ ι hι).comp (OuterPullback.inclHom (ρ.comp ι)) =
      OuterPullback.inclHom ρ := by
    ext d : 1
    exact OuterPullback.comap_incl ρ ι d
  rw [h]
  exact hz

variable (m : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
  [Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) q)]

omit [CompactSpace D] in
/-- Reduction modulo `p^m` commutes with restriction from `Π` to `Π_v`. -/
theorem levelModRes_reduceH (n : ℕ)
    (z : continuousCohomology n (twistPermRep p s χ (gammaLevel ρ q))) :
    ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι)
        (ofDiscreteModulePair _ (levelModRes ι hι p s χ q m).toIntLinearMap
          (levelModRes_smul ι hι p s χ q m)) n (reduceH p s χ (gammaLevel ρ q) m n z) =
      reduceH p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m n
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (resLevelPull ι hι p s χ q) n z) := by
  rw [reduceH, reduceH, ← restrictScalarsInt_map_symm]
  exact (ConcreteCategory.congr_hom (TauCeti.ContinuousCohomology.map_comp_coeffMap
    (OuterPullback.comapHom ρ ι hι) (TopRep.resRestrictScalarsIntMap _ (resLevelPull ι hι p s χ q))
    (ofDiscreteModulePair _ (levelModRes ι hι p s χ q m).toIntLinearMap
      (levelModRes_smul ι hι p s χ q m))
    (levelReduce p s χ (gammaLevel ρ q) m)
    (levelReduce p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m) rfl n) _).symm

variable (hρ : Continuous ρ) (hχ : Continuous χ)
  (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))
  (hqv : IsOpen (gammaLevel (ρ.comp ι) q : Set (Gamma (ρ.comp ι))))

private theorem canonical_e_apply {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] [CompactSpace N]
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (z : H1 N M) :
    (EdgeCoefficients.canonical N M).e (explicitH1AddEquivContinuousCohomology N M z) =
      CanonicalV.equiv N M z :=
  congrArg (CanonicalV.equiv N M) ((explicitH1AddEquivContinuousCohomology N M).symm_apply_apply z)

private theorem levelEdgeCoeffsRes_comm
    (x : H1 (geomKernel ρ) (levelEdgeCoeffs p s χ (gammaLevel ρ q) m hρ hχ hq).M) :
    levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv
        ((levelEdgeCoeffs p s χ (gammaLevel ρ q) m hρ hχ hq).e
          (explicitH1AddEquivContinuousCohomology _ _ x)) =
      (levelEdgeCoeffs p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m
        (hρ.comp hι) (hχ.comp hι) hqv).e
        (explicitH1AddEquivContinuousCohomology _ _
          (explicitMap1 (geomKernel ρ) (levelEdgeCoeffs p s χ (gammaLevel ρ q) m hρ hχ hq).M
            (geomKernel (ρ.comp ι)) (levelEdgeCoeffs p (s.comap ι hι) (χ.comp ι)
              (gammaLevel (ρ.comp ι) q) m (hρ.comp hι) (hχ.comp hι) hqv).M
            (geomKernelComap ι hι) (levelModRes ι hι p s χ q m) continuous_of_discreteTopology
            (fun g φ ↦ levelModRes_smul ι hι p s χ q m g φ) x)) := by
  have := LevelMod.continuousSMul p s χ (gammaLevel ρ q) m hρ hχ hq
  have := LevelMod.continuousSMul p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m
    (hρ.comp hι) (hχ.comp hι) hqv
  have := compactSpace_geomKernel ρ
  have := compactSpace_geomKernel (ρ.comp ι)
  have he := canonical_e_apply (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ q) m)
  have he' := canonical_e_apply (geomKernel (ρ.comp ι))
    (LevelMod p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m)
  refine (congrArg (levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv) (he x)).trans ?_
  exact (he' (levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv x)).symm

/-- The restriction on geometric `H¹` is equivariant for the map of arithmetic quotients. -/
theorem levelEdgeCoeffsRes_smul (a : OuterPullback (ρ.comp ι) ⧸ geomKernel (ρ.comp ι))
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ q) m hρ hχ hq).V) :
    levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv (quotientGeomKernelComap ι hι a • v) =
      a • levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv v := by
  have := LevelMod.continuousSMul p s χ (gammaLevel ρ q) m hρ hχ hq
  have := LevelMod.continuousSMul p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m
    (hρ.comp hι) (hχ.comp hι) hqv
  induction a using QuotientGroup.induction_on with
  | H g =>
    have h := explicitMap1_conj (OuterPullback.comapHom ρ ι hι) (geomKernelComap ι hι)
      (fun _ ↦ rfl) (levelModRes ι hι p s χ q m) (levelModRes_smul ι hι p s χ q m)
      (fun n z ↦ levelModRes_smul ι hι p s χ q m n z) g
    exact h v

variable [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)] [CompactSpace (OuterPullback (ρ.comp ι))]

/-- Restricting the edge class to the local arithmetic quotient gives the edge of the
restricted class (draft §5, `splitglobal.tex` l.174–183). -/
theorem levelEdgeMod_res (hc : Subgroup.center D = ⊥)
    (z : continuousCohomology 2 (twistPermRep p s χ (gammaLevel ρ q)))
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) :
    ContinuousCohomology.map (quotientGeomKernelComap ι hι)
        (ofDiscreteModulePair _ (levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv).toIntLinearMap
          (levelEdgeCoeffsRes_smul ι hι p s χ q m hρ hχ hq hqv)) 1
        (levelEdgeMod p s χ (gammaLevel ρ q) hρ hχ hq m z) =
      levelEdgeMod p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) (hρ.comp hι)
        (hχ.comp hι) hqv m (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι)
          (resLevelPull ι hι p s χ q) 2 z) := by
  have hN := (isCompact_iff_compactSpace.mpr (compactSpace_geomKernel ρ)).isClosed
  have hx := reduceH_mem_restrictionKernel p s χ (gammaLevel ρ q) hc m z hz
  refine (map_edge (C := levelEdgeCoeffs p s χ (gammaLevel ρ q) m hρ hχ hq)
    (B := levelEdgeCoeffs p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m
      (hρ.comp hι) (hχ.comp hι) hqv)
    (OuterPullback.comapHom ρ ι hι) (geomKernelComap ι hι) (quotientGeomKernelComap ι hι)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (levelModRes ι hι p s χ q m) (levelModRes_smul ι hι p s χ q m)
    (levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv)
    (levelEdgeCoeffsRes_smul ι hι p s χ q m hρ hχ hq hqv)
    (levelEdgeCoeffsRes_comm ι hι p s χ q m hρ hχ hq hqv) hN hx).trans ?_
  exact congrArg (edge _) (levelModRes_reduceH ι hι p s χ q m 2 z)

end Restriction

end SectionConjecture
