import SectionConjecture.PartI.MetroClassesNaturality
import SectionConjecture.PartI.MetroTowerChain
import SectionConjecture.PartI.GammaCoordinates
import SectionConjecture.PartI.KummerCostClasses
import SectionConjecture.PartI.SplitFactor
import SectionConjecture.Standard.KummerBaseChange
import SectionConjecture.Standard.KummerNaturality

/-!
# Theorem 5.1: restriction and push-forward of the classes

Ingredients of the proof of Theorem 5.1 (`metrotower`, draft §5, `manuscript/splitglobal.tex`
l.174–183 and l.559–595), in `PartI/MetroTowerProof.lean`:

* `localPushRes` and `levelEdgeMod_localPush`: restricting a system at the level `T/p^n` to `Π_v`
  and pushing it to `T_{b,n}`;
* `tateRepGlobalToLocal` and `isTateClassZ_localPush_res`: the local class of the restricted
  system;
* `coeffMap_kummer_localPush`: Kummer classes are compatible with this push-forward;
* `pow_smul_lam_mem` and `pow_smul_Ln_mem`: the core of the level estimate,
  `p^{h₀ + f} L_n x ∈ span λ'(κ(i_n S)) + p^{s-1} R` for the new vectors `x` whose class `c_{n,x}`
  localizes into the Kummer image.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre SplitLocal LocalCover
  Standard Standard.KummerNaturality Standard.KummerBaseChange
open scoped Semidirect Pointwise

local notation "k̄" => AlgebraicClosure

section EdgeRes

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ι : H →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ) {L : Subgroup (TopologicalAbelianization D)}
  (hL : IsImageStable (ρ.comp ι) L) (b n : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
  [Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))]
  [Finite (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n)]
  (hρ : Continuous ρ) (hχ : Continuous χ)
  (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)))
  (hqv : IsOpen (gammaLevel (ρ.comp ι) (p ^ n) : Set (Gamma (ρ.comp ι))))
  (hH : IsOpen (localLevel (ρ.comp ι) p hL b n : Set (Gamma (ρ.comp ι))))
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)] [CompactSpace (OuterPullback (ρ.comp ι))]
  [TotallyDisconnectedSpace (OuterPullback (ρ.comp ι))] [T2Space (OuterPullback (ρ.comp ι))]

/-- The system obtained from a system `Y` at the level `T/p^n` by restricting it to `Π_v` and
pushing it to `T_{b,n}` (draft §5, l.174–177). -/
def localPushRes (Y : ∀ m, LevelEdgeH p s χ (gammaLevel ρ (p ^ n)) hρ hχ hq m) (m : ℕ) :
    LevelEdgeH p (s.comap ι hι) (χ.comp ι) (localLevel (ρ.comp ι) p hL b n) (hρ.comp hι)
      (hχ.comp hι) hH m :=
  TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap (levelEdgeCoeffsPush p (s.comap ι hι) (χ.comp ι) m
      (gammaLevel_le_localLevel hL b n) (hρ.comp hι) (hχ.comp hι) hqv hH).u.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsPush p (s.comap ι hι) (χ.comp ι) m
        (gammaLevel_le_localLevel hL b n) (hρ.comp hι) (hχ.comp hι) hqv hH).u_smul g v) 1
    (ContinuousCohomology.map (quotientGeomKernelComap ι hι)
      (ofDiscreteModulePair _
        (levelEdgeCoeffsRes ι hι p s χ (p ^ n) m hρ hχ hq hqv).toIntLinearMap
        (levelEdgeCoeffsRes_smul ι hι p s χ (p ^ n) m hρ hχ hq hqv)) 1 (Y m))

/-- **Restriction and push-forward of the edge classes** (draft §5, l.174–177): for a class `z` of
geometric degree zero and a centre-free `Δ`, restricting the edge class of `z` at the level `T/p^n`
to `Π_v` and pushing it to `T_{b,n}` gives the edge class of `π_{n,*} res z`, the class in
Lemma 5.4 (`splitfactor`). -/
theorem levelEdgeMod_localPush (hc : Subgroup.center D = ⊥) (m : ℕ)
    (z : continuousCohomology 2 (twistPermRep p s χ (gammaLevel ρ (p ^ n))))
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) :
    TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (levelEdgeCoeffsPush p (s.comap ι hι) (χ.comp ι) m
          (gammaLevel_le_localLevel hL b n) (hρ.comp hι) (hχ.comp hι) hqv hH).u.toIntLinearMap
          fun g v ↦ (levelEdgeCoeffsPush p (s.comap ι hι) (χ.comp ι) m
            (gammaLevel_le_localLevel hL b n) (hρ.comp hι) (hχ.comp hι) hqv hH).u_smul g v) 1
      (ContinuousCohomology.map (quotientGeomKernelComap ι hι)
        (ofDiscreteModulePair _
          (levelEdgeCoeffsRes ι hι p s χ (p ^ n) m hρ hχ hq hqv).toIntLinearMap
          (levelEdgeCoeffsRes_smul ι hι p s χ (p ^ n) m hρ hχ hq hqv)) 1
        (levelEdgeMod p s χ (gammaLevel ρ (p ^ n)) hρ hχ hq m z)) =
      levelEdgeMod p (s.comap ι hι) (χ.comp ι) (localLevel (ρ.comp ι) p hL b n) (hρ.comp hι)
        (hχ.comp hι) hH m (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι)
          (localPush hι s χ hL b n) 2 z) := by
  rw [levelEdgeMod_res (ι := ι) (hι := hι) (m := m) (hρ := hρ) (hχ := hχ) (hq := hq)
      (hqv := hqv) (hc := hc) (z := z) (hz := hz),
    levelEdgeMod_push (m := m) (h := gammaLevel_le_localLevel hL b n) (hρ := hρ.comp hι)
      (hχ := hχ.comp hι) (hH := hqv) (hH' := hH) (hc := hc)
      (hz := resLevelPull_geom_eq_zero (ι := ι) (hι := hι) (z := z) (hz := hz))]
  congr 1
  exact (ConcreteCategory.congr_hom (ContinuousCohomology.map_comp (OuterPullback.comapHom ρ ι hι)
    (ContinuousMonoidHom.id _) (resLevelPull ι hι p s χ (p ^ n))
    (twistPermPush p (s.comap ι hι) (χ.comp ι) (gammaLevel_le_localLevel hL b n)) 2) z).symm

end EdgeRes

theorem padicInt_pow_smul_eq_nsmul {p : ℕ} [Fact p.Prime] {R : Type} [AddCommGroup R]
    [Module ℤ_[p] R] (f : ℕ) (v : R) : (p : ℤ_[p]) ^ f • v = (p ^ f : ℕ) • v := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]

section TateRes

/-- `A(f ∘ g) = A(f) ∘ A(g)` on points. -/
theorem _root_.SAV.AbVar.map_map {K₀ : Type} [Field K₀] (A : SAV.AbVar K₀) {R S T : Type}
    [CommRing R] [Algebra K₀ R] [CommRing S] [Algebra K₀ S] [CommRing T] [Algebra K₀ T]
    (f : S →ₐ[K₀] T) (g : R →ₐ[K₀] S) (P : A.Point R) :
    A.map f (A.map g P) = A.map (f.comp g) P := by
  change Additive.ofMul (SAV.specMap f ≫ SAV.specMap g ≫ Additive.toMul P) =
    Additive.ofMul (SAV.specMap (f.comp g) ≫ Additive.toMul P)
  rw [SAV.specMap_comp, Category.assoc]

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] {𝒞 : CoverTower f p}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} {s : AbelianSplitting ρ} {χ : G →* ℤ_[p]ˣ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] {hρ : Continuous ρ} {hχ : Continuous χ}
  {hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))}
  {r : Pi1 K F →* OuterPullback ρ} {ι : Kbar K F ≃ₐ[K] k̄ K}
  {k : Type} [Field k] [CharZero k] [Algebra K k] {ιG : Field.absoluteGaloisGroup k →* G}
  {hιc : Continuous ιG}
  {L W : Subgroup (TopologicalAbelianization (GeomProP K F p))}
  {hL : IsImageStable (ρ.comp ιG) L} {hW : IsImageStable (ρ.comp ιG) W} {b : ℕ}
  [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaLevel (ρ.comp ιG) (p ^ n))]
  [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
  [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
    (isImageStable_bnwSubgroup hL hW b n))]
  {hqv : ∀ n : ℕ, IsOpen (gammaLevel (ρ.comp ιG) (p ^ n) : Set (Gamma (ρ.comp ιG)))}
  {hH : ∀ n : ℕ, IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG)))}
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k} {O : ValuationSubring k}
  {𝒢 : GoodModels 𝒥 z O} {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {W' : Submodule ℤ_[p] (tate 𝒥 Ω p)}
  {qZ : ∀ n : ℕ, ZQuotient 𝒥 z 𝒢 Ω hV p b n} {𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem}
  {Cn : ℕ → SmoothProjCurve k} {isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover 𝒥 z (p ^ n)}
  {𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem}

variable (𝒞 k p) in
/-- `T_pJ_n(k̄) → T_pJ_{C_n}(k̄)`: base change of `J_n` to `k`, then the norm along
`φ : C_{n,k} ≅ C_n`; levelwise this is `globalToLocalPoint` after `ι_K`. -/
def tateRepGlobalToLocal (n : ℕ) {C : SmoothProjCurve k}
    (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver) (𝒥C : C.AbelJacobiSystem) :
    tateRep (ofTC (𝒞.𝒥 n).J) k p ⟶ tateRep (ofTC 𝒥C.J) k p :=
  tateRepBaseChange (k := k) (ofTC (𝒞.𝒥 n).J) k p ≫
    tateRepHom k p (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom)

omit [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
    (isImageStable_bnwSubgroup hL hW b n))] in
set_option maxHeartbeats 400000 in
/-- **The local class of the restricted system** (draft §5, l.174–183): if `c` is the class of the
global system `Y` at the level `T/p^n`, then for the isomorphism `φ` of a compatible local
comparison, the class of the system obtained by restricting `Y` to `Π_v` and pushing it to
`T_{b,n}` is the image of `loc_v c` under `T_pJ_n → T_pJ_{C_n} → T_pJ'_n`. -/
theorem isTateClassZ_localPush_res
    (ℒ : LocalLevelComparison (s.comap ιG hιc) (χ.comp ιG) hW (hρ.comp hιc) (hχ.comp hιc) hqv hH
      W' qZ 𝒥Z isoC 𝒥C)
    (𝓛 : LevelComparison 𝒞 s χ hρ hχ hq r ι) (ιv : Kbar K F →ₐ[K] k̄ k)
    (hcomp : ℒ.IsCompatible 𝓛 (ιv.comp ι.symm.toAlgHom))
    (π : GK K F →* G) (hπc : Continuous π) (hιG : ιG = π.comp (decompHom ιv).toMonoidHom)
    [T2Space G] [CompactSpace (OuterPullback ρ)] [CompactSpace (OuterPullback (ρ.comp ιG))]
    (n : ℕ) {c : continuousCohomology 1 (globalTateRep (ofTC (𝒞.𝒥 n).J) (Kbar K F) p)}
    {Y : levelEdgeSystem p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n)}
    (hY : 𝓛.IsTateClass ((toQuotientGeomKernel ρ).comp ⟨π, hπc⟩) n c Y) :
    ∃ φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ (Cn n).toOver,
      ∃ hmem : localPushRes ιG hιc p s χ hL b n hρ hχ (hq n) (hqv n) (hH n)
          (Y : ∀ m, LevelEdgeH p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n) m) ∈
          levelEdgeSystem p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n)
            (hρ.comp hιc) (hχ.comp hιc) (hH n),
        ℒ.IsTateClassZ n (TauCeti.ContinuousCohomology.coeffMap
          (tateRepGlobalToLocal p 𝒞 k n φ (𝒥C n) ≫
            tateRepHom k p ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π))) 1
          (locTate ιv 1 c)) ⟨_, hmem⟩ := by
  obtain ⟨φ, hφ⟩ := hcomp n
  have : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  have hιι : (ιv.comp ι.symm.toAlgHom).comp ι.toAlgHom = ιv :=
    AlgHom.ext fun x ↦ by simp
  have hA := IsTateSystemClass.map hY (a := decompHom ιv) (b := quotientGeomKernelComap ιG hιc)
    (g' := toQuotientGeomKernel (ρ.comp ιG))
    (fun σ ↦ by
      rw [quotientGeomKernelComap_toQuotientGeomKernel]
      change toQuotientGeomKernel ρ (π (decompHom ιv σ)) = _
      congr 1
      rw [hιG]
      rfl)
    (continuous_tateRep _ k p) (ℒ.eC n) (fun m ↦ TateModule.proj m)
    (tateComparison ιv ≫ tateRepGlobalToLocal p 𝒞 k n φ (𝒥C n))
    (fun m ↦ ofDiscreteModulePair _
      (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n)).toIntLinearMap
      (levelEdgeCoeffsRes_smul ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n)))
    (fun m t x hx ↦ by
      change ℒ.eC n m (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n) x) = _
      rw [hφ m x, hx]
      apply Subtype.ext
      change AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward (𝒥C n) φ.hom) (k̄ k)
          (AV.toBaseChange (k := k) (ofTC (𝒞.𝒥 n).J) ((ofTC (𝒞.𝒥 n).J).map
            (ιv.comp ι.symm.toAlgHom) ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom
              (TateModule.proj m (t : TateModule p ((ofTC (𝒞.𝒥 n).J).Point (Kbar K F))))))) =
        AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward (𝒥C n) φ.hom) (k̄ k)
          (AV.toBaseChange (k := k) (ofTC (𝒞.𝒥 n).J) ((ofTC (𝒞.𝒥 n).J).map ιv
            (TateModule.proj m (t : TateModule p ((ofTC (𝒞.𝒥 n).J).Point (Kbar K F))))))
      rw [SAV.AbVar.map_map, hιι])
  let v : ∀ m, ofDiscreteModule ℤ (OuterPullback (ρ.comp ιG) ⧸ geomKernel (ρ.comp ιG))
      (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG) (gammaLevel (ρ.comp ιG) (p ^ n)) m
        (hρ.comp hιc) (hχ.comp hιc) (hqv n)).V ⟶
      ofDiscreteModule ℤ (OuterPullback (ρ.comp ιG) ⧸ geomKernel (ρ.comp ιG))
        (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n) m
          (hρ.comp hιc) (hχ.comp hιc) (hH n)).V := fun m ↦
    ofDiscreteModuleMap (levelEdgeCoeffsPush p (s.comap ιG hιc) (χ.comp ιG) m
      (gammaLevel_le_localLevel hL b n) (hρ.comp hιc) (hχ.comp hιc) (hqv n) (hH n)).u.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsPush p (s.comap ιG hιc) (χ.comp ιG) m
        (gammaLevel_le_localLevel hL b n) (hρ.comp hιc) (hχ.comp hιc) (hqv n) (hH n)).u_smul g v
  have hB := IsTateSystemClass.map hA (a := ContinuousMonoidHom.id _)
    (b := ContinuousMonoidHom.id _) (g' := toQuotientGeomKernel (ρ.comp ιG)) (fun _ ↦ rfl)
    (V' := fun m ↦ (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG)
      (localLevel (ρ.comp ιG) p hL b n) m (hρ.comp hιc) (hχ.comp hιc) (hH n)).V)
    (continuous_tateRep _ k p) (ℒ.eZ n) (fun m ↦ TateModule.proj m)
    (tateRepHom k p ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π))) v
    (fun m t x hx ↦ by
      refine Subtype.ext ?_
      change ((ℒ.eZ n m ((levelEdgeCoeffsPush p (s.comap ιG hιc) (χ.comp ιG) m
        (gammaLevel_le_localLevel hL b n) (hρ.comp hιc) (hχ.comp hιc) (hqv n) (hH n)).u x) :
          TateModuleLevel p ((ofTC (𝒥Z n).J).Point (k̄ k)) m) : (ofTC (𝒥Z n).J).Point (k̄ k)) = _
      rw [ℒ.push n m x, hx]
      rfl)
  have hcls : ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (tateRepHom k p ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π))) 1
      (ContinuousCohomology.map (decompHom ιv)
        (tateComparison ιv ≫ tateRepGlobalToLocal p 𝒞 k n φ (𝒥C n)) 1 c) =
      TauCeti.ContinuousCohomology.coeffMap
        (tateRepGlobalToLocal p 𝒞 k n φ (𝒥C n) ≫
          tateRepHom k p ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π))) 1
        (locTate ιv 1 c) := by
    rw [TauCeti.ContinuousCohomology.coeffMap_comp, CategoryTheory.comp_apply]
    congr 1
    exact ConcreteCategory.congr_hom (ContinuousCohomology.map_comp (decompHom ιv)
      (ContinuousMonoidHom.id _) (tateComparison ιv) (tateRepGlobalToLocal p 𝒞 k n φ (𝒥C n)) 1) c
  rw [hcls] at hB
  exact ⟨φ, hB.mem_levelEdgeSystem (ℒ.castZ n), hB⟩

omit [CharZero F] in
/-- The Kummer class of `P ∈ J_n(k)` goes to the Kummer class of its image in `J'_n(k)`. -/
theorem coeffMap_kummer_localPush (n : ℕ)
    (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ (Cn n).toOver) (P : (ofTC (𝒞.𝒥 n).J).Point k) :
    TauCeti.ContinuousCohomology.coeffMap (tateRepGlobalToLocal p 𝒞 k n φ (𝒥C n) ≫
        tateRepHom k p ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π))) 1
        (kummer (ofTC (𝒞.𝒥 n).J) k p P) =
      kummer (ofTC (𝒥Z n).J) k p (AbelianVariety.pointHom
        ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π)) k
        (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward (𝒥C n) φ.hom) k
          (AV.toBaseChange (k := k) (ofTC (𝒞.𝒥 n).J) P))) := by
  have h1 := kummer_toBaseChange (k := k) (p := p) P
  have h2 := kummer_pointHom (L := k) (p := p)
    (((𝒞.𝒥 n).baseChange k).pushforward (𝒥C n) φ.hom) (AV.toBaseChange (k := k) (ofTC (𝒞.𝒥 n).J) P)
  have h3 := kummer_pointHom (L := k) (p := p)
    ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π))
    (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward (𝒥C n) φ.hom) k
      (AV.toBaseChange (k := k) (ofTC (𝒞.𝒥 n).J) P))
  refine Eq.trans ?_ (h3.trans (congrArg _ (h2.trans (congrArg _ h1)))).symm
  rw [tateRepGlobalToLocal, TauCeti.ContinuousCohomology.coeffMap_comp, CategoryTheory.comp_apply]
  exact congrArg _ (ConcreteCategory.congr_hom (TauCeti.ContinuousCohomology.coeffMap_comp _ _ 1) _)

set_option maxHeartbeats 400000 in
omit [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
    (isImageStable_bnwSubgroup hL hW b n))] in
/-- **The core of the level estimate** (draft §5, l.559–595): if the localization of the class `c`
of a global system `Y` is a combination of Kummer classes, then for the restricted and pushed
system `y`, `p^f λ(y)` lies in `span λ'(κ(i_n S)) + p^{s-1} R`, where `λ' = λ ∘ E`. -/
theorem pow_smul_lam_mem
    (ℒ : LocalLevelComparison (s.comap ιG hιc) (χ.comp ιG) hW (hρ.comp hιc) (hχ.comp hιc) hqv hH
      W' qZ 𝒥Z isoC 𝒥C)
    (𝓛 : LevelComparison 𝒞 s χ hρ hχ hq r ι) (ιv : Kbar K F →ₐ[K] k̄ k)
    (hcomp : ℒ.IsCompatible 𝓛 (ιv.comp ι.symm.toAlgHom))
    (π : GK K F →* G) (hπc : Continuous π) (hιG : ιG = π.comp (decompHom ιv).toMonoidHom)
    [T2Space G] [CompactSpace (OuterPullback ρ)] [CompactSpace (OuterPullback (ρ.comp ιG))]
    (n : ℕ) {R : Type} [AddCommGroup R] [Module ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (htf : ∀ (m : ℕ) (x : R), 0 < m → m • x = 0 → x = 0)
    (lam : levelEdgeSystem p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n)
      (hρ.comp hιc) (hχ.comp hιc) (hH n) →+ R)
    (hlam : ∀ y y' : levelEdgeSystem p (s.comap ιG hιc) (χ.comp ιG)
        (localLevel (ρ.comp ιG) p hL b n) (hρ.comp hιc) (hχ.comp hιc) (hH n),
      (∀ m, (y' : ∀ m, LevelEdgeH p (s.comap ιG hιc) (χ.comp ιG)
          (localLevel (ρ.comp ιG) p hL b n) (hρ.comp hιc) (hχ.comp hιc) (hH n) m) m =
        levelEdgePushPull p (s.comap ιG hιc) (χ.comp ιG) m
          (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
            (bnSubgroup_le_bnwSubgroup L W b n)) (hρ.comp hιc) (hχ.comp hιc) (hH n)
          ((y : ∀ m, LevelEdgeH p (s.comap ιG hιc) (χ.comp ιG)
            (localLevel (ρ.comp ιG) p hL b n) (hρ.comp hιc) (hχ.comp hιc) (hH n) m) m)) →
        lam y' = 0)
    (E : continuousCohomology 1 (tateRep (ofTC (𝒥Z n).J) k p) ≃+
      levelEdgeSystem p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n)
        (hρ.comp hιc) (hχ.comp hιc) (hH n))
    (hE : ∀ c y, E c = y ↔ ℒ.IsTateClassZ n c y)
    {f : ℕ} (hcard : Nat.card (wImage 𝒢 hV p b n W') = p ^ f) {s' : ℕ}
    (S : Finset ((ofTC (imageAV (qZ n) (𝒥Z n) W')).Point k))
    (hS : ∀ P : (ofTC (𝒥C n).J).Point k, ∃ t ∈ AddSubgroup.closure (S : Set _),
      ∃ R' : (ofTC (imageAV (qZ n) (𝒥Z n) W')).Point k, ∃ m : ℕ, 0 < m ∧
        m • (AbelianVariety.pointHom ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π) ≫
          imageProj (qZ n) (𝒥Z n) W') k P - t - p ^ (s' - 1) • R') = 0)
    {c : continuousCohomology 1 (globalTateRep (ofTC (𝒞.𝒥 n).J) (Kbar K F) p)}
    {Y : levelEdgeSystem p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n)}
    (hY : 𝓛.IsTateClass ((toQuotientGeomKernel ρ).comp ⟨π, hπc⟩) n c Y)
    (hc : locTate ιv 1 c ∈ kummerImage (ofTC (𝒞.𝒥 n).J) k p) :
    ∃ hmem : localPushRes ιG hιc p s χ hL b n hρ hχ (hq n) (hqv n) (hH n)
        (Y : ∀ m, LevelEdgeH p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n) m) ∈
          levelEdgeSystem p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n)
            (hρ.comp hιc) (hχ.comp hιc) (hH n),
      (p : ℤ_[p]) ^ f • lam ⟨_, hmem⟩ ∈
        Submodule.span ℤ_[p] ((fun t ↦ lam (E (kummer (ofTC (𝒥Z n).J) k p
          (AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k t)))) '' (S : Set _)) ⊔
          (p : ℤ_[p]) ^ (s' - 1) • (⊤ : Submodule ℤ_[p] R) := by
  obtain ⟨φ, hmem, hZ⟩ := isTateClassZ_localPush_res ℒ 𝓛 ιv hcomp π hπc hιG n hY
  refine ⟨hmem, ?_⟩
  set A := Submodule.span ℤ_[p] ((fun t ↦ lam (E (kummer (ofTC (𝒥Z n).J) k p
    (AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k t)))) '' (S : Set _))
  let Ψ := TauCeti.ContinuousCohomology.coeffMap (tateRepGlobalToLocal p 𝒞 k n φ (𝒥C n) ≫
    tateRepHom k p ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π))) 1
  let Λ : continuousCohomology 1 (tateRep (ofTC (𝒞.𝒥 n).J) k p) →+ R :=
    (lam.comp E.toAddMonoidHom).comp Ψ.hom.toLinearMap.toAddMonoidHom
  let ΛL : continuousCohomology 1 (tateRep (ofTC (𝒞.𝒥 n).J) k p) →ₗ[ℤ_[p]] R :=
    { Λ with map_smul' := PartI.GammaCoordinates.map_padicInt_smul Λ }
  have hEq : E (Ψ (locTate ιv 1 c)) = ⟨_, hmem⟩ := (hE _ _).mpr hZ
  rw [← hEq]
  change ((p : ℤ_[p]) ^ f • ΛL) (locTate ιv 1 c) ∈ A ⊔ _
  refine (?_ : kummerImage (ofTC (𝒞.𝒥 n).J) k p ≤ (A ⊔ (p : ℤ_[p]) ^ (s' - 1) •
    (⊤ : Submodule ℤ_[p] R)).comap ((p : ℤ_[p]) ^ f • ΛL)) hc
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨P, rfl⟩
  obtain ⟨t, ht, R', m, hm, h⟩ := hS (AbelianVariety.pointHom
    (((𝒞.𝒥 n).baseChange k).pushforward (𝒥C n) φ.hom) k
      (AV.toBaseChange (k := k) (ofTC (𝒞.𝒥 n).J) P))
  have key := lam_kummer_splitnorm (𝒢 := 𝒢) (hV := hV) (W' := W') (qZ := qZ) (𝒥Z := 𝒥Z)
    (Cn := Cn) (isoC := isoC) (𝒥C := 𝒥C) n htf (lam.comp E.toAddMonoidHom)
    (fun Q ↦ ℒ.lam_kummer_pushPullEnd n lam hlam E hE Q) hm h
  change (p : ℤ_[p]) ^ f • lam (E (Ψ (kummer (ofTC (𝒞.𝒥 n).J) k p P))) ∈ A ⊔ _
  have hΨ : Ψ (kummer (ofTC (𝒞.𝒥 n).J) k p P) = kummer (ofTC (𝒥Z n).J) k p
      (AbelianVariety.pointHom ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π)) k
        (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward (𝒥C n) φ.hom) k
          (AV.toBaseChange (k := k) (ofTC (𝒞.𝒥 n).J) P))) :=
    coeffMap_kummer_localPush n φ P
  have key' : Nat.card (wImage 𝒢 hV p b n W') • lam (E (kummer (ofTC (𝒥Z n).J) k p
      (AbelianVariety.pointHom ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π)) k
        (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward (𝒥C n) φ.hom) k
          (AV.toBaseChange (k := k) (ofTC (𝒞.𝒥 n).J) P))))) =
      lam (E (kummer (ofTC (𝒥Z n).J) k p
        (AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k t))) +
      p ^ (s' - 1) • lam (E (kummer (ofTC (𝒥Z n).J) k p
        (AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k R'))) := key
  have heq : (p : ℤ_[p]) ^ f • lam (E (Ψ (kummer (ofTC (𝒞.𝒥 n).J) k p P))) =
      lam (E (kummer (ofTC (𝒥Z n).J) k p
        (AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k t))) +
      (p : ℤ_[p]) ^ (s' - 1) • lam (E (kummer (ofTC (𝒥Z n).J) k p
        (AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k R'))) :=
    (congrArg (fun v ↦ (p : ℤ_[p]) ^ f • lam (E v)) hΨ).trans
      ((padicInt_pow_smul_eq_nsmul f _).trans ((congrArg (· • _) hcard.symm).trans
        (key'.trans (congrArg (_ + ·) (padicInt_pow_smul_eq_nsmul (s' - 1) _).symm))))
  refine (congrArg (fun v ↦ v ∈ A ⊔ (p : ℤ_[p]) ^ (s' - 1) • (⊤ : Submodule ℤ_[p] R)) heq).mpr ?_
  refine Submodule.add_mem_sup ?_ ?_
  · have hcl : AddSubgroup.closure (S : Set _) ≤ (A.toAddSubgroup.comap
        ((lam.comp E.toAddMonoidHom).comp ((kummer (ofTC (𝒥Z n).J) k p).comp
          (AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k)))) :=
      (AddSubgroup.closure_le _).mpr fun t ht ↦ Submodule.subset_span ⟨t, ht, rfl⟩
    exact hcl ht
  · exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

set_option maxHeartbeats 400000 in
omit [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
    (isImageStable_bnwSubgroup hL hW b n))] in
/-- **The new vectors with Kummer classes** (draft §5, l.559–595): for `x ∈ M_n^new` whose class
`c_{n,x}` localizes into the Kummer image, `p^{h₀ + f} L_n x ∈ span λ'(κ(i_n S)) + p^{s-1} R`.
Lemma 5.4 (`splitfactor`) gives `λ(π_{n,*} loc_v c_{n,x}) = τ π_{n,*} (μ' x) = p^{h₀} L_n x`, and
`pow_smul_lam_mem` bounds `p^f λ(π_{n,*} loc_v c_{n,x})`. -/
theorem pow_smul_Ln_mem (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    (ℒ : LocalLevelComparison (s.comap ιG hιc) (χ.comp ιG) hW (hρ.comp hιc) (hχ.comp hιc) hqv hH
      W' qZ 𝒥Z isoC 𝒥C)
    (𝓛 : LevelComparison 𝒞 s χ hρ hχ hq r ι) (ιv : Kbar K F →ₐ[K] k̄ k)
    (hcomp : ℒ.IsCompatible 𝓛 (ιv.comp ι.symm.toAlgHom))
    (π : GK K F →* G) (hπc : Continuous π) (hιG : ιG = π.comp (decompHom ιv).toMonoidHom)
    [T2Space G] [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
    [T2Space (OuterPullback ρ)] [CompactSpace (OuterPullback (ρ.comp ιG))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιG))] [T2Space (OuterPullback (ρ.comp ιG))]
    (n : ℕ) (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
    (as : List (TopologicalAbelianization (GeomProP K F p))) (c : metroCohomology p s χ)
    {R : Type} [AddCommGroup R] [Module ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (htf : ∀ (m : ℕ) (x : R), 0 < m → m • x = 0 → x = 0)
    (lam : levelEdgeSystem p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n)
      (hρ.comp hιc) (hχ.comp hιc) (hH n) →+ R)
    (τ : (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n → ℤ_[p]) →ₗ[ℤ_[p]] R)
    (μ : Lam ρ p)
    (hlam1 : ∀ (z : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]), ∑ᶠ y, z y = 0 →
      ∀ y : levelEdgeSystem p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n)
          (hρ.comp hιc) (hχ.comp hιc) (hH n),
        (∀ m, (y : ∀ m, LevelEdgeH p (s.comap ιG hιc) (χ.comp ιG)
            (localLevel (ρ.comp ιG) p hL b n) (hρ.comp hιc) (hχ.comp hιc) (hH n) m) m =
          levelEdgeMod p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n)
            (hρ.comp hιc) (hχ.comp hιc) (hH n) m
            (ContinuousCohomology.map (OuterPullback.comapHom ρ ιG hιc)
              (localPush hιc s χ hL b n) 2
              (ContinuousCohomology.map (ContinuousMonoidHom.id _)
                (spec p s χ (p ^ n) U hU z) 2
                (ContinuousCohomology.map (ContinuousMonoidHom.id _)
                  (rightMul p s χ (diffProd ρ p as)) 2 c)))) →
        lam y = τ ((localPush hιc s χ hL b n).hom.toContinuousLinearMap (lamAct p U hU μ z)))
    (hlam2 : ∀ y y' : levelEdgeSystem p (s.comap ιG hιc) (χ.comp ιG)
        (localLevel (ρ.comp ιG) p hL b n) (hρ.comp hιc) (hχ.comp hιc) (hH n),
      (∀ m, (y' : ∀ m, LevelEdgeH p (s.comap ιG hιc) (χ.comp ιG)
          (localLevel (ρ.comp ιG) p hL b n) (hρ.comp hιc) (hχ.comp hιc) (hH n) m) m =
        levelEdgePushPull p (s.comap ιG hιc) (χ.comp ιG) m
          (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
            (bnSubgroup_le_bnwSubgroup L W b n)) (hρ.comp hιc) (hχ.comp hιc) (hH n)
          ((y : ∀ m, LevelEdgeH p (s.comap ιG hιc) (χ.comp ιG)
            (localLevel (ρ.comp ιG) p hL b n) (hρ.comp hιc) (hχ.comp hιc) (hH n) m) m)) →
        lam y' = 0)
    (Ln : (Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) →ₗ[ℤ_[p]] R) {h₀ : ℕ}
    (hLn : ∀ z, (p : ℤ_[p]) ^ h₀ • Ln z =
      τ ((localPush hιc s χ hL b n).hom.toContinuousLinearMap (lamAct p U hU μ z)))
    (E : continuousCohomology 1 (tateRep (ofTC (𝒥Z n).J) k p) ≃+
      levelEdgeSystem p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n)
        (hρ.comp hιc) (hχ.comp hιc) (hH n))
    (hE : ∀ c y, E c = y ↔ ℒ.IsTateClassZ n c y)
    {f : ℕ} (hcard : Nat.card (wImage 𝒢 hV p b n W') = p ^ f) {s' : ℕ}
    (S : Finset ((ofTC (imageAV (qZ n) (𝒥Z n) W')).Point k))
    (hS : ∀ P : (ofTC (𝒥C n).J).Point k, ∃ t ∈ AddSubgroup.closure (S : Set _),
      ∃ R' : (ofTC (imageAV (qZ n) (𝒥Z n) W')).Point k, ∃ m : ℕ, 0 < m ∧
        m • (AbelianVariety.pointHom ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π) ≫
          imageProj (qZ n) (𝒥Z n) W') k P - t - p ^ (s' - 1) • R') = 0)
    (x : gammaNewLayer ρ p n)
    {cx : continuousCohomology 1 (globalTateRep (ofTC (𝒞.𝒥 n).J) (Kbar K F) p)}
    (hY : 𝓛.IsTateClass ((toQuotientGeomKernel ρ).comp ⟨π, hπc⟩) n cx
      ⟨_, pairClassSystem_mem hF hg hρ hχ (hq n) U hU x.2 as c⟩)
    (hcx : locTate ιv 1 cx ∈ kummerImage (ofTC (𝒞.𝒥 n).J) k p) :
    (p : ℤ_[p]) ^ (h₀ + f) • Ln x ∈
      Submodule.span ℤ_[p] ((fun t ↦ lam (E (kummer (ofTC (𝒥Z n).J) k p
        (AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k t)))) '' (S : Set _)) ⊔
        (p : ℤ_[p]) ^ (s' - 1) • (⊤ : Submodule ℤ_[p] R) := by
  obtain ⟨hmem, hA⟩ := pow_smul_lam_mem ℒ 𝓛 ιv hcomp π hπc hιG n htf lam hlam2 E hE hcard S hS hY
    hcx
  have hy := hlam1 x (finsum_eq_zero_of_mem_gammaNewLayer x.2) ⟨_, hmem⟩ fun m ↦
    levelEdgeMod_localPush ιG hιc p s χ hL b n hρ hχ (hq n) (hqv n) (hH n)
      (center_geomProP_eq_bot hF hg p) m _
      (resGeom_spec_eq_zero_geomProP p s χ hF (le_trans (by norm_num) hg) hρ (p ^ n) U hU x
        (finsum_eq_zero_of_mem_gammaNewLayer x.2) _)
  have h1 : (p : ℤ_[p]) ^ (h₀ + f) • Ln x = (p : ℤ_[p]) ^ f • lam ⟨_, hmem⟩ := by
    rw [hy, ← hLn, ← mul_smul, ← pow_add, add_comm]
  exact (congrArg (· ∈ Submodule.span ℤ_[p] ((fun t ↦ lam (E (kummer (ofTC (𝒥Z n).J) k p
    (AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k t)))) '' (S : Set _)) ⊔
      (p : ℤ_[p]) ^ (s' - 1) • (⊤ : Submodule ℤ_[p] R)) h1).mpr hA

end TateRes

end SectionConjecture
