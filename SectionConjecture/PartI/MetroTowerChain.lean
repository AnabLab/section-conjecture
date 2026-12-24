import SectionConjecture.PartI.MetroClassesTateNaturality
import SectionConjecture.Standard.KummerNaturality

/-!
# Theorem 5.1: the local chain of the level estimate (F1, draft)

Work in progress (#719).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology LocalCover SplitLocal Standard
open Standard.KummerNaturality
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Chain

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {k : Type} [Field k] [CharZero k] {ρ : Field.absoluteGaloisGroup k →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] {s : AbelianSplitting ρ} {χ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ}
  {L W : Subgroup (TopologicalAbelianization D)} {hL : IsImageStable ρ L}
  {hW : IsImageStable ρ W} {b : ℕ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
  [∀ n : ℕ, Finite (Gamma ρ ⧸ localLevel ρ p hL b n)]
  [∀ n : ℕ, Finite (Gamma ρ ⧸
    gammaSubgroup ρ (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
  {hρ : Continuous ρ} {hχ : Continuous χ}
  {hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))}
  {hH : ∀ n : ℕ, IsOpen (localLevel ρ p hL b n : Set (Gamma ρ))}
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k} {O : ValuationSubring k}
  {𝒢 : GoodModels 𝒥 z O} {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {W' : Submodule ℤ_[p] (tate 𝒥 Ω p)}
  {qZ : ∀ n : ℕ, ZQuotient 𝒥 z 𝒢 Ω hV p b n} {𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem}
  {Cn : ℕ → SmoothProjCurve k} {isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover 𝒥 z (p ^ n)}
  {𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem} [CompactSpace (OuterPullback ρ)]

/-- The endomorphism `|W| − smallE = |W| − i_n a_n` of `J'_n`, which `ℒ.pushPull` matches with the
projector `N_W` on the group side. -/
abbrev pushPullEnd (n : ℕ) : AlgebraicGeometry.AbelianVariety.End (𝒥Z n).J :=
  (Nat.card (wImage 𝒢 hV p b n W') : ℤ) • 1 - smallE (qZ n) (𝒥Z n) W'

/-- If `c` is the class of the local system `y`, then `(|W| − smallE)_* c` is the class of the
system `N_W y`. -/
theorem LocalLevelComparison.isTateClassZ_pushPull
    (ℒ : LocalLevelComparison s χ hW hρ hχ hq hH W' qZ 𝒥Z isoC 𝒥C) (n : ℕ)
    {c : continuousCohomology 1 (tateRep (ofTC (𝒥Z n).J) k p)}
    {y : levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n)}
    (hy : ℒ.IsTateClassZ n c y) :
    ∃ y' : levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n),
      (∀ m, (y' : ∀ m, LevelEdgeH p s χ (localLevel ρ p hL b n) hρ hχ (hH n) m) m =
        levelEdgePushPull p s χ m (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
          (bnSubgroup_le_bnwSubgroup L W b n)) hρ hχ (hH n)
          ((y : ∀ m, LevelEdgeH p s χ (localLevel ρ p hL b n) hρ hχ (hH n) m) m)) ∧
      ℒ.IsTateClassZ n (ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (tateRepHom k p (AlgebraicGeometry.AbelianVariety.End.toHom
          (pushPullEnd (𝒢 := 𝒢) (W' := W') (qZ := qZ) (𝒥Z := 𝒥Z) n))) 1 c) y' := by
  have : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  have hle := gammaSubgroup_mono (isImageStable_bnSubgroup (p := p) hL b n)
    (isImageStable_bnwSubgroup hL hW b n) (bnSubgroup_le_bnwSubgroup (p := p) L W b n)
  let v : ∀ m, ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ)
      (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V ⟶
      ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ)
        (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V := fun m ↦
    ofDiscreteModuleMap (levelEdgeCoeffsPushPull p s χ m hle hρ hχ (hH n)).u.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsPushPull p s χ m hle hρ hχ (hH n)).u_smul g v
  have h := IsTateSystemClass.map hy (a := ContinuousMonoidHom.id _)
    (b := ContinuousMonoidHom.id _) (g' := toQuotientGeomKernel ρ) (fun _ ↦ rfl)
    (V' := fun m ↦ (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V)
    (continuous_tateRep _ k p) (ℒ.eZ n) (fun m ↦ TateModule.proj m)
    (tateRepHom k p (AlgebraicGeometry.AbelianVariety.End.toHom
      (pushPullEnd (𝒢 := 𝒢) (W' := W') (qZ := qZ) (𝒥Z := 𝒥Z) n))) v
    (fun m t x hx ↦ by
      refine Subtype.ext ?_
      change ((ℒ.eZ n m ((levelEdgeCoeffsPushPull p s χ m hle hρ hχ (hH n)).u x) :
        TateModuleLevel p ((ofTC (𝒥Z n).J).Point (k̄ k)) m) : (ofTC (𝒥Z n).J).Point (k̄ k)) = _
      rw [ℒ.pushPull n m x, hx]
      rfl)
  exact ⟨⟨_, h.mem_levelEdgeSystem (ℒ.castZ n)⟩, fun m ↦ rfl, h⟩

/-- `λ_n` kills the Kummer class of `(|W| − smallE) Q` (`splitfactor`'s second property with
`ℒ.pushPull`). -/
theorem LocalLevelComparison.lam_kummer_pushPullEnd
    (ℒ : LocalLevelComparison s χ hW hρ hχ hq hH W' qZ 𝒥Z isoC 𝒥C) (n : ℕ)
    {R : Type} [AddCommGroup R]
    (lam : levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n) →+ R)
    (hlam : ∀ y y' : levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n),
      (∀ m, (y' : ∀ m, LevelEdgeH p s χ (localLevel ρ p hL b n) hρ hχ (hH n) m) m =
        levelEdgePushPull p s χ m (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
          (bnSubgroup_le_bnwSubgroup L W b n)) hρ hχ (hH n)
          ((y : ∀ m, LevelEdgeH p s χ (localLevel ρ p hL b n) hρ hχ (hH n) m) m)) →
        lam y' = 0)
    (E : continuousCohomology 1 (tateRep (ofTC (𝒥Z n).J) k p) ≃+
      levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n))
    (hE : ∀ c y, E c = y ↔ ℒ.IsTateClassZ n c y) (Q : (ofTC (𝒥Z n).J).Point k) :
    lam (E (kummer (ofTC (𝒥Z n).J) k p (SectionConjecture.AbelianVariety.pointHom
      (AlgebraicGeometry.AbelianVariety.End.toHom
        (pushPullEnd (𝒢 := 𝒢) (W' := W') (qZ := qZ) (𝒥Z := 𝒥Z) n)) k Q))) = 0 := by
  rw [kummer_pointHom]
  obtain ⟨y', hy', hc⟩ := ℒ.isTateClassZ_pushPull n ((hE _ _).mp rfl)
  rw [(hE _ _).mpr hc]
  exact hlam _ _ hy'

end Chain

end SectionConjecture
