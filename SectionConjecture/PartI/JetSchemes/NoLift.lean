import SectionConjecture.PartI.JetSchemes.Points
import SectionConjecture.PartI.JetSchemes.Lifting
import SectionConjecture.PartI.JetSchemes.Genus

/-! # No finite cover of the geometric special fibre lifts to the first jet scheme -/

namespace SectionConjecture.LocalCover
open AlgebraicGeometry CategoryTheory
variable {p : ℕ} [Fact p.Prime]
local notation "𝔽ₐ(" q ")" => AlgebraicClosure (ZMod q)

variable {O : Type} [CommRing O] {θ : O →+* WittVector p 𝔽ₐ(p)}
  {𝒵 : Over (Spec (.of O))} (J : JetScheme p θ 𝒵) {Y : Over (Spec (.of 𝔽ₐ(p)))}

/-- A lift to the jet scheme supplies the compatible relative lifts. -/
theorem JetScheme.hasRelLifts (f : Y ⟶ jetSpecialFibre p θ 𝒵) (s : Y ⟶ J.sch)
    (hs : s ≫ J.specialReduction = f) : HasRelLifts p f := by
  have H {R S : Type} [CommRing R] [CommRing S] [Algebra 𝔽ₐ(p) R] [Algebra 𝔽ₐ(p) S]
      (i : R →ₐ[𝔽ₐ(p)] S) (x : SAV.spec 𝔽ₐ(p) R ⟶ jetSpecialFibre p θ 𝒵) (b : SAV.spec 𝔽ₐ(p) S ⟶ Y)
      (hb : b ≫ f = SAV.specMap i ≫ x) :
      (b ≫ s) ≫ J.specialReduction = SAV.specMap i ≫ x := by rw [Category.assoc, hs, hb]
  refine ⟨fun i x b hb ↦ J.relLiftMod i x (b ≫ s) (H i x b hb), ?_, ?_⟩
  · intro R S _ _ _ _ _ _ i x b hb
    exact J.relLiftMod_red i x (b ≫ s) (H i x b hb)
  · intro R S T U _ _ _ _ _ _ _ _ _ _ i x b hb j y c hc a d h hy hbc
    apply J.relLiftMod_natural i x _ _ j y _ _ a d h hy
    rw [← Category.assoc, hbc]

section Curve

variable {k : Type} [Field k] [Algebra k ℂ_[p]]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- A lift from any finite cover contradicts negativity on the special fibre. -/
theorem JetScheme.no_lift_of_finite_cover
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p 𝔽ₐ(p)} (J : JetScheme p θ 𝒢.curve.sch)
    (f : Y ⟶ jetSpecialFibre p θ 𝒢.curve.sch) [IsFinite f.left] [Surjective f.left]
    (s : Y ⟶ J.sch) (hs : s ≫ J.specialReduction = f) : False := by
  obtain ⟨C, E, _, _, η, hC, hflat, hmono, hE, hdim⟩ :=
    GoodModels.exists_jetSpecialFibre_model 𝒥 z 𝒢 θ
  exact no_rel_lifts p f C η hC hflat hmono hE (hg.trans hdim) (J.hasRelLifts f s hs)

end Curve
end SectionConjecture.LocalCover
