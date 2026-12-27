import SectionConjecture.Standard.PointHilbert.Cartier
import SectionConjecture.Standard.PointHilbert.Degree
import SectionConjecture.Standard.PointHilbert.Locus
import SectionConjecture.Standard.PointHilbert.RelDimension

/-!
# Relative divisors in the smooth locus of a curve over a discrete valuation ring

Let `𝒳` be a flat projective curve over a discrete valuation ring `R` with connected fibres, and
let `W ⊆ 𝒳` be an open subset at whose points `𝒳 → Spec R` is smooth. Then the closed subschemes
of `𝒳 ×_R T` that are finite and flat of degree `g` over `T` and lie in `W` are represented by an
`R`-scheme `H` of finite type, and the universal one is an effective Cartier divisor
(`PointHilbert.exists_universal_divisor`): S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*,
§9.3, p. 253. `PointHilbert.pull_eq_toFam_iff` rewrites the universal property in terms of closed
immersions instead of ideal sheaves.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open SectionConjecture.RelPic (changeParam)

namespace SectionConjecture.PointHilbert

/-- A family is the pullback of `y` along `f` as an ideal sheaf if and only if it is isomorphic to
the pulled back closed immersion. -/
lemma pull_eq_toFam_iff {S : Scheme.{0}} {𝒳 : SFT S} {g : ℕ} {T U : Over S} (y : Fam 𝒳 g U)
    (f : T ⟶ U) {Z : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom} (hi : IsFam 𝒳 g i) :
    y.pull f = hi.toFam ↔ ∃ e : Z ≅ pullback y.1.subschemeι (changeParam 𝒳 f),
      e.hom ≫ pullback.snd _ _ = i := by
  have := hi.closed
  have hk : (pullback.snd y.1.subschemeι (changeParam 𝒳 f)).ker = y.1.comap (changeParam 𝒳 f) := by
    have h := Scheme.IdealSheafData.ker_of_closed_pullback
      (IsPullback.of_hasPullback y.1.subschemeι (changeParam 𝒳 f)).flip
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h
  constructor
  · intro h
    exact exists_iso_of_ker_eq _ _ ((congrArg Subtype.val h).symm.trans hk.symm)
  · rintro ⟨e, he⟩
    refine Subtype.ext (hk.symm.trans ?_)
    change _ = i.ker
    rw [← he, Scheme.Hom.ker_comp_of_isIso]

/-- **Relative divisors of degree `g` in the smooth locus of a curve are represented by a scheme
of finite type.** -/
theorem exists_universal_divisor {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (𝒳 : SFT (Spec (.of R))) [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π]
    (hd : topologicalKrullDim ↥(pullback 𝒳.π (Sp.map (residue R))) = 1) (W : 𝒳.X.Opens)
    (hW : ∀ x ∈ W, 𝒳.π.SmoothAt x) (g : ℕ) :
    ∃ (H : SFT (Spec (.of R))) (v : Fam 𝒳 g (RelPic.over H)),
      v.1.IsCartier ∧ Set.range (v.1.subschemeι ≫ pullback.fst _ _) ⊆ (W : Set 𝒳.X) ∧
      ∀ {T : Over (Spec (.of R))} (y : Fam 𝒳 g T),
        Set.range (y.1.subschemeι ≫ pullback.fst _ _) ⊆ (W : Set 𝒳.X) →
          ∃! f : T ⟶ RelPic.over H, v.pull f = y := by
  have hc : 𝒳.X.CommonAffine :=
    have := IsProjective.isQuasiProjective 𝒳.π
    IsQuasiProjective.commonAffine 𝒳.π
  obtain ⟨H, v, hv, hu⟩ := exists_hilbert_open 𝒳 hc W g
  refine ⟨H, v, ?_, hv, hu⟩
  have : IsLocallyNoetherian (RelPic.over H).left :=
    LocallyOfFiniteType.isLocallyNoetherian H.π
  have := IsProjective.isProper 𝒳.π
  have := v.2.flat
  have := v.2.finite
  refine isCartier (pullback.snd 𝒳.π (RelPic.over H).hom) v.1 ?_
  rintro _ ⟨z, rfl⟩
  have sq := IsPullback.of_hasPullback 𝒳.π (RelPic.over H).hom
  have hz : 𝒳.π.SmoothAt (pullback.fst 𝒳.π (RelPic.over H).hom (v.1.subschemeι z)) :=
    hW _ (hv ⟨z, Scheme.Hom.comp_apply _ _ _⟩)
  exact ⟨hz.baseChange sq, (hz.rdim_baseChange sq).trans
    (rdim_eq_one 𝒳.π ((Scheme.topologicalKrullDim_eq _).symm.trans hd) hz)⟩

end SectionConjecture.PointHilbert
