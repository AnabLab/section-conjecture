import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import SectionConjecture.Standard.PointHilbert.ProjCover

/-!
# The Hilbert scheme of points is separated, and the locus of families in an open subset

* `PointHilbert.isSeparated_of_universal`: the Hilbert scheme of points over a noetherian ring is
  separated, by the valuative criterion: over a valuation ring a flat closed subscheme is the
  closure of its generic fibre;
* `PointHilbert.exists_hilbert_open`: the families contained in an open subset of `𝒳` are
  represented by an open subscheme.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open SectionConjecture.RelPic (changeParam changeParam_fst changeParam_snd)

namespace SectionConjecture.PointHilbert

variable {S : Scheme.{0}} {𝒳 : SFT S} {g : ℕ}

/-- A flat family is determined by its restriction along a scheme-theoretically dominant map. -/
lemma eq_of_pull_eq {T T' : Over S} (f : T' ⟶ T) [IsSchemeTheoreticallyDominant f.left]
    [QuasiCompact f.left] {y y' : Fam 𝒳 g T} (h : y.pull f = y'.pull f) : y = y' := by
  have key (y : Fam 𝒳 g T) : y.1 = ((y.pull f).1.subschemeι ≫ changeParam 𝒳 f).ker := by
    obtain ⟨k, sq⟩ := isPullback_comap (changeParam 𝒳 f) y.1
    have := y.2.flat
    have : IsSchemeTheoreticallyDominant k :=
      .of_isPullback (isPullback_total f sq).flip
    have hw : (y.pull f).1.subschemeι ≫ changeParam 𝒳 f = k ≫ y.1.subschemeι := sq.w
    have hk : (k ≫ y.1.subschemeι).ker = y.1 := by
      rw [Scheme.Hom.ker_comp, k.ker_eq_bot, Scheme.IdealSheafData.map_bot,
        Scheme.IdealSheafData.ker_subschemeι]
    exact hk.symm.trans (congrArg Scheme.Hom.ker hw).symm
  exact Subtype.ext ((key y).trans ((congrArg (fun z : Fam 𝒳 g T' ↦
    (z.1.subschemeι ≫ changeParam 𝒳 f).ker) h).trans (key y').symm))

/-- The Hilbert scheme of points is separated. -/
theorem isSeparated_of_universal {H : Over S} (v : Fam 𝒳 g H) [QuasiSeparated H.hom]
    (hv : ∀ {T : Over S} (f f' : T ⟶ H), v.pull f = v.pull f' → f = f') : IsSeparated H.hom := by
  refine IsSeparated.of_valuativeCriterion _ fun s ↦ ⟨fun l l' ↦ ?_⟩
  let j : Spec (.of s.K) ⟶ Spec (.of s.R) := Spec.map (CommRingCat.ofHom (algebraMap s.R s.K))
  let T : Over S := Over.mk s.i₂
  let T' : Over S := Over.mk (j ≫ s.i₂)
  let f : T' ⟶ T := Over.homMk j rfl
  let a : T ⟶ H := Over.homMk l.l l.fac_right
  let a' : T ⟶ H := Over.homMk l'.l l'.fac_right
  have hj : IsSchemeTheoreticallyDominant j := by
    have : IsDominant j := by
      rw [isDominant_iff]
      exact PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _ |>.mpr (by
        have := (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective s.R s.K)
        exact this.le.trans bot_le)
    exact .of_isDominant _
  have : IsSchemeTheoreticallyDominant f.left := hj
  have : QuasiCompact f.left := inferInstanceAs (QuasiCompact j)
  have haa : f ≫ a = f ≫ a' := Over.OverMorphism.ext (l.fac_left.trans l'.fac_left.symm)
  have : a = a' := hv a a' (eq_of_pull_eq f (by rw [← pull_comp, ← pull_comp, haa]))
  exact CommSq.LiftStruct.ext (congrArg (fun k ↦ k.left) this)

/-- The families contained in an open subset are represented by an open subscheme. -/
theorem exists_locus (W : 𝒳.X.Opens) {T : Over S} (y : Fam 𝒳 g T) :
    ∃ V : T.left.Opens, ∀ {T' : Over S} (f : T' ⟶ T),
      Set.range ((y.pull f).1.subschemeι ≫ pullback.fst _ _) ⊆ (W : Set 𝒳.X) ↔
        Set.range f.left ⊆ (V : Set T.left) := by
  let p := y.1.subschemeι ≫ pullback.snd 𝒳.π T.hom
  let q := y.1.subschemeι ≫ pullback.fst 𝒳.π T.hom
  have : IsFinite p := y.2.finite
  have hF : IsClosed (p '' (q ⁻¹' W)ᶜ) :=
    p.isClosedMap _ (W.isOpen.preimage q.continuous).isClosed_compl
  refine ⟨⟨_, hF.isOpen_compl⟩, fun {T'} f ↦ ⟨?_, ?_⟩⟩
  · rintro h _ ⟨t, rfl⟩ ⟨z, hz, hzt⟩
    obtain ⟨z', hz'⟩ := exists_point_pull f y z t hzt
    exact hz (show q z ∈ (W : Set 𝒳.X) from hz' ▸ h ⟨z', rfl⟩)
  · rintro h _ ⟨z', rfl⟩
    obtain ⟨z, h1, h2⟩ := exists_point_of_pull f y z'
    by_contra hz
    exact h ⟨_, rfl⟩ ⟨z, fun hz' ↦ hz (h1 ▸ hz'), h2⟩

/-- **The Hilbert scheme of points of an open part of a quasi-projective scheme.** -/
theorem exists_hilbert_open {R : Type} [CommRing R] [IsNoetherianRing R]
    (𝒳 : SFT (Spec (.of R))) (h : 𝒳.X.CommonAffine) (W : 𝒳.X.Opens) (g : ℕ) :
    ∃ (H : SFT (Spec (.of R))) (v : Fam 𝒳 g (RelPic.over H)),
      Set.range (v.1.subschemeι ≫ pullback.fst _ _) ⊆ (W : Set 𝒳.X) ∧
      ∀ {T : Over (Spec (.of R))} (y : Fam 𝒳 g T),
        Set.range (y.1.subschemeι ≫ pullback.fst _ _) ⊆ (W : Set 𝒳.X) →
          ∃! f : T ⟶ RelPic.over H, v.pull f = y := by
  obtain ⟨ι, U, hU⟩ := exists_covers 𝒳 h g
  obtain ⟨H, v, hft, hqc, huniv⟩ := exists_hilbert hU
  have hN : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have hqs : QuasiSeparated H.hom := inferInstance
  have hsep : IsSeparated H.hom := isSeparated_of_universal v fun f f' hff ↦
    (huniv (v.pull f')).unique hff rfl
  obtain ⟨V, hV⟩ := exists_locus W v
  have : QuasiCompact V.ι := inferInstance
  have hs : IsSFT (V.ι ≫ H.hom) :=
    { toIsSeparated := inferInstance
      toQuasiCompact := inferInstance
      toLocallyOfFiniteType := inferInstance }
  let H' : SFT (Spec (.of R)) := { X := V, π := V.ι ≫ H.hom, sft := hs }
  let j : RelPic.over H' ⟶ H := Over.homMk V.ι rfl
  have : Mono j := Over.mono_of_mono_left _
  refine ⟨H', v.pull j, (hV j).mpr (by rw [← Scheme.Opens.range_ι V]; rfl), fun {T} y hy ↦ ?_⟩
  obtain ⟨f, hf, hfu⟩ := huniv y
  have hr : Set.range f.left ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact (hV f).mp (hf ▸ hy)
  let k : T ⟶ RelPic.over H' := Over.homMk (IsOpenImmersion.lift V.ι f.left hr)
    ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w f))
  have hk : k ≫ j = f := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨k, ?_, fun k' hk' ↦ ?_⟩
  · change (v.pull j).pull k = y
    rw [← pull_comp, hk, hf]
  · rw [← cancel_mono j, hk]
    exact hfu _ ((pull_comp _ _ _).trans hk')

end SectionConjecture.PointHilbert
