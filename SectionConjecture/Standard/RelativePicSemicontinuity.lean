import SectionConjecture.Standard.LineDescent
import SectionConjecture.Standard.Semicontinuity
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-!
# Semicontinuity for families of line bundles

For a proper flat `𝒳` over a noetherian ring `R` and a family `L` of line bundles on `𝒳 ×_R T`,
the points `t ∈ T` with `H^i(𝒳_t, L_t) = 0` form an open set
(`RelPic.isOpen_setOf_fibreH_zero`). The condition is unchanged under a change of parameter
(`RelPic.fibreH_specialize_iff`), so it suffices to treat `T = Spec A` with `A` of finite type over
`R` (`RelPic.exists_descent_finiteType`), where it is the semicontinuity theorem
(`isOpen_setOf_h_fiber_lt`).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.RelPic

variable {S : Scheme.{0}} (𝒳 : SFT S)

/-- `𝒳 ×_S T → 𝒳 ×_S U` is the base change of `𝒳 ×_S U → U` along `f : T → U`. -/
lemma isPullback_changeParam {T U : Over S} (f : T ⟶ U) :
    IsPullback (changeParam 𝒳 f) (pullback.snd 𝒳.π T.hom) (pullback.snd 𝒳.π U.hom) f.left := by
  refine IsPullback.of_right (h₁₂ := pullback.fst 𝒳.π U.hom) (v₁₃ := 𝒳.π) (h₂₂ := U.hom) ?_
    (changeParam_snd 𝒳 f) (IsPullback.of_hasPullback _ _)
  rw [changeParam_fst, Over.w f]
  exact IsPullback.of_hasPullback _ _

/-- `h^i` of the pullback of `L` along `f : T → U` on the fibre at `t` is `h^i` of `L` on the
fibre at `f t`: the fibre at `t` is the base change of the fibre at `f t` along `κ(f t) → κ(t)`. -/
lemma fibreH_specialize_iff {T U : Over S} (f : T ⟶ U) (L : Lines 𝒳 U) (t : T.left) (i : ℤ)
    (n : ℕ) :
    (∃ M : ((pullback.snd 𝒳.π T.hom).fiber t).Line,
      ((pullback.snd 𝒳.π T.hom).fiber t).pic M =
          ((pullback.snd 𝒳.π T.hom).fiberι t).picMap (specializeLine 𝒳 f L) ∧
        ModSh.h (k := T.left.residueField t) M.toMod
          ((pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t) i = n) ↔
    (∃ M : ((pullback.snd 𝒳.π U.hom).fiber (f.left t)).Line,
      ((pullback.snd 𝒳.π U.hom).fiber (f.left t)).pic M =
          ((pullback.snd 𝒳.π U.hom).fiberι (f.left t)).picMap L ∧
        ModSh.h (k := U.left.residueField (f.left t)) M.toMod
          ((pullback.snd 𝒳.π U.hom).fiberToSpecResidueField (f.left t)) i = n) := by
  obtain ⟨p, sq, hp⟩ : ∃ p, IsPullback p ((pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t)
      ((pullback.snd 𝒳.π U.hom).fiberToSpecResidueField (f.left t))
      (Spec.map (f.left.residueFieldMap t)) ∧
      p ≫ (pullback.snd 𝒳.π U.hom).fiberι (f.left t) =
        (pullback.snd 𝒳.π T.hom).fiberι t ≫ changeParam 𝒳 f :=
    ⟨_, isPullback_fiberToSpecResidueField_of_isPullback (isPullback_changeParam 𝒳 f) t,
      pullback.lift_fst ..⟩
  have : QuasiSeparated ((pullback.snd 𝒳.π U.hom).fiberToSpecResidueField (f.left t)) := by
    have : IsSeparated (pullback.snd 𝒳.π U.hom) := inferInstance
    change QuasiSeparated (pullback.snd _ _)
    infer_instance
  have : QuasiSeparatedSpace ((pullback.snd 𝒳.π U.hom).fiber (f.left t)) :=
    quasiSeparatedSpace_of_quasiSeparated
      ((pullback.snd 𝒳.π U.hom).fiberToSpecResidueField (f.left t))
  have key (M : ((pullback.snd 𝒳.π U.hom).fiber (f.left t)).Line) :
      ModSh.h (k := T.left.residueField t) (p.lineMap M).toMod
          ((pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t) i =
        ModSh.h (k := U.left.residueField (f.left t)) M.toMod
          ((pullback.snd 𝒳.π U.hom).fiberToSpecResidueField (f.left t)) i :=
    ModSh.Map.IsBC.h_eq (u := p.map𝒪.mapLine M) (p.map𝒪.isBC_mapLine M) sq
      (LineBundle.vb M).fp.qc i
  have hpic (M : ((pullback.snd 𝒳.π U.hom).fiber (f.left t)).Line)
      (hM : ((pullback.snd 𝒳.π U.hom).fiber (f.left t)).pic M =
        ((pullback.snd 𝒳.π U.hom).fiberι (f.left t)).picMap L) :
      ((pullback.snd 𝒳.π T.hom).fiber t).pic (p.lineMap M) =
        ((pullback.snd 𝒳.π T.hom).fiberι t).picMap (specializeLine 𝒳 f L) := by
    rw [← Scheme.Hom.picMap_pic, hM, Scheme.Hom.picMap_picMap, specializeLine,
      Scheme.Hom.picMap_picMap, hp]
  constructor
  · rintro ⟨M', hM', hh⟩
    obtain ⟨M, hM⟩ :=
      Scheme.pic_surjective _ (((pullback.snd 𝒳.π U.hom).fiberι (f.left t)).picMap L)
    refine ⟨M, hM, ?_⟩
    obtain ⟨e⟩ := LineBundle.isomorphic_iff_equiv.mp
      (Scheme.pic_eq _ |>.mp ((hpic M hM).trans hM'.symm))
    rw [← key, e.h_eq, hh]
  · rintro ⟨M, hM, hh⟩
    exact ⟨p.lineMap M, hpic M hM, (key M).trans hh⟩

/-- `RelPic.isOpen_setOf_fibreH_zero` over `T = Spec A`, `A` noetherian: the semicontinuity
theorem. -/
lemma isOpen_setOf_fibreH_zero_affine {R A : Type} [CommRing R] [CommRing A]
    [IsNoetherianRing A] (𝒳 : SFT (Spec (.of R))) [IsProper 𝒳.π] [Flat 𝒳.π]
    (π : Spec (.of A) ⟶ Spec (.of R)) (L : Lines 𝒳 (Over.mk π)) (i : ℤ) :
    IsOpen {t : Spec (.of A) | ∃ M : ((pullback.snd 𝒳.π π).fiber t).Line,
      ((pullback.snd 𝒳.π π).fiber t).pic M = ((pullback.snd 𝒳.π π).fiberι t).picMap L ∧
        ModSh.h (k := (Spec (.of A)).residueField t) M.toMod
          ((pullback.snd 𝒳.π π).fiberToSpecResidueField t) i = 0} := by
  set q : pullback 𝒳.π π ⟶ Sp A := pullback.snd 𝒳.π π
  obtain ⟨N, rfl⟩ := Scheme.pic_surjective _ L
  have hN := LineBundle.vb N
  convert isOpen_setOf_h_fiber_lt q hN.fp (hN.flatOver q) i 1 using 1
  ext t
  simp only [Set.mem_ofPred_eq, Nat.lt_one_iff]
  have : CompactSpace (q.fiber t) := inferInstance
  have key : ModSh.h (k := (Spec (.of A)).residueField t) (q.fiberι t |>.lineMap N).toMod
        (q.fiberToSpecResidueField t) i =
      ModSh.h (k := (Spec (.of A)).residueField t) (N.toMod.pb (q.fiberι t))
        (q.fiberToSpecResidueField t) i :=
    ((q.fiberι t).map𝒪.isBC_mapLine N).liftEquiv (N.toMod.isBC_unit (q.fiberι t)) |>.h_eq _ i
  constructor
  · rintro ⟨M, hM, hh⟩
    obtain ⟨e⟩ := LineBundle.isomorphic_iff_equiv.mp
      (Scheme.pic_eq _ |>.mp (hM.trans (Scheme.Hom.picMap_pic _ _)))
    rw [← key, ← e.h_eq, hh]
  · intro hh
    exact ⟨_, (Scheme.Hom.picMap_pic _ _).symm, key.trans hh⟩


/-- For a proper flat `𝒳` over a noetherian ring `R` and a family `L` of line bundles on
`𝒳 ×_R T`, the points `t ∈ T` with `H^i(𝒳_t, L_t) = 0` form an open set. -/
theorem isOpen_setOf_fibreH_zero {R : Type} [CommRing R] [IsNoetherianRing R]
    (𝒳 : SFT (Spec (.of R))) [IsProper 𝒳.π] [Flat 𝒳.π] {T : Over (Spec (.of R))}
    (L : Lines 𝒳 T) (i : ℤ) :
    IsOpen {t : T.left | ∃ M : ((pullback.snd 𝒳.π T.hom).fiber t).Line,
      ((pullback.snd 𝒳.π T.hom).fiber t).pic M =
          ((pullback.snd 𝒳.π T.hom).fiberι t).picMap L ∧
        ModSh.h (k := T.left.residueField t) M.toMod
          ((pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t) i = 0} := by
  rw [isOpen_iff_forall_mem_open]
  intro t ht
  obtain ⟨U, htU, A, _, _, _, g, L₀, hg⟩ := exists_descent_finiteType 𝒳 L t
  have := Algebra.FiniteType.isNoetherianRing R A
  have hiff (u : U.toScheme) : _ ↔ _ :=
    ((fibreH_specialize_iff 𝒳 (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T) L u i 0).symm.trans
      (by rw [← hg])).trans (fibreH_specialize_iff 𝒳 g L₀ u i 0)
  refine ⟨U.ι '' (g.left ⁻¹' _), ?_,
    U.ι.isOpenEmbedding.isOpenMap _
      ((isOpen_setOf_fibreH_zero_affine 𝒳 _ L₀ i).preimage g.left.continuous), ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hiff u).mpr hu
  · refine ⟨⟨t, htU⟩, (hiff ⟨t, htU⟩).mp ?_, rfl⟩
    exact ht

end SectionConjecture.RelPic
