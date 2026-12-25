import SectionConjecture.Standard.RelativePicFunctor

/-!
# Changing the parameter scheme of the relative Picard functor

Lemmas on `RelPic.changeParam`, `RelPic.specializeLine` and `RelPic.normalize`, used for the open
chart `RelPic.exists_isOpenChart_of_isUniversalDivisor` in `RelativePicChart.lean`:

* `RelPic.specializeLine_id`: pulling back along the identity;
* `RelPic.changeParam_comp`: `changeParam` is compatible with composition;
* `RelPic.isPullback_changeParam`: `𝒳 ×_S T′ → 𝒳 ×_S T` is the base change of `f : T′ → T`;
* `RelPic.normalize_eq_normalize_iff`: two families have the same normalization exactly when
  they differ by a class from the parameter scheme.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.RelPic

variable {S : Scheme.{0}} (𝒳 : SFT S) {T U V : Over S}

/-- Pulling a family back along the identity of the parameter scheme does not change it. -/
@[simp] lemma specializeLine_id (L : Lines 𝒳 T) : specializeLine 𝒳 (𝟙 T) L = L := by
  rw [specializeLine, show changeParam 𝒳 (𝟙 T) = 𝟙 _ from pullback.hom_ext (by simp) (by simp)]
  simp

/-- `changeParam` is compatible with composition. -/
lemma changeParam_comp (f : T ⟶ U) (g : U ⟶ V) :
    changeParam 𝒳 (f ≫ g) = changeParam 𝒳 f ≫ changeParam 𝒳 g :=
  pullback.hom_ext (by simp) (by simp)

/-- The map `𝒳 ×_S T → 𝒳 ×_S U` induced by `f : T → U` is the base change of `f`. -/
lemma isPullback_changeParam (f : T ⟶ U) :
    IsPullback (changeParam 𝒳 f) (pullback.snd 𝒳.π T.hom) (pullback.snd 𝒳.π U.hom) f.left :=
  IsPullback.of_right (by simpa using IsPullback.of_hasPullback 𝒳.π T.hom)
    (changeParam_snd 𝒳 f) (IsPullback.of_hasPullback 𝒳.π U.hom)

variable (s : SFT.base S ⟶ 𝒳)

/-- Two families on `𝒳 ×_S T` have the same normalization along `s` exactly when they differ by
the pullback of a class on `T`. -/
lemma normalize_eq_normalize_iff {L L' : Lines 𝒳 T} :
    normalize 𝒳 s L = normalize 𝒳 s L' ↔ ∃ N : T.left.Pic, L' = L + twist 𝒳 N := by
  constructor
  · intro h
    refine ⟨atBase 𝒳 s L' - atBase 𝒳 s L, ?_⟩
    rw [normalize_apply, normalize_apply] at h
    calc L' = (L' - twist 𝒳 (atBase 𝒳 s L')) + twist 𝒳 (atBase 𝒳 s L') := by abel
      _ = (L - twist 𝒳 (atBase 𝒳 s L)) + twist 𝒳 (atBase 𝒳 s L') := by rw [h]
      _ = L + twist 𝒳 (atBase 𝒳 s L' - atBase 𝒳 s L) := by rw [map_sub]; abel
  · rintro ⟨N, rfl⟩
    rw [map_add, normalize_apply 𝒳 s (twist 𝒳 N), atBase_twist, sub_self, add_zero]

end SectionConjecture.RelPic
