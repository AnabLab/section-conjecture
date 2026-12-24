import SectionConjecture.PartI.LocalCoverQuotient
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.RepresentedRelations
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Descent

/-!
# The translation relation on a local cover

In §4 (splitlocal.tex, l.21–75), the subgroup of the torsion of the Jacobian acts freely
on the local cover. We give the equivalence relation used to construct the quotient.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.LocalCover

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}
  {k : Type} [Field k] [Algebra K k] (z : X.Point k)
  {H : Over (Spec (.of k))} {N : ℕ}

/-- A subgroup of the torsion of the Jacobian, specified on points over all test schemes. -/
structure TranslationSubgroup (𝒥 : X.AbelJacobiSystem) (N : ℕ)
    (i : H ⟶ (jac 𝒥 k).toOver) : Prop where
  mono : Mono i
  killed : i ^ N = 1
  one : ∀ {V : Over (Spec (.of k))}, ∃ e : V ⟶ H, e ≫ i = 1
  inv : ∀ {V : Over (Spec (.of k))} (x : V ⟶ H), ∃ y : V ⟶ H, y ≫ i = (x ≫ i)⁻¹
  mul : ∀ {V : Over (Spec (.of k))} (x y : V ⟶ H), ∃ v : V ⟶ H, v ≫ i = (x ≫ i) * (y ≫ i)

namespace TranslationSubgroup

variable {i : H ⟶ (jac 𝒥 k).toOver} (hi : TranslationSubgroup 𝒥 N i)

/-- The target of the action relation on `C_N` sends `(h,c)` to `c + h`. -/
def target : H ⨯ cover 𝒥 z N ⟶ cover 𝒥 z N :=
  translateBy 𝒥 prod.snd (prod.fst ≫ i) (by rw [← MonObj.comp_pow, hi.killed, MonObj.comp_one])

@[reassoc]
theorem target_toCurve : hi.target z ≫ toCurve 𝒥 z N = prod.snd ≫ toCurve 𝒥 z N :=
  translateBy_toCurve _ _ _ _

theorem comp_target {V : Over (Spec (.of k))} (a : V ⟶ H ⨯ cover 𝒥 z N) :
    a ≫ hi.target z = translateBy 𝒥 (a ≫ prod.snd) (a ≫ prod.fst ≫ i)
      (by rw [← MonObj.comp_pow, ← MonObj.comp_pow, hi.killed, MonObj.comp_one, MonObj.comp_one]) :=
  comp_translateBy _ _ _ _ _

theorem lift_target {V : Over (Spec (.of k))} (h : V ⟶ H) (c : V ⟶ cover 𝒥 z N) :
    prod.lift h c ≫ hi.target z = translateBy 𝒥 c (h ≫ i)
      (by rw [← MonObj.comp_pow, hi.killed, MonObj.comp_one]) := by
  simp only [comp_target, prod.lift_snd, prod.lift_fst_assoc]

/-- Freeness follows by cancellation of the Jacobian coordinate. -/
theorem jointlyMono : JointlyMono₂ prod.snd (hi.target z) where
  right_cancellation {Y} a b hs ht := by
    have := hi.mono
    refine prod.hom_ext ?_ hs
    rw [← cancel_mono i, Category.assoc, Category.assoc]
    have h := congrArg (fun u ↦ u ≫ toJac 𝒥 z N) ht
    simp only [comp_target, translateBy_toJac, hs] at h
    exact mul_left_cancel h

/-- The diagonal, inverse, and product in the translation group supply the three
operations on the action relation. -/
theorem relation : Nonempty (CategoryTheory.EquivalenceRelation prod.snd (hi.target z)) := by
  let s : H ⨯ cover 𝒥 z N ⟶ cover 𝒥 z N := prod.snd
  let t := hi.target z
  have := hi.jointlyMono z
  obtain ⟨e, he⟩ := hi.one (V := cover 𝒥 z N)
  obtain ⟨a, ha⟩ := hi.inv (prod.fst : H ⨯ cover 𝒥 z N ⟶ H)
  let u := pullback.fst t s
  let v := pullback.snd t s
  obtain ⟨b, hb⟩ := hi.mul (u ≫ prod.fst) (v ≫ prod.fst)
  refine ⟨{
    r := prod.lift e (𝟙 _)
    reflexivity₁ := prod.lift_snd _ _
    reflexivity₂ := ?_
    s := prod.lift a t
    symmetry₁ := prod.lift_snd _ _
    symmetry₂ := ?_
    c := pullback.cone t s
    isLimit := pullback.isLimit t s
    t := prod.lift b (u ≫ s)
    transitivity₁ := prod.lift_snd _ _
    transitivity₂ := ?_ }⟩
  · simp only [lift_target, he, translateBy_one]
  · apply hom_ext 𝒥 z
    · simp only [lift_target, translateBy_toCurve, t, target_toCurve]
    · rw [lift_target, translateBy_toJac]
      simp only [t, target, translateBy_toJac, ha, mul_inv_cancel_right]
  · change prod.lift b (u ≫ s) ≫ hi.target z = v ≫ hi.target z
    have huv : u ≫ hi.target z = v ≫ s := pullback.condition
    rw [lift_target, hi.comp_target z v]
    simp only [s, hb, Category.assoc] at huv ⊢
    rw [← huv, hi.comp_target, translateBy_translateBy]

/-- The translation relation on the underlying schemes. -/
theorem relation_left :
    Nonempty (CategoryTheory.EquivalenceRelation
      (prod.snd : H ⨯ cover 𝒥 z N ⟶ cover 𝒥 z N).left (hi.target z).left) :=
  (hi.relation z).map
    OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.RepresentedRelations.over_equivalenceRelation_left

end TranslationSubgroup
end SectionConjecture.LocalCover
