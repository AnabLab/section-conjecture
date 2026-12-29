import SectionConjecture.LogBound.PlaneAnchor.GraphUnit
import SectionConjecture.LogBound.PlaneAnchor.LabelledIncidence
import SectionConjecture.LogBound.PlaneAnchor.ContractionPeriod

/-!
# The graph column before contraction of the joining line

C2.16a of #2721. The Q row is retained in the full ordered cone.
The P row is contracted and the other labels stay in place.
This identifies the single boundary class on this cone. For arbitrary
representatives the line primitive in `contraction_period` is still needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies
open SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {K₀ : Cell (SchFT H.A)} {C J : SchFT H.A}
local notation "T" => single (SFT.base (Sp H.A))
local notation "K" => K₀.plus T

/-- Pull the signed class of #4025 into the uncontracted incidence cone.
The attachment and self-node rows in K₀ are arbitrary. In the application
`f` is the full map of `labelled_incidence` and J is the joining line. -/
theorem graph_contraction
    (P Q : SFT.base (Sp H.A) ⟶ C) (jP jQ : SFT.base (Sp H.A) ⟶ J)
    (f : (K).plus T ⟶ (single C).plus (single J))
    (p : plus.inr K T ≫ f = plus.lift (singleMap P) (-singleMap jP))
    (q : plus.inr K₀ T ≫ plus.inl K T ≫ f = plus.lift (singleMap Q) (-singleMap jQ)) :
  let b := plus.desc (𝟙 (single C)) (singleMap J.toBase ≫ singleMap P)
  let g := plus.inl K T ≫ f ≫ b
  let col := plus.fst K T ≫ (-plus.snd K₀ T)
  ∃ sq : plus.fst K T ≫ g = f ≫ b,
    let u := coneMap f g (plus.fst K T) b sq
    plus.inr K₀ T ≫ g = singleMap Q - singleMap P ∧
    (∀ (x : (Sp H.A).pt ℂ) (a : ℚ),
      pullB x ℚ 1 u (graphB g x (unitB x ℚ a)) =
        δB x ℚ f (zero_add 1) (pullB x ℚ 0 col (unitB x ℚ a))) ∧
    (∀ j, pullN 1 u (graphN g j) =
      coneδ (Geo.N H.A) f (zero_add 1) (pullN 0 col
        ((Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0
          (fieldUnit H j)))) ∧
    ∀ (x : (Sp H.A).pt ℂ) (R : Type) [CommRing R],
      Function.Surjective (pullB x R 0 (singleMap J.toBase)) →
      Subsingleton ((single J).HB x R 1) →
      Function.Bijective (pullB x R 1 u) := by

  intro b g col
  have sec (j : SFT.base (Sp H.A) ⟶ J) :
      singleMap j ≫ singleMap J.toBase = 𝟙 T := by
    rw [← singleMap_comp, Subsingleton.elim (j ≫ J.toBase) (𝟙 _), singleMap_id]
  obtain ⟨sq, bij⟩ :=
    contract_attachment f (singleMap P) (singleMap jP) (singleMap J.toBase) (sec jP) p
  refine ⟨sq, ?_, ?_, ?_, fun x R _ => bij x R⟩
  · dsimp only [g, b]
    rw [reassoc_of% q, LabelledIncidence.lift_desc, Category.comp_id,
      Preadditive.neg_comp, reassoc_of% (sec jQ), sub_eq_add_neg]
  · intro x a
    dsimp only [col]
    rw [pullB, pullB, pullS_comp_apply]
    exact (δS_pullS (SFT.anFunctor x) ℚ f g (plus.fst K T) b sq (zero_add 1) _).symm
  · intro j
    dsimp only [col]
    rw [PeriodRelations.Marked.pullN_comp]
    exact (DFunLike.congr_fun ((coneLES_naturality (Geo.N H.A) f g (plus.fst K T) b sq).comm_δ
      (zero_add 1)) _).symm

end SectionConjecture.LogBound.PlaneAnchor.Relative
