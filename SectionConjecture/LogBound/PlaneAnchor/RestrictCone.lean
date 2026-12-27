import SectionConjecture.LogBound.PlaneAnchor.NormalizeCone

/-!
# Injectivity for pointed abelian restriction on relative panels

A diagram chase in the two long exact cone sequences gives injectivity of the pullback
along a map of cones in one degree. The panel map supplied by
`MarkedGeneratorLaws.panel_map` inherits it through the Betti markings at one mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies

section Cone

open Cell

variable {C : Type*} [Category* C] (F : C ⥤ TopCat.{0}) (R : Type) [Ring R]
  {U X V Y : Cell C} {f : U ⟶ X} {g : V ⟶ Y} {a : U ⟶ V} {b : X ⟶ Y}
  (sq : a ≫ g = f ≫ b) {i j : ℤ} (e : i + 1 = j)

include e

/-- The map of cones is injective in degree `j` when `a` is injective and `b` is onto in
degree `j - 1`, and `b` is injective in degree `j`. -/
lemma pullS_coneMap_injective (ha : Function.Injective (pullS F R i a))
    (hb₀ : Function.Surjective (pullS F R i b)) (hb₁ : Function.Injective (pullS F R j b)) :
    Function.Injective (pullS F R j (coneMap f g a b sq)) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 : pullS F R j (inCone g) w = 0 := hb₁ (by
    rw [← pullS_comp_apply, ← inCone_coneMap f g a b sq, pullS_comp_apply, hw, map_zero,
      map_zero])
  obtain ⟨v, rfl⟩ := (exact_δS_pullS F R g e w).mp h1
  have h2 : δS F R f e (pullS F R i a v) = 0 := by rw [δS_pullS F R f g a b sq e, hw]
  obtain ⟨x, hx⟩ := (exact_pullS_δS F R f e _).mp h2
  obtain ⟨y, rfl⟩ := hb₀ x
  have h3 : pullS F R i g y = v := ha (by rw [← pullS_comp_apply, sq, pullS_comp_apply, hx])
  rw [← h3]
  exact (exact_pullS_δS F R g e _).mpr ⟨y, rfl⟩

end Cone

variable {H : Hall} {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
  {U X V Y : Cell (SchFT H.A)} (f : U ⟶ X) (g : V ⟶ Y)
  (a : U ⟶ V) (b : X ⟶ Y) (sq : a ≫ g = f ≫ b)
  {m : Marking H n (Cell.cone g) 1} {k : Marking H l (Cell.cone f) 1}
  {d : Basis n H.A ((Cell.cone g).HN 1)} {e : Basis l H.A ((Cell.cone f).HN 1)}
  {P : Panel 2 H n} {Q : Panel 2 H l}

/-- Use the same pointed frame as the normalization map in C2. The incidence
is Q − P and the path Q → P has positive generator −δ(1). The frame inherited
from the contraction retains the line contribution F_J(j_Q) − F_J(j_P). -/
theorem restrict_mono [MarkedGeneratorLaws]
    (hf : Compatible (Cell.cone f)) (hg : Compatible (Cell.cone g))
    (hp : m.DefinesPeriodFrame d P) (hq : k.DefinesPeriodFrame e Q)
    (s₀ : H.Mark)
    (ha : Function.Injective (Cell.pullB (H.seat (H.loc s₀)) ℚ 0 a))
    (hb₀ : Function.Surjective (Cell.pullB (H.seat (H.loc s₀)) ℚ 0 b))
    (hb₁ : Function.Injective (Cell.pullB (H.seat (H.loc s₀)) ℚ 1 b)) :
    ∃ j : P.Map Q, j.Mono ∧
      Expresses j.dR (Cell.pullN 1 (Cell.coneMap f g a b sq) ∘ d) e ∧
      ∀ s, Expresses j.β
        (Cell.pullB (H.seat (H.loc s)) ℚ 1 (Cell.coneMap f g a b sq) ∘ m.b s) (k.b s) := by
  obtain ⟨j, hdR, hβ⟩ := MarkedGeneratorLaws.panel_map hg hf hp hq (Cell.coneMap f g a b sq)
  refine ⟨j, ?_, hdR, hβ⟩
  change Function.Injective j.β.mulVec
  exact (mulVec_injective_iff_of_expresses (hβ s₀)).mpr
    (pullS_coneMap_injective _ _ sq (zero_add 1) ha hb₀ hb₁)

end SectionConjecture.LogBound.PlaneAnchor.Relative
