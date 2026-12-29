import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems

/-!
# Surjectivity on relative panels under partial normalization

A square of cells induces a map of cones. A diagram chase in the two long exact cone
sequences gives surjectivity of its pullback in one degree, and the panel map supplied by
`MarkedGeneratorLaws.panel_map` inherits it through the Betti markings at one mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies

section Matrix

variable {K : Type*} [CommRing K] {n l : Type*} [Fintype n] [Fintype l]
  {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {A : Matrix l n K} {φ : M →ₗ[K] N} {b : Basis n K M} {c : Basis l K N}

lemma expresses_comp_equivFun_symm (h : Expresses A (φ ∘ b) c) :
    ⇑φ ∘ ⇑b.equivFun.symm = ⇑c.equivFun.symm ∘ A.mulVec := by
  funext v
  simp only [Function.comp_apply, Basis.equivFun_symm_apply, map_sum, map_smul]
  exact h.mulVec v

/-- A matrix expressing a linear map between two bases is onto exactly when the map is. -/
lemma mulVec_surjective_iff_of_expresses (h : Expresses A (φ ∘ b) c) :
    Function.Surjective A.mulVec ↔ Function.Surjective φ := by
  rw [← EquivLike.comp_surjective A.mulVec c.equivFun.symm, ← expresses_comp_equivFun_symm h,
    EquivLike.surjective_comp]

/-- A matrix expressing a linear map between two bases is injective exactly when the map is. -/
lemma mulVec_injective_iff_of_expresses (h : Expresses A (φ ∘ b) c) :
    Function.Injective A.mulVec ↔ Function.Injective φ := by
  rw [← EquivLike.comp_injective A.mulVec c.equivFun.symm, ← expresses_comp_equivFun_symm h,
    EquivLike.injective_comp]

end Matrix

section Cone

open Cell

variable {C : Type*} [Category* C] (F : C ⥤ TopCat.{0}) (R : Type) [Ring R]
  {U X V Y : Cell C} {f : U ⟶ X} {g : V ⟶ Y} {a : U ⟶ V} {b : X ⟶ Y}
  (sq : a ≫ g = f ≫ b) {i j : ℤ} (e : i + 1 = j)

include e

/-- The map of cones is onto in degree `j` when `a` is onto in degree `j - 1`, `b` is onto
in degree `j` and `V` has no cohomology in degree `j`. -/
lemma pullS_coneMap_surjective (ha : Function.Surjective (pullS F R i a))
    (hb : Function.Surjective (pullS F R j b)) (hv : Subsingleton (V.HS F R j)) :
    Function.Surjective (pullS F R j (coneMap f g a b sq)) := by
  intro z
  obtain ⟨y, hy⟩ := hb (pullS F R j (inCone f) z)
  obtain ⟨w, hw⟩ := (exact_pullS_pullS F R g j y).mp (Subsingleton.elim _ _)
  have h1 : pullS F R j (inCone f) (z - pullS F R j (coneMap f g a b sq) w) = 0 := by
    rw [map_sub, ← pullS_comp_apply, inCone_coneMap, pullS_comp_apply, hw, hy, sub_self]
  obtain ⟨u, hu⟩ := (exact_δS_pullS F R f e _).mp h1
  obtain ⟨v, rfl⟩ := ha u
  refine ⟨w + δS F R g e v, ?_⟩
  rw [map_add, ← δS_pullS F R f g a b sq e, hu, add_sub_cancel]

end Cone

variable {H : Hall} {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
  {U X V Y : Cell (SchFT H.A)} (f : U ⟶ X) (g : V ⟶ Y)
  (a : U ⟶ V) (b : X ⟶ Y) (sq : a ≫ g = f ≫ b)
  {m : Marking H n (Cell.cone g) 1} {k : Marking H l (Cell.cone f) 1}
  {d : Basis n H.A ((Cell.cone g).HN 1)} {e : Basis l H.A ((Cell.cone f).HN 1)}
  {P : Panel 2 H n} {Q : Panel 2 H l}

/-- In C2 the source uses the incidence cone after contracting the joining line
to P. Select the row Q − P. For a zero-residue representative with line part
dF_J its entry is y_Q − y_P + F_J(j_Q) − F_J(j_P). The path Q → P uses −δ(1)
as positive generator. These conventions enter through the supplied frames. -/
theorem normalize_epi [MarkedGeneratorLaws]
    (hf : Compatible (Cell.cone f)) (hg : Compatible (Cell.cone g))
    (hp : m.DefinesPeriodFrame d P) (hq : k.DefinesPeriodFrame e Q)
    (s₀ : H.Mark)
    (ha : Function.Surjective (Cell.pullB (H.seat (H.loc s₀)) ℚ 0 a))
    (hb : Function.Surjective (Cell.pullB (H.seat (H.loc s₀)) ℚ 1 b))
    (hv : Subsingleton (V.HB (H.seat (H.loc s₀)) ℚ 1)) :
    ∃ j : P.Map Q, j.Epi ∧
      Expresses j.dR (Cell.pullN 1 (Cell.coneMap f g a b sq) ∘ d) e ∧
      ∀ s, Expresses j.β
        (Cell.pullB (H.seat (H.loc s)) ℚ 1 (Cell.coneMap f g a b sq) ∘ m.b s) (k.b s) := by
  obtain ⟨j, hdR, hβ⟩ := MarkedGeneratorLaws.panel_map hg hf hp hq (Cell.coneMap f g a b sq)
  refine ⟨j, ?_, hdR, hβ⟩
  change Function.Surjective j.β.mulVec
  exact (mulVec_surjective_iff_of_expresses (hβ s₀)).mpr
    (pullS_coneMap_surjective _ _ sq (zero_add 1) ha hb hv)

end SectionConjecture.LogBound.PlaneAnchor.Relative
