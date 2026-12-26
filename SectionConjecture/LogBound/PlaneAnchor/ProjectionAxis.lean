/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.Pencil

/-! # Finiteness of the projection to the abscissa

The stored plane triple is [s₀ : s₁ : s₂]. The affine equation uses x = s₂/s₁,
y = s₀/s₁, so the projection to x uses the last two sections.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
  (J : JoiningSection C P Q n) [Fintype J.ι]
  (c d : (Fin n → J.ι) → K)

/-- Projective coordinates [X : Z]. -/
def axisPair : Fin 2 → C.X.Raw := ![J.planeSection d, J.planeSection c]

variable {D : SchFT ℂ} {σ : K →+* ℂ} (a : SFT.Cart (Sp.map σ) D C)

local instance : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

/-- Avoidance of the projection centre on one complex fibre suffices over K. -/
theorem axis_generates (hv : RowSelection.Vertical (J.baseChange a) (σ ∘ c) (σ ∘ d)) :
    (J.L ^ n).Generates (J.axisPair c d) := by
  have reg (i : Fin 2) : (J.L ^ n).Reg (J.axisPair c d i) := by
    fin_cases i
    · exact J.planeSection_regular d
    · exact J.planeSection_regular c
  refine ⟨reg, fun z => ?_⟩
  let U := C.X.unitOpen (J.planeSection c) ⊔ C.X.unitOpen (J.planeSection d)
  suffices z ∈ U by
    rcases this with h | h
    · exact ⟨1, (J.planeSection_regular c).mem_unitOpen.mp h⟩
    · exact ⟨0, (J.planeSection_regular d).mem_unitOpen.mp h⟩
  by_contra hz
  obtain ⟨y, hy⟩ := C.π.exists_geom_of_locallyClosed (Sp.pt σ)
    (U := (U : Set C.X)ᶜ) ⟨z, hz⟩ U.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨x, rfl⟩ := a.ratEquiv.surjective y
  apply hy
  change _ ∈ C.X.unitOpen (J.planeSection c) ∨ _ ∈ C.X.unitOpen (J.planeSection d)
  rw [(J.planeSection_regular c).mem_unitOpen, (J.planeSection_regular d).mem_unitOpen,
    ← isUnit_map_iff (a.ratEquiv x).val.evalOs,
    ← isUnit_map_iff (a.ratEquiv x).val.evalOs (J.planeSection d _),
    ← (a.ratEquiv x).val.eval_def, ← (a.ratEquiv x).val.eval_def,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, J.baseChange_planeSection_eval c a x,
    J.baseChange_planeSection_eval d a x]
  refine or_iff_not_imp_left.mpr fun h he => hv.centre x ?_ ?_
  · exact ((J.baseChange a).planeSection_eval (σ ∘ c) x).trans (not_ne_iff.mp h)
  · exact ((J.baseChange a).planeSection_eval (σ ∘ d) x).trans he

variable {J c d}

/-- The projective map for [X : Z] in the same plane model. -/
def axisMap (h : (J.L ^ n).Generates (J.axisPair c d)) :
    C ⟶ PSpace.rel (Fin 2) (Sp K) := PSpace.relLift C h.hom

theorem axisMap_finite [IsProjective C.π] (h : (J.L ^ n).Generates (J.axisPair c d))
    (hn : 0 < n) : IsFinite (axisMap h).hom := by
  have := IsProjective.isProper C.π
  have := QuasiCompact.compactSpace_of_compactSpace C.π
  exact h.isFinite C.π (J.veryAmple_pow hn).isAmple

theorem axisMap_rep (h : (J.L ^ n).Generates (J.axisPair c d))
    {F : Type} [Field F] {s : (Sp K).pt F} (x : C.pt s) :
    PSpace.Rep (PSpace.relPt ((axisMap h).pt x))
      ![x.val.eval (J.planeSection d), x.val.eval (J.planeSection c)] := by
  rw [axisMap, PSpace.relPt_relLift]
  have he : (fun i => x.val.eval (J.axisPair c d i)) =
      ![x.val.eval (J.planeSection d), x.val.eval (J.planeSection c)] := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact h.hasCoords.rep x.val

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
