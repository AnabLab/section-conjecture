/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.PlaneMorphism
import SectionConjecture.LogBound.PlaneAnchor.JoiningJets

/-! # The coefficient rows of the plane morphism

Read the numerators at all rational points, and divide by the joining
section only on its nonvanishing chart. A nonvanishing test on the
base-changed curve certifies generation over the original field.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

variable {K : Type} [Field K] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
  (J : JoiningSection C P Q n) [Fintype J.ι]
  (c d : (Fin n → J.ι) → K)

theorem planeSection_eval (x : C.ratPt) :
    x.val.eval (J.planeSection c) = c ⬝ᵥ J.values x := by
  simp only [planeSection, Scheme.Hom.linCombo, map_sum, map_mul, Scheme.Hom.eval_spCoord,
    x.property, Sp.toRingHom_pt, RingHom.id_apply, dotProduct, values, numer]

theorem planeSection_ratio_mul {x : C.ratPt} (hx : x.val.support ∈ J.chart) :
    (c ⬝ᵥ fun j => x.val.eval (J.ratios j)) * x.val.eval J.coord =
      x.val.eval (J.planeSection c) := by
  rw [J.planeSection_eval c]
  simp only [dotProduct, Finset.sum_mul, mul_assoc, J.ratio_mul hx, values]

theorem planeSection_ratio {x : C.ratPt} (hx : x.val.support ∈ J.chart) :
    x.val.eval (J.planeSection c) / x.val.eval J.coord =
      c ⬝ᵥ fun j => x.val.eval (J.ratios j) :=
  (div_eq_iff ((Scheme.isUnit_of_mem_unitOpen hx).map x.val.evalOs).ne_zero).mpr
    (J.planeSection_ratio_mul c hx).symm

section Readings

variable {J c d} (h : (J.L ^ n).Generates (J.planeTriple c d))

theorem planeMap_values (x : C.ratPt) :
    PSpace.Rep (PSpace.relPt ((planeMap h).pt x))
      ![x.val.eval J.coord, c ⬝ᵥ J.values x, d ⬝ᵥ J.values x] := by
  rw [← J.planeSection_eval, ← J.planeSection_eval]
  exact planeMap_rep h x

theorem planeMap_ratios {x : C.ratPt} (hx : x.val.support ∈ J.chart) :
    PSpace.Rep (PSpace.relPt ((planeMap h).pt x))
      ![1, c ⬝ᵥ (fun i => x.val.eval (J.ratios i)), d ⬝ᵥ (fun i => x.val.eval (J.ratios i))] := by
  let u : Kˣ := ((Scheme.isUnit_of_mem_unitOpen hx).map x.val.evalOs).unit
  have hu : (u : K) = x.val.eval J.coord := rfl
  have hn : x.val.eval J.coord ≠ 0 := hu ▸ u.ne_zero
  rw [← J.planeSection_ratio c hx, ← J.planeSection_ratio d hx]
  have eq : u⁻¹ • ![x.val.eval J.coord, x.val.eval (J.planeSection c),
        x.val.eval (J.planeSection d)] =
      ![1, x.val.eval (J.planeSection c) / x.val.eval J.coord,
        x.val.eval (J.planeSection d) / x.val.eval J.coord] := by
    funext i
    change (↑(u⁻¹) : K) * _ = _
    rw [Units.val_inv_eq_inv_val, hu]
    fin_cases i <;> simp [hn, div_eq_mul_inv, mul_comm]
  rw [← eq]
  exact (planeMap_rep h x).unit_smul _

end Readings

section ChangeField

variable {Ω : Type} [Field Ω] {D : SchFT Ω} {σ : K →+* Ω}
  (a : SFT.Cart (Sp.map σ) D C)

local instance : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

omit [Fintype J.ι] in
theorem baseChange_coord_eval (x : D.ratPt) :
    x.val.eval (J.baseChange a).coord = (a.ratEquiv x).val.eval J.coord := by
  rw [J.baseChange_coord, a.ratEquiv_val, Scheme.pt.eval_pt]

theorem baseChange_planeSection_eval (x : D.ratPt) :
    (a.ratEquiv x).val.eval (J.planeSection c) =
      (σ ∘ c) ⬝ᵥ (J.baseChange a).values x := by
  rw [a.ratEquiv_val, Scheme.pt.eval_pt, ← J.baseChange_planeSection c a]
  exact (J.baseChange a).planeSection_eval (σ ∘ c) x

/-- The test on points after one algebraically closed field extension suffices. -/
theorem plane_generates_of_baseChange [IsAlgClosed Ω]
    (hc : ∀ x : D.ratPt, x.val.eval (J.baseChange a).coord = 0 →
      (σ ∘ c) ⬝ᵥ (J.baseChange a).values x ≠ 0) :
    (J.L ^ n).Generates (J.planeTriple c d) := by
  apply J.plane_generates c d σ
  intro y
  obtain ⟨x, rfl⟩ := a.ratEquiv.surjective y
  rw [← J.baseChange_coord_eval a x, J.baseChange_planeSection_eval c a x]
  exact hc x

end ChangeField

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
