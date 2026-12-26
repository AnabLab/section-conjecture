/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.Denominator

/-! # Choosing the third plane coordinate

For a fixed transverse denominator disjoint from the joining divisor,
the numerator must avoid its zeros and distinguish the joining points.
The same linear test separates the poles in the chart where the joining
coordinate is nonzero.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry Filter
open AlgebraicGeometry.Scheme.IdealSheafData

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

variable {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ}
  {J : JoiningSection C P Q n} [Fintype J.ι] {c : (Fin n → J.ι) → ℂ}

/-- The zero scheme of the denominator is étale of finite type over the field. -/
theorem finite_denominator_zero (hc : J.Denominator c) (hd : ∀ z, C.π.rdim z = 1) :
    Set.Finite {x : C.ratPt | x.val.eval (J.planeSection c) = 0} := by
  obtain ⟨I, hs, hI⟩ := hc.2
  let D := C.closedSub I
  have : Smooth D.π := (SFT.snc_closedSub hI none).smooth
  have : Etale D.π := Scheme.Hom.etale_iff_forall_etaleAt.mpr fun z =>
    (D.π.smoothAt z).etaleAt (SFT.pureDim_closedSub hI none hd z)
  have : LocallyQuasiFinite D.π := by
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    exact top_unique fun z _ => (D.π.etaleAt z).quasiFiniteAt
  have : IsFinite D.π := IsFinite.of_locallyQuasiFinite D.π
  have : Finite D.ratPt := D.π.finite_pointsFiber (Sp.pt (.id ℂ))
  refine (Set.finite_range ((C.closedImm I).pt : D.ratPt → C.ratPt)).subset ?_
  intro x hx
  have hl : x.val ∈ Set.range (C.closedImm I).hom.pt := by
    rw [Scheme.Hom.range_pt_support, SFT.closedImm_hom, range_subschemeι]
    change x.val.support ∈ I.support
    rw [mem_support_iff_stalk_ne_top, hs, Ne, Ideal.span_singleton_eq_top,
      ← isUnit_map_iff x.val.evalOs, ← x.val.eval_def, isUnit_iff_ne_zero, not_ne_iff]
    exact hx
  obtain ⟨y, hy⟩ := hl
  exact ⟨⟨y, by rw [← (C.closedImm I).pt_over, hy, x.property]⟩, Subtype.ext hy⟩

/-- For any fixed nonzero weights on finitely many points, a general row
gives pairwise distinct ratios to those weights. -/
private theorem generally_separate (J : JoiningSection C P Q n) [Fintype J.ι]
    {S : Set C.ratPt} (hS : S.Finite) (a : C.ratPt → ℂ) (ha : ∀ x ∈ S, a x ≠ 0)
    (hn : 0 < n) :
    ∀ᶠ d in generalCoefficients (Fin n → J.ι) ℂ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      a x * (d ⬝ᵥ J.values y) ≠ a y * (d ⬝ᵥ J.values x) := by
  refine hS.eventually_all.mpr fun x hx => hS.eventually_all.mpr fun y _ => ?_
  by_cases hxy : x = y
  · exact Eventually.of_forall fun _ h => (h hxy).elim
  let w := a x • J.values y - a y • J.values x
  have eq (d) : d ⬝ᵥ w = a x * (d ⬝ᵥ J.values y) - a y * (d ⬝ᵥ J.values x) := by
    simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hw : ∃ i, w i ≠ 0 := by
    obtain ⟨d, he⟩ := J.two_values hn hxy (0, 1)
    have ex : d ⬝ᵥ J.values x = 0 := congrArg Prod.fst he
    have ey : d ⬝ᵥ J.values y = 1 := congrArg Prod.snd he
    by_contra! h
    have hz : d ⬝ᵥ w = 0 := by simp [dotProduct, h]
    rw [eq, ey, ex, mul_one, mul_zero, sub_zero] at hz
    exact ha x hx hz
  filter_upwards [eventually_sum_ne_zero ℂ 0 hw] with d hd
  intro _
  rw [← sub_ne_zero, ← eq]
  simpa only [dotProduct, zero_add, smul_eq_mul] using hd

/-- A general numerator is nonvanishing at the poles and separates the
joining points after division by the fixed denominator. -/
theorem generally_numerator [Smooth C.π] [IsProjective C.π] (hc : J.Denominator c)
    (hd : ∀ z, C.π.rdim z = 1) (hn : 0 < n) :
    ∀ᶠ d in generalCoefficients (Fin n → J.ι) ℂ,
      (∀ x : C.ratPt, x.val.eval (J.planeSection c) = 0 →
        x.val.eval (J.planeSection d) ≠ 0) ∧
      (∀ x y : C.ratPt, x.val.eval J.coord = 0 → y.val.eval J.coord = 0 → x ≠ y →
        (c ⬝ᵥ J.values x) * (d ⬝ᵥ J.values y) ≠ (c ⬝ᵥ J.values y) * (d ⬝ᵥ J.values x)) := by
  have h₁ := (finite_denominator_zero hc hd).eventually_all.mpr fun x _ => J.generally_nonzero x
  have hS : Set.Finite {x : C.ratPt | x.val.eval J.coord = 0} := RowSelection.finite_zero J hd
  have h₂ := J.generally_separate hS (fun x => c ⬝ᵥ J.values x)
    (fun x hx => by rw [← J.planeSection_eval]; exact hc.1 x hx) hn
  filter_upwards [h₁, h₂] with d h₁ h₂
  exact ⟨h₁, fun x y hx hy => h₂ x hx y hy⟩

/-- On the pole divisor of s₀/s₁ the ratios s₂/s₀ are pairwise distinct. -/
theorem generally_distinct_poles (hc : J.Denominator c) (hd : ∀ z, C.π.rdim z = 1)
    (hn : 0 < n) :
    ∀ᶠ d in generalCoefficients (Fin n → J.ι) ℂ, ∀ x y : C.ratPt,
      x.val.eval (J.planeSection c) = 0 → y.val.eval (J.planeSection c) = 0 → x ≠ y →
      x.val.eval (J.planeSection d) / x.val.eval J.coord ≠
        y.val.eval (J.planeSection d) / y.val.eval J.coord := by
  have nz (x : C.ratPt) (hx : x.val.eval (J.planeSection c) = 0) :
      x.val.eval J.coord ≠ 0 := fun h => hc.1 x h hx
  filter_upwards [J.generally_separate (finite_denominator_zero hc hd)
    (fun x => x.val.eval J.coord) nz hn] with d h
  intro x y hx hy hxy he
  apply h x hx y hy hxy
  rw [J.planeSection_eval, J.planeSection_eval] at he
  exact (mul_comm ..).trans (((div_eq_div_iff (nz x hx) (nz y hy)).mp he).symm.trans
    (mul_comm ..))

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
