/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.PlaneReadings
import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
import OAI.NumberTheory.Transcendence.Geo.Proj.Renders
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Simple critical values for the ratio of the moving coordinates

Adapted from OpenAI/math at commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
`lean/OAI/NumberTheory/Transcendence/Geo/Proj/Renders.lean` (jets and
renders_quadratic) and `lean/OAI/NumberTheory/Transcendence/Deep/Weil/PencilSections.lean`
(generally_ratio). We use all ordered products of any degree at least two,
fix the denominator row of a joining section and retain the SimpleMorse
conclusion on its nonvanishing open subscheme.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Filter

namespace SectionConjecture.LogBound.PlaneAnchor
namespace JetRead

open IsLocalRing

variable {K ι : Type} [Field K] [Fintype ι] {X : SchFT K}
  {g : X.X ⟶ PSpace ι} [Mono (prod.lift X.π g)]
  {s : ι → X.X.Raw} {n : ℕ} {u : X.X.Raw}

private theorem scaled_jets (hs : PSpace.HasCoords g s) (hu : ∀ x, IsUnit (u x))
    {κ : Type} [Fintype κ] (x : κ → X.ratPt) (hinj : Function.Injective x)
    (m : κ → ℕ) (hm : ∑ i, m i ≤ n + 1) (v : ∀ i, X.X.Os (x i).val.support) :
    ∃ c, ∀ i, v i - X.π.linCombo c (sections s n u) (x i).val.support ∈
      maximalIdeal _ ^ m i := by
  choose w hw using fun i => (hu (x i).val.support).dvd (a := v i)
  obtain ⟨c, hc⟩ := hs.jets_sum X.π (x := fun i => (x i).val)
    (fun i => (x i).property) (Subtype.val_injective.comp hinj) hm w
  refine ⟨c, fun i => ?_⟩
  unfold sections
  rw [X.π.linCombo_mul c (fun j : Fin n → ι => ∏ a, s (j a)), Pi.mul_apply, hw,
    mul_comm _ (w i), ← sub_mul]
  exact Ideal.mul_mem_right _ _ (hc i)

/-- Ordered degree-n monomials scaled by any common unit separate points
and prescribe arbitrary germs modulo the cube of a maximal ideal. -/
theorem renders_sections (hs : PSpace.HasCoords g s) (hu : ∀ x, IsUnit (u x))
    (hn : 2 ≤ n) : X.Renders (sections s n u) where
  jet x a := by
    obtain ⟨c, hc⟩ := scaled_jets hs hu (n := n) (fun _ : Unit => x)
      (Function.injective_of_subsingleton _) (fun _ => 3) (by simp; omega) (fun _ => a)
    exact ⟨c, hc ()⟩
  sep x y e := by
    by_contra hxy
    let z : Bool → X.ratPt := fun b => if b then x else y
    have hz : Function.Injective z := by
      rintro (_ | _) (_ | _) h
      · rfl
      · exact (hxy h.symm).elim
      · exact (hxy h).elim
      · rfl
    let v (i : Bool) : X.X.Os (z i).val.support := if i then 1 else 0
    obtain ⟨c, hc⟩ := scaled_jets hs hu (n := n) z hz (fun _ => 1) (by simp; omega) v
    simp_rw [pow_one, ← Scheme.pt.ker_evalOs_eq_maximalIdeal, RingHom.mem_ker,
      map_sub, ← Scheme.pt.eval_def, sub_eq_zero] at hc
    have := X.π.eval_linCombo_congr c _ (z true).val (z false).val
      ((z true).property.trans (z false).property.symm) e
    rw [← hc, ← hc] at this
    simp [v] at this

theorem generally_simple_morse [IsAlgClosed K] [Smooth X.π]
    (hs : PSpace.HasCoords g s) (hu : ∀ x, IsUnit (u x)) (hn : 2 ≤ n)
    (hr : ∀ j, X.X.RegOn Set.univ (sections s n u j)) (h2 : (2 : K) ≠ 0) :
    ∀ᶠ d in generalCoefficients (Fin n → ι) K, X.SimpleMorse (X.π.linCombo d (sections s n u)) :=
  (renders_sections hs hu hn).generally_simple_morse hr h2

end JetRead

namespace JoiningSection

variable {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ}
  (J : JoiningSection C P Q n) [Fintype J.ι] (c d : (Fin n → J.ι) → ℂ)

/-- The open where the second homogeneous coordinate is nonzero. -/
abbrev movingChart := C.X.unitOpen (J.planeSection c)

/-- The third coordinate divided by the second on the moving chart. -/
abbrev movingRatio := J.planeSection d * C.X.rinv (J.planeSection c)

theorem movingChart_affine [IsProper C.π] (hn : 0 < n) :
    IsAffineOpen (J.movingChart c) :=
  (J.veryAmple_pow hn).isAmple.isAffineOpen C.π (J.planeSection_regular c)

theorem movingRatio_regular : C.X.RegOn (J.movingChart c) (J.movingRatio c d) :=
  fun x hx => (J.planeSection_regular d x).mul_rinv (J.planeSection_regular c x)
    (Scheme.isUnit_of_mem_unitOpen hx)

theorem movingRatio_eval (x : C.ratPt) :
    x.val.eval (J.movingRatio c d) = (d ⬝ᵥ J.values x) / (c ⬝ᵥ J.values x) := by
  rw [movingRatio, map_mul, Scheme.pt.eval_rinv, J.planeSection_eval, J.planeSection_eval,
    div_eq_mul_inv]

/-- For each fixed denominator the general numerator gives only Morse
critical points, with pairwise distinct critical values, on its chart. -/
theorem movingRatio_generally_simple_morse [Smooth C.π] (hn : 2 ≤ n) :
    ∀ᶠ d in generalCoefficients (Fin n → J.ι) ℂ,
      (C.openSub (J.movingChart c)).SimpleMorse
        ((C.openImm (J.movingChart c)).hom.rawMap (J.movingRatio c d)) := by
  let B := C.openSub (J.movingChart c)
  let i : B ⟶ C := C.openImm (J.movingChart c)
  have : Smooth B.π := by rw [← i.over]; infer_instance
  have : Mono (prod.lift B.π (i.hom ≫ J.gen.hom)) := by
    rw [← i.over, ← prod.comp_lift]
    infer_instance
  let t := J.planeSection c
  have tu (x : B.X) : IsUnit (i.hom.rawMap t x) :=
    (i.hom.isUnit_rawMap ..).mpr (Scheme.isUnit_of_mem_unitOpen x.property)
  let u := B.X.rinv (i.hom.rawMap t)
  have hu (x : B.X) : IsUnit (u x) :=
    IsUnit.of_mul_eq_one _ ((mul_comm ..).trans (Scheme.mul_rinv (tu x)))
  let s := fun a => i.hom.rawMap (J.s a)
  have eq (j : Fin n → J.ι) :
      JetRead.sections s n u j = i.hom.rawMap (J.numer j) * u := by
    simp only [JetRead.sections, s, numer, map_prod]
  have hr (j) : B.X.RegOn Set.univ (JetRead.sections s n u j) := by
    rw [eq]
    exact fun x _ => ((J.regular_numer j).pull i.hom x).mul_rinv
      ((J.planeSection_regular c).pull i.hom x) (tu x)
  filter_upwards [JetRead.generally_simple_morse (X := B) (J.gen.hasCoords.comp i.hom)
    hu hn hr (by norm_num)] with d hd
  change B.SimpleMorse (i.hom.rawMap (C.π.linCombo d J.numer * C.X.rinv t))
  rw [map_mul, Scheme.Hom.rawMap_rinv, C.π.rawMap_linCombo' d J.numer i.hom B.π i.over,
    ← B.π.linCombo_mul]
  rw [funext eq] at hd
  exact hd

end JoiningSection
end SectionConjecture.LogBound.PlaneAnchor
