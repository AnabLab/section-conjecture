/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OAI.NumberTheory.Transcendence.Geo.Proj.Renders
import OAI.NumberTheory.Transcendence.Geo.Proj.Jet
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Reading first jets of homogeneous sections

Use all degree-n products of the embedding coordinates. On the complement
of the joining divisor the common factor will be the inverse of its section.
The interpolation argument uses `PSpace.HasCoords.jets_sum` and follows
`SFT.renders_quadratic` in OpenAI/math, commit
25d68c071b4859f800ddbe07a3d51f37830104d2, Geo/Proj/Renders.lean.
Here we allow an invertible common factor and three independent first jets.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JetRead

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open OAI.NumberTheory.Transcendence

variable {K ι κ : Type} [Field K] {X : SchFT K}

private theorem zero_sq (x : X.ratPt) (v : X.π.Tangent x.val)
    {a : X.X.Os x.val.support} (h : a ∈ maximalIdeal _ ^ 2) : v a = 0 := by
  rw [sq] at h
  refine Submodule.smul_induction_on h ?_ ?_
  · intro b hb c hc
    rw [← x.val.ker_evalOs_eq_maximalIdeal, RingHom.mem_ker] at hb hc
    change v (b * c) = 0
    rw [RingHom.Tangent.leibniz, hb, hc, zero_mul, zero_mul, add_zero]
  · intro b c hb hc
    rw [map_add, hb, hc, add_zero]

private theorem realize (x : X.ratPt) (v : X.π.Tangent x.val) (hv : v ≠ 0)
    (a b : K) : ∃ r : X.X.Raw, x.val.eval r = a ∧ v.raw r = b := by
  have h : ∃ u, v.raw u ≠ 0 := by
    by_contra! he
    exact hv (Scheme.Hom.Tangent.ext_raw fun u => he u)
  obtain ⟨u, hu⟩ := h
  let C := X.π.spCoord
  have val (r : K) : x.val.eval (C r) = r := by
    rw [show C = X.π.spCoord from rfl, Scheme.Hom.eval_spCoord, x.property,
      Sp.toRingHom_pt, RingHom.id_apply]
  have der (r : K) : v.raw (C r) = 0 := by
    rw [show C = X.π.spCoord from rfl, Scheme.Hom.spCoord_def,
      Scheme.Hom.Tangent.raw_base]
  refine ⟨C a + C (b / v.raw u) * (u - C (x.val.eval u)), ?_, ?_⟩
  · simp [val]
  · simp only [Scheme.Hom.Tangent.raw_add, Scheme.Hom.Tangent.raw_mul,
      Scheme.Hom.Tangent.raw_sub, der, val, mul_zero, sub_zero, add_zero, zero_add]
    exact div_mul_cancel₀ b hu

/-- Degree-n products in the original embedding, scaled at the point of evaluation. -/
def sections {T : Scheme.{0}} (s : ι → T.Raw) (n : ℕ) (u : T.Raw) (j : Fin n → ι) : T.Raw :=
  (∏ a, s (j a)) * u

/-- The evaluation row and one directional derivative row. -/
def rows (h : ι → X.X.Raw) (x : X.ratPt) (v : X.π.Tangent x.val) :
    (ι → K) × (ι → K) :=
  (fun j => x.val.eval (h j), fun j => v.raw (h j))

variable [Fintype ι] {g : X.X ⟶ PSpace ι} [Mono (prod.lift X.π g)]
  {s : ι → X.X.Raw} {n : ℕ}

/-- Prescribe values and derivatives simultaneously at the given rational points. -/
theorem interpolate (hs : PSpace.HasCoords g s) (u : X.X.Raw) [Fintype κ]
    (x : κ → X.ratPt) (hinj : Function.Injective x)
    (hu : ∀ i, IsUnit (u (x i).val.support))
    (v : ∀ i, X.π.Tangent (x i).val) (hv : ∀ i, v i ≠ 0)
    (hn : Fintype.card κ * 2 ≤ n + 1) (a b : κ → K) :
    ∃ c : (Fin n → ι) → K, ∀ i,
      c ⬝ᵥ (rows (sections s n u) (x i) (v i)).1 = a i ∧
      c ⬝ᵥ (rows (sections s n u) (x i) (v i)).2 = b i := by
  choose r ha hb using fun i => realize (x i) (v i) (hv i) (a i) (b i)
  choose w hw using fun i => (hu i).dvd (a := r i (x i).val.support)
  obtain ⟨c, hc⟩ := hs.jets_sum X.π (x := fun i => (x i).val)
    (fun i => (x i).property) (Subtype.val_injective.comp hinj)
    (m := fun _ => 2) (n := n) (by simpa using hn) w
  refine ⟨c, fun i => ?_⟩
  let e := sections s n u
  have hm : r i (x i).val.support - X.π.linCombo c e (x i).val.support ∈
      maximalIdeal _ ^ 2 := by
    unfold e sections
    rw [X.π.linCombo_mul c (fun j : Fin n → ι => ∏ a, s (j a)) u, Pi.mul_apply, hw,
      mul_comm _ (w i), ← sub_mul]
    exact Ideal.mul_mem_right _ _ (hc i)
  constructor
  · have h := Ideal.pow_le_self (by decide : 2 ≠ 0) hm
    rw [← (x i).val.ker_evalOs_eq_maximalIdeal, RingHom.mem_ker,
      map_sub, ← Scheme.pt.eval_def, ← Scheme.pt.eval_def, sub_eq_zero, ha] at h
    simpa only [Scheme.Hom.linCombo, map_sum, map_mul, Scheme.Hom.eval_spCoord,
      (x i).property, Sp.toRingHom_pt, RingHom.id_apply, e, dotProduct, rows] using h.symm
  · have h := zero_sq (x i) (v i) hm
    rw [map_sub, sub_eq_zero, ← Scheme.Hom.Tangent.raw_apply,
      ← Scheme.Hom.Tangent.raw_apply, hb, SFT.Perturbation.tangent_linCombo] at h
    exact h.symm

/-- The three separation hypotheses of the nodal projection calculation.
The set contains only one chosen directional derivative per point. -/
theorem separates (hs : PSpace.HasCoords g s) (u : X.X.Raw)
    (U : Set X.ratPt) (hu : ∀ x ∈ U, IsUnit (u x.val.support))
    (v : ∀ x : X.ratPt, X.π.Tangent x.val) (hv : ∀ x, v x ≠ 0)
    (hn : 5 ≤ n) :
    let Z := (fun x => rows (sections s n u) x (v x)) '' U
    (∀ p ∈ Z, p.2 ≠ 0) ∧
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      Function.Surjective fun c : (Fin n → ι) → K =>
        (c ⬝ᵥ (p.1 - q.1), c ⬝ᵥ p.2, c ⬝ᵥ q.2)) ∧
    (∀ p ∈ Z, ∀ q ∈ Z, ∀ r ∈ Z, p ≠ q → p ≠ r → q ≠ r →
      Function.Surjective fun c : (Fin n → ι) → K =>
        (c ⬝ᵥ (p.1 - q.1), c ⬝ᵥ (p.1 - r.1))) := by
  let F (x : X.ratPt) := rows (sections s n u) x (v x)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ he
    obtain ⟨c, e⟩ := interpolate hs u (fun _ : Unit => x)
      (Function.injective_of_subsingleton _) (fun _ => hu x hx) (fun _ => v x)
      (fun _ => hv x) (n := n) (by simp; omega) 0 1
    simpa [he] using (e ()).2
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h ⟨a, b, d⟩
    have hxy : x ≠ y := fun he => h (congrArg F he)
    let z : Fin 2 → X.ratPt := ![x, y]
    have iz : Function.Injective z := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [z, hxy, hxy.symm]
    have hz : ∀ i, IsUnit (u (z i).val.support) := by
      intro i
      apply hu
      fin_cases i <;> assumption
    obtain ⟨c, e⟩ := interpolate hs u z iz hz (fun i => v (z i)) (fun i => hv (z i))
      (n := n) (by simp; omega) ![a, 0] ![b, d]
    refine ⟨c, Prod.ext ?_ (Prod.ext (e 0).2 (e 1).2)⟩
    change c ⬝ᵥ ((F (z 0)).1 - (F (z 1)).1) = a
    rw [dotProduct_sub]
    exact (congrArg₂ (· - ·) (e 0).1 (e 1).1).trans (sub_zero a)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩ h₁ h₂ h₃ ⟨a, b⟩
    have hxy : x ≠ y := fun he => h₁ (congrArg F he)
    have hxw : x ≠ w := fun he => h₂ (congrArg F he)
    have hyw : y ≠ w := fun he => h₃ (congrArg F he)
    let z : Fin 3 → X.ratPt := ![x, y, w]
    have iz : Function.Injective z := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [z, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm]
    have hz : ∀ i, IsUnit (u (z i).val.support) := by
      intro i
      apply hu
      fin_cases i <;> assumption
    obtain ⟨c, e⟩ := interpolate hs u z iz hz (fun i => v (z i)) (fun i => hv (z i))
      (n := n) (by simp; omega) ![0, -a, -b] 0
    refine ⟨c, Prod.ext ?_ ?_⟩
    · change c ⬝ᵥ ((F (z 0)).1 - (F (z 1)).1) = a
      rw [dotProduct_sub]
      exact (congrArg₂ (· - ·) (e 0).1 (e 1).1).trans (by simp)
    · change c ⬝ᵥ ((F (z 0)).1 - (F (z 2)).1) = b
      rw [dotProduct_sub]
      exact (congrArg₂ (· - ·) (e 0).1 (e 2).1).trans (by simp)

end SectionConjecture.LogBound.PlaneAnchor.JetRead
