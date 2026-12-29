import SectionConjecture.LogBound.PlaneAnchor.MovingMorse
import SectionConjecture.LogBound.PlaneAnchor.ProjectionRows

/-!
# The line at infinity and the first affine coordinate

Keep the joining section s₀. For a general denominator s₁ its divisor is
transverse and misses the joining divisor. On s₁ ≠ 0 the function s₀/s₁
has finite fibres, also after reading the monomials and their derivatives.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

variable {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ}
  (J : JoiningSection C P Q n) [Fintype J.ι]

/-- A section with only simple zeros, disjoint from the joining divisor. -/
def Denominator (c : (Fin n → J.ι) → ℂ) : Prop :=
  (∀ x : C.ratPt, x.val.eval J.coord = 0 → x.val.eval (J.planeSection c) ≠ 0) ∧
    ∃ I : C.X.IdealSheafData,
      (∀ x, I.stalk x = Ideal.span {J.planeSection c x}) ∧
      C.π.SNC (fun j : Option Empty => j.elim I (fun _ => ⊥))

theorem generally_nonzero (x : C.ratPt) :
    ∀ᶠ c in generalCoefficients (Fin n → J.ι) ℂ, x.val.eval (J.planeSection c) ≠ 0 := by
  have hv : ∃ i, J.values x i ≠ 0 := by
    by_contra! he
    obtain ⟨c, hc⟩ := J.one_value x
    exact hc (by simp [dotProduct, he])
  simpa only [J.planeSection_eval, dotProduct, zero_add, smul_eq_mul] using
    eventually_sum_ne_zero ℂ 0 hv

theorem generally_denominator [IsProjective C.π] [Smooth C.π]
    (hd : ∀ z, C.π.rdim z = 1) (hn : 0 < n) :
    ∀ᶠ c in generalCoefficients (Fin n → J.ι) ℂ, J.Denominator c := by
  have := IsProjective.isProper C.π
  have := QuasiCompact.compactSpace_of_compactSpace C.π
  have h : C.π.SNC (fun _ : Empty => ⊥) := Scheme.Hom.snc_empty.mpr inferInstance
  have hj (x : C.X) : C.π.JetSeparatesAt x J.numer :=
    (J.gen.hasCoords.jetSeparatesAt C.π x).pow hn
  have h₁ := h.bertini (LineBundle.reg_zero _) J.regular_numer hj
  let A := {x : C.ratPt // x.val.eval J.coord = 0}
  have : Finite A := RowSelection.finite_zero J hd
  have h₂ := eventually_all.mpr fun x : A => J.generally_nonzero x.val
  filter_upwards [h₁, h₂] with c hc he
  obtain ⟨I, hs, hI⟩ := hc
  simp only [zero_add] at hs
  exact ⟨fun x hx => he ⟨x, hx⟩, I, hs, hI⟩

variable {J} {c : (Fin n → J.ι) → ℂ}

/-- The base-point-free pencil is finite. Here we use the plane triple with
its last two entries equal. -/
theorem finite_pencil [IsProjective C.π] (hc : J.Denominator c) (hn : 0 < n) (t : ℂ) :
    Set.Finite {x : C.ratPt | x.val.support ∈ J.movingChart c ∧
      x.val.eval J.coord / x.val.eval (J.planeSection c) = t} := by
  have h := J.plane_generates c c (RingHom.id ℂ) hc.1
  have : IsFinite (planeMap h).hom := planeMap_finite h hn
  let S := {x : C.ratPt | x.val.support ∈ J.movingChart c ∧
    x.val.eval J.coord / x.val.eval (J.planeSection c) = t}
  change S.Finite
  rcases S.eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [he]
    exact Set.finite_empty
  have finite : Set.Finite {x : C.ratPt | (planeMap h).pt x = (planeMap h).pt y} :=
    (planeMap h).finite_pointsFiber _
  refine finite.subset fun x hx => ?_
  apply PSpace.relPt_injective
  apply ((planeMap_rep h x).eq_iff_cross (planeMap_rep h y)).mpr
  have nz (z : C.ratPt) (hz : z ∈ S) : z.val.eval (J.planeSection c) ≠ 0 :=
    ((Scheme.isUnit_of_mem_unitOpen hz.1).map z.val.evalOs).ne_zero
  have eq := (div_eq_div_iff (nz x hx) (nz y hy)).mp (hx.2.trans hy.2.symm)
  rw [mul_comm (y.val.eval J.coord)] at eq
  intro i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact eq | exact eq.symm

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
