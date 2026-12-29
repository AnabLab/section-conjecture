import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import OAI.NumberTheory.Transcendence.Geo.An.CP

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial

/-- The affine chart Z = 1 omits at most finitely many points on
the curve in the original projective coordinates [Y,Z,X]. -/
theorem infinity_points {d : ℕ} (a : Terms d → ℂ)
    (hc : eval ![1, 0, 0] (form a) ≠ 0) :
    Set.Finite {x : (model a).sft.ratPt |
      x.val.support ∉ (model a).j ⁻¹ᵁ PSpace.chart (1 : Fin 3)} := by
  classical
  set F := form a
  let h : Polynomial ℂ := eval₂ Polynomial.C ![1, 0, Polynomial.X] F
  have hh (t : ℂ) : h.eval t = eval ![1, 0, t] F := by
    simp only [h, polynomial_eval_eval₂]
    congr 1
    · ext; simp
    · funext i; fin_cases i <;> simp
  have h0 : h ≠ 0 := fun e => hc (by simpa [hh] using congrArg (Polynomial.eval 0) e)
  let s : (Sp ℂ).pt ℂ := Sp.pt (RingHom.id ℂ)
  let f : (model a).sft.ratPt → (PSpace (Fin 3)).pt ℂ := fun x => (model a).j.pt x.val
  have hf : Function.Injective f := (model a).injective_incl s
  let A : Set ((PSpace (Fin 3)).pt ℂ) := {p | PSpace.InChart p 0 ∧
    PSpace.normVec 0 p 1 = 0 ∧ (PSpace.normVec 0 p 2 : ℂ) ∈ {t | h.IsRoot t}}
  let B : Set ((PSpace (Fin 3)).pt ℂ) := {p | PSpace.InChart p 2 ∧
    PSpace.normVec 2 p 0 = 0 ∧ PSpace.normVec 2 p 1 = 0}
  have hA : A.Finite := by
    refine Set.Finite.of_finite_image (f := fun p => PSpace.normVec 0 p 2)
      ((Polynomial.finite_setOfPred_isRoot h0).subset ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩; exact hp.2.2
    · intro p hp q hq e
      refine hp.1.ext hq.1 fun j => ?_
      fin_cases j
      · simp [hp.1.normVec_self, hq.1.normVec_self]
      · simp [hp.2.1, hq.2.1]
      · exact e
  have hB : B.Finite := by
    refine Set.Subsingleton.finite fun p hp q hq => hp.1.ext hq.1 fun j => ?_
    fin_cases j
    · simp [hp.2.1, hq.2.1]
    · simp [hp.2.2, hq.2.2]
    · simp [hp.1.normVec_self, hq.1.normVec_self]
  refine ((hA.union hB).preimage hf.injOn).subset fun x hx => ?_
  have hx1 : ¬ PSpace.InChart (f x) 1 := fun e => hx (PSpace.inChart_iff.mp e)
  have hz {i j : Fin 3} (hi : PSpace.InChart (f x) i) (hj : ¬ PSpace.InChart (f x) j) :
      PSpace.normVec i (f x) j = 0 := by
    by_contra hne
    exact hj (hi.rep.inChart_iff.mpr (isUnit_iff_ne_zero.mpr hne))
  by_cases hx0 : PSpace.InChart (f x) 0
  · left
    have hzero := (point_iff a s hx0.rep).mp ⟨x, rfl⟩
    simp only [s, Sp.toRingHom_pt] at hzero
    refine ⟨hx0, hz hx0 hx1, ?_⟩
    change h.IsRoot _
    have hv : (![1, 0, PSpace.normVec 0 (f x) 2] : Fin 3 → ℂ) = PSpace.normVec 0 (f x) := by
      funext j; fin_cases j
      · simp [hx0.normVec_self]
      · simp [hz hx0 hx1]
      · simp
    rw [Polynomial.IsRoot, hh, hv]
    exact hzero
  · right
    obtain ⟨i, hi⟩ := PSpace.exists_inChart (f x)
    fin_cases i
    · exact absurd hi hx0
    · exact absurd hi hx1
    · exact ⟨hi, hz hi hx0, hz hi hx1⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
