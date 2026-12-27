import SectionConjecture.LogBound.PlaneAnchor.PlaneFibre

/-!
# Points of the punctured plane chart near its face

Prescribe the base point, the free coefficients and the time continuously. At time zero the
inverted polynomial `F` does not vanish, because its restriction to the face is a unit; hence it
does not vanish near a point of time zero. Where moreover the time is nonzero, the prescribed
values define a point of the punctured chart. It is unique and varies continuously, and a mark
lies over it exactly when it has the prescribed base point, free coefficients and time.

This is C2 steps 12–15 of the plan on issue #2721 (issue #3483).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}

namespace FaceLocation

/-- The value of a polynomial at continuously moving coefficients and coordinates is continuous. -/
lemma continuous_eval {σ T : Type*} [TopologicalSpace T] {b : T → S.H.Pt} {v : T → σ → ℂ}
    (hb : Continuous b) (hv : ∀ i, Continuous fun t => v t i) (p : MvPolynomial σ S.A) :
    Continuous fun t => eval₂Hom (b t).toRingHom (v t) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂Hom_C]
    exact (Sol.continuous_apply a).comp hb
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval₂Hom_X']
    exact hp.mul (hv i)

/-- Evaluation at time zero factors through the restriction to the face. -/
lemma eval_zero (b : S.H.Pt) (G : τ → ℂ) (p : MvPolynomial (Option τ) S.A) :
    eval₂Hom b.toRingHom (splice G 0) p =
      eval₂Hom b.toRingHom G (aeval (R := S.A) (splice (X (σ := τ) (R := S.A)) 0) p) := by
  suffices h : eval₂Hom b.toRingHom (splice G 0) = (eval₂Hom b.toRingHom G).comp
      (aeval (R := S.A) (splice (X (σ := τ) (R := S.A)) 0)).toRingHom from RingHom.congr_fun h p
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp
  · cases i <;> simp [splice]

/-- A homomorphism on the product coordinates which is the inclusion on the field of coefficients
and is nonzero on `F` and on the time comes from a point of the punctured chart. -/
lemma exists_coords (P : PlaneChart S z F) (g : MvPolynomial (Option τ) S.A →+* ℂ)
    (hc : ∀ r : E, g (C (algebraMap E S.A r)) = algebraMap E ℂ r)
    (hF : g F ≠ 0) (ht : g (X none) ≠ 0) : ∃ x, P.coords x = g := by
  let := P.p.toRingHom.toAlgebra
  have := P.away
  let q : P.Y.A →+* ℂ := IsLocalization.Away.lift F hF.isUnit
  have hq (p) : q (P.p p) = g p := IsLocalization.Away.lift_eq F hF.isUnit p
  have comm (r : E) : q (algebraMap E P.Y.A r) = algebraMap E ℂ r := by
    rw [← P.p.commutes, hq, IsScalarTower.algebraMap_apply E S.A (MvPolynomial (Option τ) S.A)]
    exact hc r
  let y : P.Y.H.Pt := ⟨q, comm⟩
  have hy : y ∈ Set.range P.star.loc.pt := by
    rw [P.star.range_pt]
    change q (P.p (X none)) ≠ 0
    rwa [hq]
  obtain ⟨k, hk⟩ := hy
  exact ⟨k, RingHom.ext fun p => (congrArg (fun a : P.Y.H.Pt => a (P.p p)) hk).trans (hq p)⟩

/-- The coordinates of a point are an evaluation exactly when the base point, the free
coefficients and the time agree. -/
lemma coords_eq_iff (P : PlaneChart S z F) (y : P.star.U.H.Pt) (b : S.H.Pt) (G : τ → ℂ) (w : ℂ) :
    P.coords y = eval₂Hom b.toRingHom (splice G w) ↔
      P.base.pt y = b ∧ (∀ j, P.coords y (X (some j)) = G j) ∧ P.coords y (X none) = w := by
  constructor
  · intro h
    refine ⟨Sol.ext fun a => ?_, fun j => ?_, ?_⟩
    · rw [← PlaneChart.coords_C, h, eval₂Hom_C]
      rfl
    · rw [h, eval₂Hom_X']
      rfl
    · rw [h, eval₂Hom_X']
      rfl
  · rintro ⟨hb, hG, hw⟩
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · rw [PlaneChart.coords_C, hb, eval₂Hom_C]
      rfl
    · rw [eval₂Hom_X']
      cases i with
      | none => exact hw
      | some j => exact hG j

end FaceLocation

/-- Near a point of the face, the base, free coefficients and nonzero time give
a continuous point of the punctured chart. A mark lies over that point precisely
when its base and all the individual coordinates agree. -/
theorem PlaneChart.face_location (P : PlaneChart S z F)
    (hF : IsUnit (aeval (R := S.A) (splice (X (σ := τ) (R := S.A)) 0) F))
    {T : Type*} [TopologicalSpace T] {b : T → S.H.Pt} {G : T → τ → ℂ} {w : T → ℂ}
    (hb : Continuous b) (hG : Continuous G) (hw : Continuous w)
    (t₀ : T) (h₀ : w t₀ = 0) :
    ∃ U : Set T, IsOpen U ∧ t₀ ∈ U ∧
      ∃ x : C(↥{t : T | t ∈ U ∧ w t ≠ 0}, P.star.U.H.Pt), ∀ t,
        P.coords (x t) = eval₂Hom (b t.val).toRingHom (splice (G t.val) (w t.val)) ∧
        ∀ s : P.star.U.H.Mark, P.star.U.H.loc s = x t ↔
          P.base.pt (P.star.U.H.loc s) = b t.val ∧
          (∀ j, P.coords (P.star.U.H.loc s) (X (some j)) = G t.val j) ∧
          P.coords (P.star.U.H.loc s) (X none) = w t.val := by
  let g (t : T) : MvPolynomial (Option τ) S.A →+* ℂ :=
    eval₂Hom (b t).toRingHom (splice (G t) (w t))
  have hg (p) : Continuous fun t => g t p := by
    refine FaceLocation.continuous_eval hb (fun i => ?_) p
    cases i with
    | none => exact hw
    | some j => exact (continuous_apply j).comp hG
  have lift (t : ↥{t : T | t ∈ {t | g t F ≠ 0} ∧ w t ≠ 0}) : ∃ x, P.coords x = g t.val := by
    refine FaceLocation.exists_coords P _ (fun r => ?_) t.2.1 ?_
    · exact (eval₂Hom_C _ _ _).trans ((b t.val).commutes' r)
    · exact (eval₂Hom_X' _ _ _).trans_ne t.2.2
  choose x hx using lift
  refine ⟨{t | g t F ≠ 0}, isOpen_ne_fun (hg F) continuous_const, ?_,
    ⟨x, P.coords_continuous x fun p => ?_⟩, fun t => ⟨hx t, fun s => ?_⟩⟩
  · change eval₂Hom _ (splice (G t₀) (w t₀)) F ≠ 0
    rw [h₀, FaceLocation.eval_zero]
    exact (hF.map _).ne_zero
  · simp only [hx]
    exact (hg p).comp continuous_subtype_val
  · rw [← FaceLocation.coords_eq_iff, ← P.coords_inj.eq_iff]
    exact Eq.congr_right (hx t)

end SectionConjecture.LogBound.PlaneAnchor
