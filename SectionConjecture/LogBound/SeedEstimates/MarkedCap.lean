import SectionConjecture.LogBound.SeedEstimates.OrderedArms
import SectionConjecture.LogBound.SeedEstimates.CuspLine

/-!
# Marks on the actual rooted punctured line

Trmark 155–174, 187–220, 249–267. One square per pass suffices
for all the compatible horizontal paths. Retain the ordered point
under the mark for use in the arithmetic frame comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix GeneratingLine
open scoped unitInterval Real

section Marks

variable {J : Hall} (C : Cage J) (hc : C.cusp) (d : ℕ+)
    {β : I → J.A →+* ℂ} {τ : ℂ} (hβ : Continuous β) (clear : CuspLine.Clear C β τ)
    (scalars : ∀ t, (β t).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)

open CuspLine

include scalars in
/-- No choice of the initial or endpoint mark was needed to fix the
root diagram. A compatible one always exists. -/
theorem cap_mark :
    ∃ y : C.W.Mark, (cap C hc d hβ clear).u.comp (projection C hc d) =
      (C.W.loc y).toRingHom := by
  let f := (cap C hc d hβ clear).u.comp (projection C hc d)
  have comm (a : J.E) : f (algebraMap C.W.E C.W.A a) = algebraMap C.W.E ℂ a := by
    change (cap C hc d hβ clear).u
      (projection C hc d (algebraMap J.A C.B (algebraMap J.E J.A a))) = _
    rw [projection_base, cap_end]
    exact RingHom.congr_fun (scalars 1) a
  obtain ⟨y, hy⟩ := C.W.surjective ⟨f, comm⟩
  exact ⟨y, by rw [hy]⟩

end Marks

variable {n : Type} [Fintype n] [DecidableEq n] {F : SeedFamily n} (a₁ a₂ : Arc F.B)
    {L : IntermediateField ℚ ℂ} {c v : Option F.ι ⊕ Option F.ι → L}
    (Q : Formula c v)

local notation "O" => VariationTuple.join (F.limb a₁) (F.limb a₂)
local notation "Idx" => Option F.ι ⊕ Option F.ι

open CuspLine (cap rooted projection passive)

include a₁ a₂ in
/-- The first two arcs specify a fixed template. The radius works
simultaneously for all base marks and directions of the same pair. -/
theorem marked_caps_all (K : Set (Idx → ℂ)) (compact : IsCompact K)
    (left : ∀ b ∈ K, (fun i => b (.inl (some i))) ∈ F.B.face.good)
    (right : ∀ b ∈ K, (fun i => b (.inr (some i))) ∈ F.B.face.good)
    (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (sl : ∀ i, v (.inl (some i)) = 0) (sr : ∀ i, v (.inr (some i)) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ l₁ l₂ : Arc F.B,
    ∀ {J : Hall} {C : Cage J} {hF : L ≤ J.E} {b : Option F.ι ⊕ Option F.ι → J.A}
      (D : Projections F.B C Q b hF) (hc : C.cusp) (d : ℕ+),
      b (.inl none) = 0 → b (.inr none) = 0 →
    ∃ A : ∀ j, Arm (rooted C hc d) ((VariationTuple.join (F.limb l₁) (F.limb l₂)).B j) d,
      (projection C hc d).comp D.left.ψ = (A (.inl ())).sq.openMap ∧
      (projection C hc d).comp D.right.ψ = (A (.inr ())).sq.openMap ∧
    ∀ {φ s τ} (f : (VariationTuple.join (F.limb l₁) (F.limb l₂)).RayLift φ s τ) (β : I → J.A →+* ℂ)
      (hβ : Continuous β) (clear : CuspLine.Clear C β τ), ‖Puiseux.q τ‖ ≤ r →
      (∀ t, (β t).comp (algebraMap J.E J.A) = algebraMap J.E ℂ) →
      (∀ t, β t ∘ b ∈ K) →
      (∀ t i, β t (b (.inl (some i))) = l₁.line φ s t i) →
      (∀ t i, β t (b (.inr (some i))) = l₂.line φ s t i) →
      let h := cap C hc d hβ clear
      Clear f (onRay A h.ray) r ∧
      AlongCap (rooted C hc d) f (onRay A h.ray) (Puiseux.q τ) (β 0) h.ray
        (fun j => (A j).sq) d ∧
      ∀ y : C.W.Mark, h.u.comp (projection C hc d) = (C.W.loc y).toRingHom →
      ∃ endpt : End f (onRay A h.ray) (Puiseux.q τ),
        endpt.mark = across l₁ l₂ D.left D.right y := by
  obtain ⟨r, pos, all⟩ := ordered_caps_all a₁ a₂ Q K compact left right vl vr sl sr
  refine ⟨r, pos, ?_⟩
  intro l₁ l₂ J C hF b D hc d bl br
  obtain ⟨A, l, g, run⟩ := all l₁ l₂ D (passive C hc d) (projection C hc d) d bl br
    (CuspLine.projection_base C hc d) (CuspLine.projection_root C hc d)
  refine ⟨A, l, g, ?_⟩
  intro φ s τ f β hβ clear size scalars mem ls rs
  let h := cap C hc d hβ clear
  have eq (t) : (h.ray.point t).comp (passive C hc d) = β t :=
    RingHom.ext (CuspLine.cap_base C hc d hβ clear t)
  refine run f h.runs (fun t _ => CuspLine.cap_log C hc d hβ clear t)
    (CuspLine.cap_ne C hc d hβ clear) size ?_ ?_ ?_ ?_
  · intro t
    rw [← RingHom.comp_assoc, eq, scalars]
  · intro t
    change (h.ray.point t).comp (passive C hc d) ∘ b ∈ K
    rw [eq]
    exact mem t
  · intro t i
    exact (CuspLine.cap_base C hc d hβ clear t _).trans (ls t i)
  · intro t i
    exact (CuspLine.cap_base C hc d hβ clear t _).trans (rs t i)

/-- Every endpoint uses the actual two passes. This applies equally
to the initial mark and to any choice of a compatible moved mark. -/
theorem marked_caps (K : Set (Idx → ℂ)) (compact : IsCompact K)
    (left : ∀ b ∈ K, (fun i => b (.inl (some i))) ∈ F.B.face.good)
    (right : ∀ b ∈ K, (fun i => b (.inr (some i))) ∈ F.B.face.good)
    (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (sl : ∀ i, v (.inl (some i)) = 0) (sr : ∀ i, v (.inr (some i)) = 0) :
    ∃ r : ℝ, 0 < r ∧
    ∀ {J : Hall} {C : Cage J} {hF : L ≤ J.E} {b : Option F.ι ⊕ Option F.ι → J.A}
      (D : Projections F.B C Q b hF) (hc : C.cusp) (d : ℕ+),
      b (.inl none) = 0 → b (.inr none) = 0 →
    ∃ A : ∀ j, Arm (rooted C hc d) ((O).B j) d,
      (projection C hc d).comp D.left.ψ = (A (.inl ())).sq.openMap ∧
      (projection C hc d).comp D.right.ψ = (A (.inr ())).sq.openMap ∧
    ∀ {φ s τ} (f : (O).RayLift φ s τ) (β : I → J.A →+* ℂ)
      (hβ : Continuous β) (clear : CuspLine.Clear C β τ), ‖Puiseux.q τ‖ ≤ r →
      (∀ t, (β t).comp (algebraMap J.E J.A) = algebraMap J.E ℂ) →
      (∀ t, β t ∘ b ∈ K) →
      (∀ t i, β t (b (.inl (some i))) = a₁.line φ s t i) →
      (∀ t i, β t (b (.inr (some i))) = a₂.line φ s t i) →
      let h := cap C hc d hβ clear
      Clear f (onRay A h.ray) r ∧
      AlongCap (rooted C hc d) f (onRay A h.ray) (Puiseux.q τ) (β 0) h.ray
        (fun j => (A j).sq) d ∧
      ∀ y : C.W.Mark, h.u.comp (projection C hc d) = (C.W.loc y).toRingHom →
      ∃ endpt : End f (onRay A h.ray) (Puiseux.q τ),
        endpt.mark = across a₁ a₂ D.left D.right y := by
  obtain ⟨r, pos, all⟩ := marked_caps_all a₁ a₂ Q K compact left right vl vr sl sr
  exact ⟨r, pos, all a₁ a₂⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
