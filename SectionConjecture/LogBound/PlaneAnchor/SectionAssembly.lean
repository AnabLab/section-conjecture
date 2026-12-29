import SectionConjecture.LogBound.PlaneAnchor.SectionDescent
import SectionConjecture.LogBound.PlaneAnchor.SectionLaw
import SectionConjecture.LogBound.PlaneAnchor.SectionCollapse
import SectionConjecture.LogBound.PlaneAnchor.SectionGrowth

/-!
# The degeneration panel and its central inclusion

Use one set of rays for the quotient, the arithmetic comparison and the
link on the full face. The horizontal equation and moderate growth are
needed only over the section.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation
open scoped KaehlerDifferential Kronecker

local notation "φ" => algebraMap ℚ ℂ

variable [Current] {S D W U : Hall} {n c : Type} [DecidableEq n] [Fintype n]
    [DecidableEq c] [Fintype c] {E : Edge D.A U.A} {E₀ : Edge S.A W.A}
    {ι : Pass S D} {k : Pass W U} {X : Coeff U n} {L : Coeff U (Fin 2)}
    {F : D.Mark → LinkFrame n} {d : n → ℤ}

/-- The regular plane matrix and the two de Rham residues. In the face variables
only the continued regular value is required to come from the base. -/
structure RegularLimit (C : Continuation F) (ι : Pass S D) (π : Pass D S) where
  same : ∀ u, (F (ι.lift (π.lift u))).continued = (F u).continued
  R : Matrix n n D.A
  b : D.A
  t : ℂ
  ne : t ≠ 0
  res : ∀ u, (F u).Residues (R.map (D.eval u)) (D.eval u b) t
  ω : Matrix n n Ω[S.A⁄ℚ]
  flat : LimitConnection.Tangential
    (fun s => (F (ι.lift s)).continued ⊗ₖ C.V.invᵀ) ω
  period : S.Mark → GL n ℂ
  moderate : Moderate period
  val : ∀ s, (period s).val = (F (ι.lift s)).continued

/-- The inclusion in continued coordinates. The columns of K are expressed
in the original plane de Rham frame. -/
structure CentralColumns (C : Continuation F) (ι : Pass S D) (X₀ : Panel 2 S c)
    (B : Matrix n c ℚ) (d : n → ℤ) where
  M : ∀ s, PlaneFiber C (ι.lift s) d
  K : Matrix n c S.A
  inj : Function.Injective B.mulVec
  zero : C.N * B = 0
  hom : ∀ s, (X₀.fiber s).IsHom (M s).M (B.map φ)
  period : ∀ s, (F (ι.lift s)).continued * K.map (S.eval s) = B.map φ * (X₀.P s).val

/-- Recover the section panel with its two filtrations and the full face link.
The arithmetic legs at these rays are compared before any quotient is chosen. -/
theorem Family.nodal_panel (A : Family E X L F) (h : Strict E₀ E ι.toHom k)
    (π : Pass D S) (hi : π.comp ι = Pass.id S)
    (C : Continuation F) (Z : LocalFrames F) (r : RegularLimit C ι π)
    (hx : X.grade = d) (hl : L.grade = ![1, 0]) (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1)
    (w : n → ℤ) (hw : ∀ i, LimitWeight.weight (C.N.map φ).mulVecLin i = std (-w) (-i))
    (X₀ : Panel 2 S c) (B : Matrix n c ℚ) (cols : CentralColumns C ι X₀ B d)
    (s : SectionFrame E₀ n c n)
    (hc : s.CollapseLaw X₀ (X.toArithmeticSystem.pull k))
    (hlaw : s.LineLaw (L.toArithmeticSystem.pull k))
    (hne : ∀ x, s.line x ≠ 0)
    (hb : ∀ x, (F (ι.lift x)).g.val *
      ((A.M (ι.lift x) (sectionRay h s.ray x)).B.val * s.collapse x) = B)
    (hj : ∀ x, (A.M (ι.lift x) (sectionRay h s.ray x)).C.val *ᵥ s.line x = (F (ι.lift x)).j)
    (scale : S.Aˣ)
    (leg : ∀ x, ∃ b : ℂ, C.V.val *ᵥ (S.eval x scale.val • ![-b, 1]) = fun i => (C.j i : ℂ)) :
    ∃ Y : Panel 2 S n, Y.Sound ∧ Moderate Y.P ∧
      (∀ x i, (Y.fiber x).W i = std (-w) (-i)) ∧
      (∀ x, (Y.fiber x).F = push (Y.P x).val (std d)) ∧
      (∃ u : X₀.Map Y, u.Mono) ∧ Nonempty (Link E (block X L) (Hom.id D) (Y.pull π)) := by
  obtain ⟨b, hleg⟩ := leg S.zero
  obtain ⟨J, ha, hq, ⟨Y⟩⟩ := A.descend h s.ray (section_law n) Z cols.M
    ((scale.isUnit.map (S.eval S.zero)).ne_zero) hleg (fun x => ⟨_, _, _, r.res (ι.lift x)⟩)
  have sound := Y.sound LimitColumns.projection_in_marking hd r.flat
  have growth : Moderate Y.Y.P := by
    refine Y.growth (r.R.map ι.ψ) (ι.ψ r.b) r.t ?_ r.period r.moderate r.val
    intro x
    have he := r.res (ι.lift x)
    rw [ι.eval_lift] at he
    exact he
  have hca : (A.sectionFrame h J s.collapse s.line).CollapseLaw X₀
      (X.toArithmeticSystem.pull k) := by
    unfold SectionFrame.CollapseLaw Family.sectionFrame
    dsimp only
    rw [ha]
    exact hc
  have hla : (A.sectionFrame h J s.collapse s.line).LineLaw
      (L.toArithmeticSystem.pull k) := by
    unfold SectionFrame.LineLaw Family.sectionFrame
    dsimp only
    rw [ha]
    exact hlaw
  obtain ⟨u, mono, -, -⟩ := A.central h J Y hq X₀ B cols.K scale cols.inj cols.zero
    s.collapse s.line hca hla hne (by rw [ha]; exact hb) (by rw [ha]; exact hj)
    leg cols.hom cols.period
  exact ⟨Y.Y, sound, growth, fun x i => by rw [Y.weight x, hw i], Y.flag, ⟨u, mono⟩,
    ⟨A.linkPanel h π hi J hq Y sound.cont r.same hx hl hd r.R r.b r.t r.ne r.res⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
