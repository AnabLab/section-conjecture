import SectionConjecture.LogBound.PlaneAnchor.DockDescent
import SectionConjecture.LogBound.PlaneAnchor.FamilyLink
import SectionConjecture.LogBound.PlaneAnchor.HomTurn
import SectionConjecture.LogBound.PlaneAnchor.LimitPanel
import SectionConjecture.LogBound.PlaneAnchor.ProjectionInMarking
import SectionConjecture.LogBound.PlaneAnchor.RationalPath
import SectionConjecture.LogBound.PlaneAnchor.RayComparison
import SectionConjecture.LogBound.PlaneAnchor.RayTurn
import SectionConjecture.LogBound.PlaneAnchor.SectionFace
import SectionConjecture.LogBound.PlaneAnchor.TensorInertia
import SectionConjecture.LogBound.PlaneAnchor.WeightInMarking

/-!
# Descent and the link for one system of section rays

The lifts on the strict section determine one quotient system and one
period panel. The comparison over the projection of the full face uses
the same lifted rays and the same quotient, also on arithmetic paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable [Current] {S D W U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {E : Edge D.A U.A} {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U}
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : D.Mark → LinkFrame n}

local notation "ψ" => algebraMap ℚ ℚ_[2]

/-- The tensor and turn identities at the ranks used in the plane comparison. -/
theorem laws (n : Type) [Fintype n] [DecidableEq n] : Laws n where
  hom_turn := LimitColumns.hom_turn
  tensor_inertia := Transport.tensor_inertia
  ray_comparison := LimitColumns.ray_comparison
  ray_turn := LimitColumns.ray_turn

variable (A : Family E X L F) (h : Strict E₀ E ι.toHom k)
    {C : Continuation F} {d : n → ℤ} {M : ∀ s, PlaneFiber C (ι.lift s) d}

/-- Descend on the chosen actual section rays and retain every projected matrix. -/
theorem Family.descend (a : ∀ s : S.Mark, MarkedRay W E₀ (S.eval s))
    (law : SectionLaw n) (Z : LocalFrames F) (P : ∀ s, PlaneFiber C (ι.lift s) d)
    {b c : ℂ} (hc : c ≠ 0) (hj : C.V.val *ᵥ (c • ![-b, 1]) = fun i => (C.j i : ℂ))
    (res : ∀ s, ∃ R b t, (F (ι.lift s)).Residues R b t) :
    ∃ J : Rays E₀ ((block X L).toArithmeticSystem.pull k) n,
      J.a = a ∧ (∀ s, J.q s = (A.M (ι.lift s) (sectionRay h J.a s)).project.map ψ) ∧
      Nonempty (SectionPanel C ι J.system P) := by
  have motion := A.motion h a law (C.continuous LimitColumns.projection_in_marking)
  obtain ⟨J, ha, hq, _⟩ := section_rays h a _ (laws n) motion
    (rays_from_docks _ a _)
  have hq' : ∀ s, J.q s = (A.M (ι.lift s) (sectionRay h J.a s)).project.map ψ := by
    rw [ha]
    exact hq
  refine ⟨J, ha, hq', A.sectionPanel h J hq' C Z law LimitColumns.projection_in_marking P
    hc hj res (fun u => LimitWeight.weight_in_marking _ _ _ (C.logarithm u)) ?_⟩
  intro V B N g period frame flag weight constant
  obtain ⟨Y, hy, hv, hb, _⟩ :=
    limit_panel J.system V B N g d period frame flag weight constant
  exact ⟨Y, hy, hv, hb⟩

/-- Compare along the two analytic legs and the arithmetic leg of a full face route. -/
def Family.linkPanel (π : Pass D S) (hi : π.comp ι = Pass.id S)
    (J : Rays E₀ ((block X L).toArithmeticSystem.pull k) n)
    (hq : ∀ s, J.q s = (A.M (ι.lift s) (sectionRay h J.a s)).project.map ψ)
    (Y : SectionPanel C ι J.system M) (hp : Continuous Y.Y.P)
    (same : ∀ u, (F (ι.lift (π.lift u))).continued = (F u).continued)
    (hx : X.grade = d) (hl : L.grade = ![1, 0]) (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1)
    (R : Matrix n n D.A) (b : D.A) (c : ℂ) (hc : c ≠ 0)
    (res : ∀ u, (F u).Residues (R.map (D.eval u)) (D.eval u b) c) :
    Link E (block X L) (Hom.id D) (Y.Y.pull π) := by
  let Z := Y.face LimitColumns.projection_in_marking π same hd
    (fun u => LimitWeight.weight_in_marking _ _ _ (C.logarithm u)) R b c hc res
  refine A.link (laws n) Z hx hl ?_ (hp.comp π.lift.continuous) h hi J Y.system hq ?_
  · intro hY s t p H hH B hB V U hm
    exact Transport.rational_path _ hY p H hH B hB V _ U hm
  · intro hι hy Q he s t r
    have har := J.system_ar s t r
    rw [section_tr h J.a] at har
    unfold Agrees
    change (((Y.Y.toArithmeticSystem.pull π).pull ι).tr s t r).val * (Q s).map ψ = _
    rw [← ArithmeticSystem.pull_comp, hι, ArithmeticSystem.pull_id, hy, he, he]
    exact har

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
