import SectionConjecture.LogBound.PlaneAnchor.SectionMotion

/-!
# Section motion from actual paths

An arbitrary sail gives rational transport. When a face path lifts to
a path of marks, choose the particular representative coming from that
lift, so its corrected plane marking also preserves the quotient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Kronecker

local notation "ρ" => GeneralLinearGroup.map (algebraMap ℚ ℚ_[2])

private theorem path_of_send_sail {S D : Hall} (f : Hom S D)
    {x y : S.Pt} {z w : D.Pt} (e : f.pt x = z) (d : f.pt y = w)
    (p : Path.Homotopic.Quotient x y) :
    ∃ q : Path z w, f.send e d (S.sail p) = D.sail ⟦q⟧ := by
  subst z w
  rw [Hom.send_sail]
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (p.map f.pt)
  exact ⟨q, congrArg D.sail hq.symm⟩

variable [Current] {S D W U : Hall} {E₀ : Edge S.A W.A} {E : Edge D.A U.A}
    {ι : Pass S D} {k : Pass W U} (h : Strict E₀ E ι.toHom k)
    (a : ∀ s : S.Mark, MarkedRay W E₀ (S.loc s).toRingHom)
    {n : Type} [DecidableEq n] [Fintype n]
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : S.Mark → LinkFrame n}
    (M : ∀ s, (F s).Lift (s := D.loc (ι.lift s)) X L (sectionRay h a s))

/-- It suffices to compare the factors along actual paths. For paths of
marks use the two comparisons and the quotient identity together. -/
theorem section_motion_of_paths
    (points : ∀ (s t : S.Mark) (p : Path (D.loc (ι.lift s)) (D.loc (ι.lift t))),
      let r := (sectionRay h a s).up (sectionRay h a t) (D.sail ⟦p⟧)
      ∃ K : GL n ℚ, ρ (M t).B * X.tr _ _ r = ρ K * ρ (M s).B ∧
        ρ (M t).C * L.tr _ _ r = ρ (M s).C)
    (marks : ∀ (s t : S.Mark) (γ : Path s t),
      let r := (sectionRay h a s).up (sectionRay h a t)
        (D.sail ⟦(γ.map ι.lift.continuous).map D.loc.continuous⟧)
      ∃ K : GL n ℚ, ρ (M t).B * X.tr _ _ r = ρ K * ρ (M s).B ∧
        ρ (M t).C * L.tr _ _ r = ρ (M s).C ∧
        (F t).Q * (K.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) = (F s).Q) :
    SectionMotion h a M := by
  apply section_motion
  intro s t p
  by_cases lifted : ∃ γ : Path.Homotopic.Quotient s t, p = γ.map S.loc
  · obtain ⟨γ, rfl⟩ := lifted
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    rw [Pass.sendLift_sail]
    obtain ⟨K, hu, hv, fixed⟩ := marks s t γ
    exact ⟨K, hu, hv, fun _ _ => fixed⟩
  · obtain ⟨q, hq⟩ := path_of_send_sail ι.toHom (ι.loc_lift s).symm (ι.loc_lift t).symm p
    rw [show ι.sendLift s t (S.sail p) = D.sail ⟦q⟧ from hq]
    obtain ⟨K, hu, hv⟩ := points s t q
    exact ⟨K, hu, hv, fun γ he => (lifted ⟨γ, he⟩).elim⟩

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
