import SectionConjecture.LogBound.PlaneAnchor.LinkFamily

/-!
# The link with the arithmetic system obtained on the section

Use the projection chosen on each pushed ray in the middle comparison.
The two analytic legs then give transport for an arbitrary route of the
full face, with the same rational matrices used in both limit tests.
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

omit [Current] in
/-- Grade order in the actual Hom coefficient with the Legendre one-form first. -/
theorem block_grade (d : n → ℤ) (hx : X.grade = d) (hl : L.grade = ![1, 0]) :
    (block X L).grade = LimitFrame.grades d := by
  simp only [block, Coeff.tensor_grade, Coeff.dual_grade, hx, hl]
  funext ⟨i, j⟩
  fin_cases j <;> simp [LimitFrame.grades, sub_eq_add_neg]

/-- Read the target as the descended coinvariant system. The middle leg is
the strict section comparison applied to these same rays and matrices. -/
def Family.link (A : Family E X L F) (laws : Laws n)
    {Y : Panel 2 S n} {π : Pass D S} (Z : Face (Y.pull π) F)
    (hx : X.grade = Z.d) (hl : L.grade = ![1, 0])
    (path : PathLaw (Y.pull π) (fun s => (F s).Q)) (hp : Continuous (Y.pull π).P)
    (h : Strict E₀ E ι.toHom k) (hi : π.comp ι = Pass.id S)
    (R : Rays E₀ ((block X L).toArithmeticSystem.pull k) n)
    (hy : Y.toArithmeticSystem = R.system)
    (hq : ∀ s, R.q s = (A.M (ι.lift s) (sectionRay h R.a s)).project.map ψ)
    (middle : π.comp ι = Pass.id S → Y.toArithmeticSystem = R.system →
      ∀ Q : S.Mark → Matrix n (n × Fin 2) ℚ, (∀ s, (Q s).map ψ = R.q s) →
      ∀ u v r, Agrees (block X L).toArithmeticSystem (Y.pull π).toArithmeticSystem
        (sectionRay h R.a u) (sectionRay h R.a v) (Q u) (Q v) (ι.sendLift u v r)) :
    Link E (block X L) (Hom.id D) (Y.pull π) :=
  Z.link_of_section laws (block_grade Z.d hx hl) A.M ι (sectionRay h R.a)
    (middle hi hy _ (fun s => (hq s).symm)) (A.analytic Z path hp)

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
