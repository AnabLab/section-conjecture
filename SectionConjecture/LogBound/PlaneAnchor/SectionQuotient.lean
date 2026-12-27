import SectionConjecture.LogBound.PlaneAnchor.LinkLaws
import SectionConjecture.LogBound.PlaneAnchor.RationalTurn
import SectionConjecture.LogBound.CurveAnchor.Quotient
import SectionConjecture.LogBound.CurveAnchor.Strict

/-!
# The coinvariant splitting on the section

In the ray marking the rational forward turn is conjugated by both changes of
basis. Inertia acts by its inverse. The projection has the required splitting
in either orientation, and a strict square preserves the chosen single turn.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open CurveAnchor
open scoped Kronecker

local notation "ψ" => algebraMap ℚ ℚ_[2]

variable [Current] {U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X : Coeff U n} {L : Coeff U (Fin 2)}

section
variable {H : Hall} {E : Edge H.A U.A} {s : H.Pt} {a : MarkedRay U E s.toRingHom}
    {F : LinkFrame n} (M : F.Lift X L a)

/-- The projection onto the coinvariants of the actual ray admits rational
splitting matrices for the inverse-inertia convention. -/
theorem Lift.split (laws : Laws n) :
    let Q := M.project.map ψ
    let T := ((block X L).tr _ _ a.inertia)⁻¹.val
    ∃ (i : Matrix (n × Fin 2) n ℚ) (A : Matrix (n × Fin 2) (n × Fin 2) ℚ),
      Q * i.map ψ = 1 ∧ Q * T = Q ∧ 1 - i.map ψ * Q = (T - 1) * A.map ψ := by
  have hom := laws.hom_turn F.D F.L F.sd F.sl F.basis F.ne F.fix F.step F.g (change M.B M.C)
  have action := laws.tensor_inertia a X.toArithmeticSystem L.toArithmeticSystem F.D M.B F.L M.C
    M.plane M.legendre F.N F.cube hom.1
  let T := (change M.B M.C)⁻¹ * change F.D F.L * change M.B M.C
  have act : (block X L).tr _ _ a.inertia = GeneralLinearGroup.map ψ T⁻¹ := action.1
  have ran : LinearMap.range (T.inv - 1).mulVecLin =
      LinearMap.range (T.val - 1).mulVecLin := action.2.1
  have hk : LinearMap.ker M.project.mulVecLin = LinearMap.range (T.inv - 1).mulVecLin :=
    hom.2.2.trans ran.symm
  rw [act]
  exact Transport.split_inverse_turn M.project T⁻¹ hom.2.1 hk

end

variable {S D W : Hall} {E₀ : Edge S.A W.A} {E : Edge D.A U.A}
    {ι : Pass S D} {k : Pass W U} (h : Strict E₀ E ι.toHom k)

/-- Move the splitting back along a strict square. The face point may be
presented using an equality, as happens for the location of a lifted mark. -/
theorem push_split {x : S.Pt} {y : D.Pt} (e : ι.pt x = y)
    (a : MarkedRay W E₀ x.toRingHom) {F : LinkFrame n}
    (M : F.Lift (s := y) X L (cast (congrArg
      (fun p : D.Pt => MarkedRay U E p.toRingHom) e) (h.push (x := x) a)))
    (laws : Laws n) :
    let Q := M.project.map ψ
    let T := (((block X L).toArithmeticSystem.pull k).tr _ _ a.inertia)⁻¹.val
    ∃ (i : Matrix (n × Fin 2) n ℚ) (A : Matrix (n × Fin 2) (n × Fin 2) ℚ),
      Q * i.map ψ = 1 ∧ Q * T = Q ∧ 1 - i.map ψ * Q = (T - 1) * A.map ψ := by
  subst y
  rw [ArithmeticSystem.pull_tr, h.inertia (x := x) a]
  exact M.split laws

variable (a : ∀ u : S.Mark, MarkedRay W E₀ (S.loc u).toRingHom)
    {F : S.Mark → LinkFrame n}
    (M : ∀ u, (F u).Lift (s := D.loc (ι.lift u)) X L
      (cast (congrArg (fun p : D.Pt => MarkedRay U E p.toRingHom) (ι.loc_lift u).symm)
        (h.push (x := S.loc u) (a u))))
    (laws : Laws n)

include laws in
/-- The splitting hypothesis for descent on the section, with precisely
the projections of the pushed rays in the lifted face markings. -/
theorem section_split :
    ∀ u, let Q := (M u).project.map ψ
         let T := (((block X L).toArithmeticSystem.pull k).tr _ _ (a u).inertia)⁻¹.val
         ∃ (i : Matrix (n × Fin 2) n ℚ) (A : Matrix (n × Fin 2) (n × Fin 2) ℚ),
           Q * i.map ψ = 1 ∧ Q * T = Q ∧ 1 - i.map ψ * Q = (T - 1) * A.map ψ :=
  fun u => push_split h (x := S.loc u) (ι.loc_lift u).symm (a u) (M u) laws

include laws in
/-- The projected section matrix presents the dyadic coinvariants of the
actual inverse inertia at each mark. No comparison between marks is needed. -/
theorem section_exact (u : S.Mark) :
    let Q := (M u).project.map ψ
    let T := (((block X L).toArithmeticSystem.pull k).tr _ _ (a u).inertia)⁻¹.val
    Function.Surjective Q.mulVec ∧
      LinearMap.ker Q.mulVecLin = LinearMap.range (T - 1).mulVecLin := by
  obtain ⟨i, A, right, fix, dec⟩ := section_split h a M laws u
  dsimp only
  refine ⟨Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨i.map ψ, right⟩, ?_⟩
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    refine ⟨A.map ψ *ᵥ x, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← dec, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, sub_zero]
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, fix, sub_self, Matrix.zero_mulVec]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
