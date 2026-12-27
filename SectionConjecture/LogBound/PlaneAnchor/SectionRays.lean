import SectionConjecture.LogBound.PlaneAnchor.SectionQuotient

/-!
# The descended rays on a section

The matrices along paths of face points are rational. On paths lifted
to the marking space the projections also agree. These two facts give
the dock and sail hypotheses for descent through a strict square.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open CurveAnchor

local notation "ψ" => algebraMap ℚ ℚ_[2]

variable [Current] {S D W U : Hall} {E₀ : Edge S.A W.A} {E : Edge D.A U.A}
    {ι : Pass S D} {k : Pass W U} (h : Strict E₀ E ι.toHom k)

private theorem push_tr {m : Type} [DecidableEq m] [Fintype m] (V : ArithmeticSystem 2 U m)
    {x y : S.Pt} {z w : D.Pt} (e : ι.pt x = z) (d : ι.pt y = w)
    (a : MarkedRay W E₀ x.toRingHom) (b : MarkedRay W E₀ y.toRingHom) (r : S.Route x y) :
    (V.pull k).tr _ _ (a.up b r) =
      V.tr _ _ ((cast (congrArg (fun p : D.Pt => MarkedRay U E p.toRingHom) e)
        (h.push (x := x) a)).up
        (cast (congrArg (fun p : D.Pt => MarkedRay U E p.toRingHom) d)
          (h.push (x := y) b)) (ι.send e d r)) := by
  subst z w
  rw [ArithmeticSystem.pull_tr, h.up (x := x) (y := y) a b r]
  rfl

variable (a : ∀ s : S.Mark, MarkedRay W E₀ (S.loc s).toRingHom)

/-- The pushed ray with its endpoint in the given section marking. -/
def sectionRay (s : S.Mark) : MarkedRay U E (D.eval (ι.lift s)) :=
  cast (congrArg (fun p : D.Pt => MarkedRay U E p.toRingHom) (ι.loc_lift s).symm)
    (h.push (x := S.loc s) (a s))

/-- Transport on the pulled-back system equals transport between these
pushed rays, including the two endpoint identifications. -/
theorem section_tr {m : Type} [DecidableEq m] [Fintype m] (V : ArithmeticSystem 2 U m)
    (s t : S.Mark) (r : S.Route (S.loc s) (S.loc t)) :
    (V.pull k).tr _ _ ((a s).up (a t) r) =
      V.tr _ _ ((sectionRay h a s).up (sectionRay h a t) (ι.sendLift s t r)) :=
  push_tr h V (x := S.loc s) (y := S.loc t)
    (ι.loc_lift s).symm (ι.loc_lift t).symm (a s) (a t) r

variable {n : Type} [DecidableEq n] [Fintype n] {X : Coeff U n} {L : Coeff U (Fin 2)}
    {F : S.Mark → LinkFrame n}
    (M : ∀ s, (F s).Lift (s := D.loc (ι.lift s)) X L (sectionRay h a s))

/-- Movement of the corrected markings along face paths. The projected
identity is needed only when the path comes from a path of marks. -/
def SectionMotion : Prop :=
  ∀ (s t : S.Mark) (p : Path.Homotopic.Quotient (S.loc s) (S.loc t)),
    ∃ T : Matrix (n × Fin 2) (n × Fin 2) ℚ,
      ((block X L).tr _ _ ((sectionRay h a s).up (sectionRay h a t)
        (ι.sendLift s t (S.sail p)))).val = T.map ψ ∧
      ∀ γ : Path.Homotopic.Quotient s t, p = γ.map S.loc →
        (M t).project * T = (M s).project

/-- Descent with the prescribed projected matrices. The remaining input
is the rational dock descent lemma specialized to these section data. -/
theorem section_rays (laws : Laws n) (motion : SectionMotion h a M)
    (from_docks :
      let V := (block X L).toArithmeticSystem.pull k
      let q := fun s => (M s).project
      ∀ (_split : ∀ s, let Q := (q s).map ψ
                       let B := (V.tr _ _ (a s).inertia)⁻¹.val
                       ∃ (i : Matrix (n × Fin 2) n ℚ) (A : Matrix (n × Fin 2) (n × Fin 2) ℚ),
                         Q * i.map ψ = 1 ∧ Q * B = Q ∧ 1 - i.map ψ * Q = (B - 1) * A.map ψ)
        (_sail : ∀ s t (p : Path.Homotopic.Quotient s t),
          (q t).map ψ * (V.tr _ _ ((a s).up (a t) (S.sail (p.map S.loc)))).val = (q s).map ψ)
        (T : ∀ s t : S.Mark, S.loc s = S.loc t → Matrix (n × Fin 2) (n × Fin 2) ℚ)
        (_dock : ∀ s t e, (V.tr _ _ ((a s).up (a t) (S.dock e))).val = (T s t e).map ψ),
        ∃ R : Rays E₀ V n, R.a = a ∧ (∀ s, R.q s = (q s).map ψ) ∧
          ∀ s t e, (R.shift s t e).val * q s = q t * T s t e) :
    ∃ R : Rays E₀ ((block X L).toArithmeticSystem.pull k) n, R.a = a ∧
      (∀ s, R.q s = (M s).project.map ψ) ∧
      ∀ s t e, ∃ T : Matrix (n × Fin 2) (n × Fin 2) ℚ,
        ((block X L).tr _ _ ((sectionRay h a s).up (sectionRay h a t)
          (ι.sendLift s t (S.dock e)))).val = T.map ψ ∧
        (R.shift s t e).val * (M s).project = (M t).project * T := by
  let V := (block X L).toArithmeticSystem
  have sail (s t : S.Mark) (γ : Path.Homotopic.Quotient s t) :
      (M t).project.map ψ * ((V.pull k).tr _ _
        ((a s).up (a t) (S.sail (γ.map S.loc)))).val = (M s).project.map ψ := by
    obtain ⟨T, ht, agree⟩ := motion s t (γ.map S.loc)
    rw [section_tr h a V]
    erw [ht, ← Matrix.map_mul, agree γ rfl]
  have const {x y : S.Pt} (e : x = y) : ∃ p, S.dock e = S.sail p := by
    cases e
    exact ⟨.refl _, by simp⟩
  have rat (s t : S.Mark) (e : S.loc s = S.loc t) :
      ∃ T : Matrix (n × Fin 2) (n × Fin 2) ℚ,
        (V.tr _ _ ((sectionRay h a s).up (sectionRay h a t)
          (ι.sendLift s t (S.dock e)))).val = T.map ψ := by
    obtain ⟨p, hp⟩ := const e
    obtain ⟨T, ht, _⟩ := motion s t p
    rw [hp]
    exact ⟨T, ht⟩
  choose T hT using rat
  have dock (s t : S.Mark) (e : S.loc s = S.loc t) :
      ((V.pull k).tr _ _ ((a s).up (a t) (S.dock e))).val = (T s t e).map ψ := by
    rw [section_tr h a V]
    exact hT s t e
  obtain ⟨R, ha, hq, shift⟩ := from_docks (section_split h a M laws) sail T dock
  exact ⟨R, ha, hq, fun s t e => ⟨T s t e, hT s t e, shift s t e⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
