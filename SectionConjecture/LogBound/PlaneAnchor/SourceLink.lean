import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitMorphism
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-!
# Changing the source marking of a boundary link

This file proves C2.15 of the log bound plan on issue #2721 (work item #3530):
a boundary link is preserved when a pass is replaced by another lift of the same algebra map.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients

open Matrix

/-- On the punctured source change the pass above a fixed algebra map.
This permits using the same quotient panel for all choices of lift to
the coefficient chart. -/
theorem source_link [Current] {H U J : Hall} {e : Edge H.A U.A}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {V : Panel 2 H m} {L : Coeff J n} (hl : L.Good)
    (f g : Pass U J) (h : f.ψ = g.ψ)
    (l : Link e (L.pull f) (Hom.id H) V) :
    Nonempty (Link e (L.pull g) (Hom.id H) V) := by
  have hgf : g.toHom = f.toHom := Hom.ext h.symm
  -- The rational change of marking takes the pullback along g to the pullback along f.
  let B : GL n ℚ := L.toArithmeticSystem.slipped g f hgf
  have hP (s : U.Mark) :
      (L.pull f).P s =
        GeneralLinearGroup.map (algebraMap ℚ ℂ) B * (L.pull g).P s := by
    change L.P (f.lift s) =
      GeneralLinearGroup.map (algebraMap ℚ ℂ) B * L.P (g.lift s)
    dsimp only [B]
    rw [ArithmeticSystem.slipped_eq]
    exact hl.P_eq _ _ (g.loc_slip f hgf s)
  have htr (s t : U.Mark) (r : U.Route (U.loc s) (U.loc t)) :
      ((L.pull f).tr s t r).val * B.val.map (algebraMap ℚ ℚ_[2]) =
        B.val.map (algebraMap ℚ ℚ_[2]) * ((L.pull g).tr s t r).val :=
    congrArg Units.val (L.toArithmeticSystem.slipped_tr g f hgf s t r)
  -- Composition transports inertia and its kernel filtration using this same matrix.
  let v : MetricVelocity e (Hom.id H) (L.pull g) (L.pull f) := {
    dR := 1
    filt := ShiftGE.one
    β := fun _ _ ↦ B.val
    onto := fun _ _ ↦ Groups.msurj_gl B
    ar := fun _ _ _ _ _ ↦ htr _ _ _
    cmp := by
      intro s a
      rw [Matrix.map_one] <;> try simp only [map_zero, map_one]
      refine (tendsto_const_nhds (x := (1 : Matrix n n ℂ))).congr fun i ↦ ?_
      change (1 : Matrix n n ℂ) =
        (((L.pull f).P (a.lift i))⁻¹).val *
          (GeneralLinearGroup.map (algebraMap ℚ ℂ) B).val *
            ((L.pull g).P (a.lift i)).val
      rw [Matrix.mul_assoc, ← Units.val_mul, ← hP, Units.inv_mul]
    turn := fun _ _ ↦ htr _ _ _ }
  exact ⟨l.pre v⟩

end SectionConjecture.LogBound.PlaneAnchor
