import SectionConjecture.LogBound.PlaneAnchor.LinkFamily

/-!
# Comparing the corrected quotient on a dock
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Matrix.Norms.Elementwise Kronecker

variable [Current] {S D W U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {E : Edge D.A U.A} {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U}
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : D.Mark → LinkFrame n}

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "φ" => algebraMap ℚ ℂ

omit [Current] in
/-- A representative of the dock can acquire pauses in a band. Its lift
from the given mark still ends at that same mark. -/
private theorem dock_loop (s : D.Mark) {x : D.Pt} (e : D.loc s = x) :
    ∃ p : Path (D.loc s) x, D.sail ⟦p⟧ = D.dock e ∧
      ∀ q, p.Homotopic q → ∃ γ : Path s s, ∀ i, D.loc (γ i) = q i := by
  subst x
  refine ⟨Path.refl _, by simp, ?_⟩
  intro q hq
  have h : D.covering.monodromy ⟦q⟧ ⟨s, rfl⟩ = ⟨s, rfl⟩ := by
    rw [← show ⟦Path.refl (D.loc s)⟧ = ⟦q⟧ from Quotient.sound hq]
    exact congrFun D.covering.monodromy_refl _
  exact ⟨⟨D.covering.liftPath q s q.source, D.covering.liftPath_zero q s q.source,
    congrArg Subtype.val h⟩, fun i => congrFun (D.covering.liftPath_lifts q s q.source) i⟩

variable {s t : D.Mark} {a : MarkedRay U E (D.eval s)} {b : MarkedRay U E (D.eval t)}
    {M : (F s).Lift X L a} {N : (F t).Lift X L b}
    {p : Path (D.loc s) (D.loc t)}

/-- A closed lift leaves the unshifted projection fixed. The target mark
of the band may be a different mark above the endpoint. -/
theorem PathLift.loop (P : PathLift F M N p) (law : SectionLaw n)
    (γ : Path s s) (hγ : ∀ i, D.loc (γ i) = p i) (hc : Continuous (fun i => (F (γ i)).value))
    (V : GL (Fin 2) ℂ) (hv : ∀ u, (F u).V = V) :
    (F s).Q * ((P.B 1 * (P.B 0)⁻¹).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) = (F s).Q := by
  have h := law (fun i => (F (γ i)).Q) P.B P.R P.cont V
  rw [γ.source, γ.target] at h
  apply h
  refine hc.congr fun i => ?_
  rw [value, P.regular i _ (hγ i), hv]

/-- The quotient comparison on a dock can be read before the target
arithmetic system is formed. Its change of basis is any rational change
carrying the projection at the first mark to that at the second. -/
theorem Family.dock (A : Family E X L F) (law : SectionLaw n)
    (hc : Continuous (fun u => (F u).value)) (e : D.loc s = D.loc t)
    (a : MarkedRay U E (D.eval s)) (b : MarkedRay U E (D.eval t))
    (g : GL n ℚ) (hg : (F t).Q = g.val * (F s).Q) :
    (A.M t b).project.map ψ * ((block X L).tr _ _ (a.up b (D.dock e))).val =
      g.val.map ψ * (A.M s a).project.map ψ := by
  obtain ⟨p, hp, loop⟩ := dock_loop s e
  obtain ⟨q, hq, ⟨P⟩⟩ := A.paths s t a b p
  obtain ⟨γ, hγ⟩ := loop q hq
  have he := P.loop law γ hγ (hc.comp γ.continuous) A.V A.fixed
  have h := congrArg Units.val (pair _ _ _ _ _ _ _ P.plane P.legendre)
  change (change (A.M t b).B (A.M t b).C).val.map ψ *
    ((block X L).tr _ _ (a.up b (D.sail ⟦q⟧))).val =
    (((P.B 1 * (P.B 0)⁻¹).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) *
      (change (A.M s a).B (A.M s a).C).val).map ψ at h
  unfold Lift.project β
  rw [← hp, show ⟦p⟧ = ⟦q⟧ from Quotient.sound hq,
    Matrix.map_mul, Matrix.mul_assoc, h,
    ← Matrix.map_mul, hg, Matrix.mul_assoc, ← Matrix.mul_assoc (F s).Q, he, Matrix.map_mul]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
