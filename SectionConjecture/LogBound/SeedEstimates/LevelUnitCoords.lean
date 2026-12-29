import SectionConjecture.LogBound.SeedEstimates.ReturnedArity
import SectionConjecture.LogBound.PeriodFlags.ChartFlag
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# The same torus coordinates on the issued desk

Use the algebraic coordinates from the original scalar open. The marked
level pass reads the same generic values. Refining the desk and changing
the arity therefore preserve the normalized Kummer units.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open SAV AV Vertical TorusCharts PeriodFlags

variable {F₀ F : IntermediateField ℚ ℂ} {H J : Hall} {h m : ℕ}
    {D₀ : Desk F₀} {D D' : Desk F}

/-- Only the projection of the level mark must agree, even if the lift
of the paths above it changes. -/
theorem PeriodFlags.FlagData.same_unit_mark (p₀ : Pass D₀ H) (p : Pass J H) (x : J.Mark)
    (anchor : H.loc (p.lift x) = H.loc (p₀.lift D₀.zero)) :
    ∀ a, J.loc x (p.ψ a) = (D₀.val (p₀.ψ a)).val := by
  intro a
  have eq := congrArg (fun q : H.Pt => q a) anchor
  simpa only [Pass.loc_lift, Hall.loc_zero, Hom.pt_apply, D₀.eq] using eq

set_option maxHeartbeats 400000 in
/-- Take `read` from `SeedBridge.joint_sector_tests`. For a Kummer
family on an earlier hall take `p` to be the composite pass. -/
theorem PeriodFlags.FlagData.level_unit_coords
    {t : FlagData F₀ m} {S : FlagData F m} {i : F₀ ≤ F}
    (dim : h = m) (p₀ : Pass D₀ H) (y : Fin m → H.Aˣ)
    (orig : ∀ j, D₀.val (p₀.ψ (y j)) = t.y j)
    (lev : ∀ j, (IntermediateField.inclusion i).toRingHom (t.y j) = S.y j)
    (p : Pass J H) (x : J.Mark)
    (same : ∀ a, J.loc x (p.ψ a) = (D₀.val (p₀.ψ a)).val)
    (g : Pass D J) (read : ∀ a, (D.val (g.ψ a)).val = J.loc x a)
    (e : D ≤ D') :
    ∀ j, D'.val (((p.comp g).comp (Desk.arrow e)).ψ (y (finCongr dim j))) =
      (S.inArity dim).y j := by
  intro j
  rw [FlagData.inArity_y, ← lev]
  apply Subtype.ext
  change (D'.val ((Desk.arrow e).ψ (g.ψ (p.ψ (y (finCongr dim j)))))).val =
    (t.y (finCongr dim j)).val
  rw [Desk.arrow_val, read, same, orig]

namespace TorusCharts.ScalarOpen

variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [Field K] [CharZero K] {G : AbVar k} {n : ℕ} {V : Vertical.Universal G n}
    (U : ScalarOpen V.family) [Algebra k K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {T : V.family.B k} (o : U.At T) (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    (B : Module.Basis (Fin (n + (model G).dim)) k V.E.total.ratLie)

set_option maxHeartbeats 400000 in
/-- The input `orig` of `FlagData.level_unit_coords`. Take `hy` from
`family_anchors` and `val` from the original scalar desk. -/
theorem desk_unit_coords (p₀ : Pass D₀ H)
    (f : H.A →+* Localization.Away U.h) (τ : F₀ →+* K)
    (val : ∀ a, τ (D₀.val (p₀.ψ a)) = U.toField hh hinj (f a))
    (y : Fin (n + (model G).dim) → H.Aˣ)
    (hy : ∀ j, f (y j) = ((U.atCentre o).y j).val)
    {t : FlagData F₀ (n + (model G).dim)}
    (orig_y : ∀ j, τ (t.y j) = (U.flagData hh hinj B).y j) :
    ∀ j, D₀.val (p₀.ψ (y j)) = t.y j := by
  intro j
  apply τ.injective
  rw [val, hy, U.atCentre_unit, U.toField_algebraMap, orig_y] <;> rfl

end TorusCharts.ScalarOpen
end SectionConjecture.LogBound
