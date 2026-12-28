import SectionConjecture.LogBound.PeriodFlags.ChartFlag
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift

/-!
# Invariant forms of the same extension over two fields

For #2719 and #2721, trperiod 1092–1128. Compare the row of the
descended panel with the row on the original scalar open. A Cartesian
arrow identifies the two Lie algebras after extending scalars. Evaluate
the two forms on the same dual-number point.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence AGp

namespace SectionConjecture.LogBound.PeriodFlags

variable {k k₀ E : Type} [Field k] [Field k₀] [Field E]
    {G : AGp (Sp k)} {H : AGp (Sp k₀)} {u : Sp k ⟶ Sp k₀}
    (a : Cart u G H) {I : Type} (b : Basis I k₀ H.ratLie)

private theorem dual_pulled (s : (Sp k).pt E) (t : (Sp k₀).pt E)
    (e : u.pt s = t) (i : I) :
    extendDual s ((a.liftBasis b).coord i) =
      (extendDual t (b.coord i)).comp (a.d e).toLinearMap := by
  have source : extendDual s ((a.liftBasis b).coord i) =
      (extendBasis s (a.liftBasis b)).coord i :=
    LinearMap.ext_on_range (G.span_extend s) fun v => by simp [Basis.coord_apply]
  have target : extendDual t (b.coord i) = (extendBasis t b).coord i :=
    LinearMap.ext_on_range (H.span_extend t) fun v => by simp [Basis.coord_apply]
  rw [source, target]
  ext v
  exact congrArg (fun p => p i) (a.repr_extendBasis_liftBasis e b v)

variable [CharZero k] [CharZero k₀] [CharZero E] [Algebra k E] [Algebra k₀ E]
    [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ k₀]

private theorem prolong_base (D : Derivation ℚ E E) :
    (Sp.pt (algebraMap k E)).map (prolongHom D) = thick (Sp.pt (algebraMap k E)) := by
  rw [thick, Sp.pt_map, Sp.pt_map]
  congr 1
  apply RingHom.ext
  intro x
  exact TrivSqZeroExt.ext rfl ((overBase k D).map_algebraMap x)

/-- Equality of the logarithmic derivatives after identifying the
generic sections in the common field. -/
theorem invariant_cart (e : u.pt (Sp.pt (algebraMap k E)) = Sp.pt (algebraMap k₀ E))
    (x : G.pt (Sp.pt (algebraMap k E))) (D : Derivation ℚ E E) (i : I) :
    (overBase k₀ D).liftKaehlerDifferential (invariant (b.coord i) (a.pt e x)) =
      (overBase k D).liftKaehlerDifferential (invariant ((a.liftBasis b).coord i) x) := by
  rw [lift_invariant (b.coord i) (a.pt e x) (overBase k₀ D) (prolongHom D)
      (prolong_base D) (fun _ => rfl),
    lift_invariant ((a.liftBasis b).coord i) x (overBase k D) (prolongHom D)
      (prolong_base D) (fun _ => rfl),
    ← a.pt_map e (thick_pt e) (prolongHom D) (prolong_base D) (prolong_base D),
    a.dlog_pt, dual_pulled a b _ _ e]
  rfl

end SectionConjecture.LogBound.PeriodFlags
