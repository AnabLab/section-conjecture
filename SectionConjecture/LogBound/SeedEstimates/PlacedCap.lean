import SectionConjecture.LogBound.MarkedCharts.HallFrames
import SectionConjecture.LogBound.SeedEstimates.CuspLine

/-!
# The endpoint of the cap in a prescribed marked chart

Trmark 155–174, 187–220. Use the chart selected for the horizontal
foot and the mark above the actual time coordinate at that foot.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open CuspLine MarkedCharts.HallFrames
open scoped unitInterval

variable {J : Hall} {C : Cage J} (hc : C.cusp) (d : ℕ+)
    {β : I → J.A →+* ℂ} {τ : ℂ} (hβ : Continuous β) (clear : CuspLine.Clear C β τ)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {loc : T → J.A →+* ℂ}
    (p : Placement C P loc) {t : T} (last : β 1 = loc t)

include last in
theorem placement_eq (y : P.Y) (base : P.base y = t) (time : P.z y = Puiseux.q τ) :
    (cap C hc d hβ clear).u.comp (projection C hc d) = (C.W.loc (p.mark y)).toRingHom := by
  apply C.hom_ext
  · intro a
    change (cap C hc d hβ clear).u (projection C hc d (algebraMap J.A C.B a)) =
      C.W.loc (p.mark y) _
    rw [projection_base, cap_end, p.base, base, last]
  · exact (cap_projected C hc d hβ clear).trans ((p.val y).trans time).symm

include last in
theorem placement_at_cap :
    ∃ y : P.Y, P.base y = t ∧ P.z y = Puiseux.q τ ∧
      (cap C hc d hβ clear).u.comp (projection C hc d) = (C.W.loc (p.mark y)).toRingHom := by
  have mem : Puiseux.q τ ∈ P.U t := by
    rw [p.mem, ← last]
    rintro ⟨i, hi⟩
    change Puiseux.q τ ≠ β 1 i
    by_cases zero : i = 0
    · rw [zero, map_zero]
      exact Puiseux.q_ne _
    simpa using clear 1 i hi zero
  obtain ⟨y, eq⟩ := P.exists_over (P.mem_U.mp mem)
  have base : P.base y = t := congrArg Prod.fst eq
  have time : P.z y = Puiseux.q τ := congrArg Prod.snd eq
  exact ⟨y, base, time, placement_eq hc d hβ clear p last y base time⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
