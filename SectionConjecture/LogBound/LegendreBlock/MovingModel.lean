import SectionConjecture.LogBound.LegendreBlock.Descent
import SectionConjecture.LogBound.LegendreBlock.Moving

/-!
# The Legendre coordinates on the descended moving model

Keep both identities of each coordinate: its image in the moving
neighbourhood and its restriction to the original spread. This applies
to the model returned by `exists_overSpread` with cusp section zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Holes

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open MarkedCharts Polynomial

variable {k B R I J : Type} [Field k] [CharZero k] [CommRing B] [Nontrivial B] [CommRing R]
    {g : ℕ} {f : MvPolynomial (Fin g) k →+* B} {p : B[X] →+* R} {q : R →+* B}
    {C : PuncturedLineData B} {L : MovingSections q C} {w : J → B} {Y : I → R}

theorem on_moving_model (d : Holes L.line (L.ι ∘ Y))
    (M : LineModel f (L.ι.comp p) L.ev L.line (L.ι 0) w) :
    M.cusp = 0 ∧ ∃ z : I → M.D.R, Holes M.line z ∧
      (∀ i, M.D.incl (z i) = L.ι (Y i)) ∧ (∀ i, M.D.toSpread (z i) = q (Y i)) := by
  obtain ⟨z,hz,h⟩ := d.descend M.line M.D.incl M.D.inj M.aux_eq M.holes_eq
  refine ⟨M.D.inj ?_, z, h, hz, ?_⟩
  · exact M.cusp_eq.trans ((map_zero L.ι).trans (map_zero M.D.incl).symm)
  · intro i
    rw [M.D.toSpread_eq, RingHom.comp_apply, hz]
    exact L.ev_ι _

end
end SectionConjecture.LogBound.LegendreBlock.Holes
