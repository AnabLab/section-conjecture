import SectionConjecture.LogBound.AbelianPanel.FirstStep
import SectionConjecture.LogBound.AbelianPanel.Span
import SectionConjecture.LogBound.AbelianPanel.Hodge

/-!
# The abelian generator in calibrated coordinates

Pull back cotangent vectors by the projection of the universal vector
extension. The resulting forms, with zero boundary coordinate, give
exactly the first Hodge step in the logarithmic frame.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell AGp Module Matrix Groups

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))

theorem calibrated_periods (h : G.AbVar) (hu : E.Universal)
    (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (d : Basis ι H.E ((single G.alg).HN 1)) (b : Basis ι H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (b.coord j))
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) :
    ∃ (F : Framed (E.p.pt _ Z) a d) (Ω : GL ι ℂ), FitsPeriod (base H) a d Ω ∧
      (∀ v, (F.P.P v).val = Matrix.fromBlocks 1
        (Matrix.of fun _ j => (extendBasis (base H) b).repr (L v) j) 0 Ω.val) ∧
      (∀ v w x, x ∈ (F.P.fiber v).W w ↔
        (w < 0 → x (.inl ()) = 0) ∧ (w < 1 → ∀ j, x (.inr j) = 0)) ∧
      (∀ v p x, (F.P.P v).val *ᵥ x ∈ (F.P.fiber v).F p ↔
        (p = 1 → x (.inl ()) = 0 ∧ ∃ φ : Dual ℂ (G.Lie (base H)), ∀ j,
          x (.inr j) = φ (E.p.d (base H) (extendBasis (base H) b j))) ∧
        (1 < p → x = 0)) := by
  have := UVETheory.assembled
  have := AGp.ExpTheory.assembled
  obtain ⟨F, hc, hp⟩ := logarithmic_frame E Z h hu a d b.coord hd L hL
  obtain ⟨Ω, ho⟩ := ground_period h a d
  obtain ⟨N, hn, hs⟩ := F.exists_steps h
  have ha := absolute_F_one h ho hn (cotangent E b) (fun φ => cotangent_absolute E b φ h hd)
  refine ⟨F, Ω, ho, fun v => ?_, fun v => (hs v).weight, fun v p x => ?_⟩
  · simpa only [extend_coord, Basis.coord_apply] using hp Ω ho v
  · have he := (hs v).mem_filtration (hp Ω ho v)
      (fun φ j => algebraMap H.E ℂ (cotangent E b φ j)) ha
      (cotangent_mem E Z F b hd hc h (hu.balanced h.semi _) v (L v) (hL v)) p x
    simpa only [mem_cotangent_span] using he

end SectionConjecture.LogBound.AbelianPanel
