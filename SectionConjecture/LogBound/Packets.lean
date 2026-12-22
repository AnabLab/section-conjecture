import SectionConjecture.Inputs.SplitSheets
import SectionConjecture.LogBound.GraphPoint
import SectionConjecture.LogBound.Dyadic

/-!
# Closed-point packets and the affine graph

The same family of the Lean approximation theorem yields both the
coordinates of the graph and the parameters for S, Proposition
`approx:packets` (iii). This prevents a change of the sequence of
scales between the two uses.
-/

open Filter

namespace SectionConjecture.LogBound.Approximation

open Inputs.SplitSheets

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {x : ι → ℂ_[p]}

namespace Centres

variable (s : Centres x)

/-- Dyadic scale in the statement of S. -/
def scale (n : ℕ) : ℕ := dyadic (s.family.k n)

theorem scales : Tendsto s.scale atTop atTop := dyadic_tendsto.comp s.family.scales

/-- At one scale, the proportion is uniform over E, covers, and excluded
closed sets. -/
def PacketAt (n : ℕ) (γ c₀ : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2 < (s.scale n : ℝ) ^ (1 - γ) * ρ ∧
    ∀ (E : Type) [Field E] [NumberField E] (C : Cover E s.m),
      C.Good s.base (s.scale n) γ c₀ ρ

/-- The conclusion needed in §11, item 2 preceding (11.1)
(`eq:scaledbounds`), at the dyadic scale. -/
def Packets : Prop :=
  ∃ γ c₀ : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < c₀ ∧ ∀ᶠ n in atTop, s.PacketAt n γ c₀

theorem packets (hS : FromBall)
    (hx : ∀ i, x i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p])) : s.Packets := by
  have h := s.family.hξ
  have hb : s.family.ξ / 4 / 2 < 1 := by linarith [h.2]
  obtain ⟨γ, c₀, hγ, hγ', hc, hg⟩ := hS p s.m s.pos s.base s.family.indep
    (s.base_local hx) s.scale s.scales (fun n => ⟨(s.family.k n).log2, rfl⟩)
    (s.family.ξ / 4 / 2) (by linarith [h.1]) hb (dyadic_bound s.family)
  exact ⟨γ, c₀, hγ, hγ'.trans hb, hc, hg⟩

end Centres

namespace Model

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ_[p]]

theorem packets (M : Model k x) (hS : FromBall)
    (hx : ∀ i, x i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p])) : M.centres.Packets :=
  M.centres.packets hS (M.appended_local hx)

end Model
end SectionConjecture.LogBound.Approximation
