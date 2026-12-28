import SectionConjecture.LogBound.PassiveWindows.ScalarTurnErrors

/-!
# Outer errors on the scalar page

Trcal 449–495 and trchoice 425–438. Apply both estimates to the same
cast. The walk turns the original page. The dressing and the unused
registers are the same on the two sides of each distance.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows.JointCast
noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit CAT Presentation Filter
open HodgeBounds RecoveryOrders
open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)
open scoped Alphabet Topology

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  (r s : RecoveryOrders G F S)
  {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {Q : SeedTable}
  (e : SeedPreparation Q Y)

set_option quotPrecheck false in
local notation "bare" n:max => Stable (Cell (F.b.env F.side F.price)) (F.page n Y).post

/-- Reinstall the unchanged ancillas after a turn of the scalar page. -/
def turnCell (n : ℕ) (x : bare n) :=
  run (F.zipG n Y e.W).toDoor (x ⊠ (s.dress n e.anc).val.cell) ⊠
    (s.restful n e.pile).cell

omit [AddCommGroup Y] in
theorem turnCell_dist (n : ℕ) (x x' : bare n) :
    dist (turnCell s e n x) (turnCell s e n x') = dist x x' := by
  simp only [turnCell, dist_pack_right, dist_run]

variable [∀ R, WSpace (Dome F.C S R)]

/-- Both plays and the residual distances are measured on the original
page. The result is on the installed register of the terminal gate. -/
theorem scalar_walk_errors (h : r.Hot) (hk : 1 < F.k)
    {J J' ε δ θ : ℝ} {z y : A Y} {x₀ x₁ : G Y}
    {a₀ a₁ : ∀ c : r.Cast, Dome F.C S (F.page c.n Y)}
    (p₀ : r.season.Plays x₀ a₀) (p₁ : r.season.Plays x₁ a₁)
    (room : (dist (thaw G J' z) x₀ + dist x₁ (thaw G J y)) /
      (ScaleCap.width * √(Real.log F.k)) + θ < 7 * ε / 128 - δ) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ m, c.n = m + 3 →
      ∀ x x' : bare c.n, dist (a₀ c).val.cell x + dist x' (a₁ c).val.cell ≤ θ * signal F.k m →
        dist (s.target e J' c z).cell (turnCell s e c.n x) +
          dist (turnCell s e c.n x') (s.target e J c y).cell ≤
          (7 * ε / 128 - δ) * signal F.k m := by
  filter_upwards [scalar_turn_errors r s e h hk p₀ p₁ room] with c hc m hm x x' hx
  apply hc m hm
  change dist (turnCell s e c.n (a₀ c).val.cell) (turnCell s e c.n x) +
    dist (turnCell s e c.n x') (turnCell s e c.n (a₁ c).val.cell) ≤ _
  rwa [turnCell_dist, turnCell_dist]

end
end SectionConjecture.LogBound.PassiveWindows.JointCast
