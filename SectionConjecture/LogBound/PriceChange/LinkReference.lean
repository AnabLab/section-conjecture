import SectionConjecture.LogBound.BoundaryCosts.Link
import SectionConjecture.LogBound.PriceChange.AdornSchedule
import SectionConjecture.LogBound.ScalarSteps.FlagLoops

/-!
# Gates in the original coordinates at the two link targets

Trcal 449–495 and trchoice 425–438. A gate expressed back in the
original page coordinates needs only the two unturned distances.
The same cast works for all Taylor modes and all such gates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT Filter
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts JointPlan ProductDisks
open ScalarSteps Matrix PadicSchanuel Polylogarithm FourierFrames
open TorusPaths TorusActions TorusCovariance
open OAI.AlgebraicGeometry.ZilberPink.Grid
open SurfaceEnergy.JetCost PriceChange PriceChange.TerminalBudget PriceBounds
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {k α ε δ : ℝ} {w : Regime} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}
    {Z : Type} [AddCommGroup Z]
    {z : c.fuel.A Z} (l : Link s z ε)

local notation "R₀" => fest I s.M'

/-- Adjoin the passive page and pay both discrepancies directly in the
original scalar space. No permutation of the limiting targets is needed. -/
theorem Link.reference_at_targets (same : s.J' = s.J)
    {L : ℝ} (wide : ScaleCap.width ≤ L)
    (x : Bool → c.fuel.A s.Y') (cap : ∀ i, Arena.Caps 0 L (x i))
    {a : Bool → ∀ b : (R₀).Cast, Dome c.fuel.C c.fuel.Bin (c.fuel.page b.n s.Y')}
    (plays : ∀ i, I.season.Plays (thaw I.G s.J (x i)) (a i))
    (room : (dist s.y' (x false) + dist (x true) l.v) /
      (ScaleCap.width * √(Real.log k)) < 7 * ε / 128 - δ) :
    ∀ᶠ b : (R₀).Cast in I.season.L, ∀ m, b.n = m + 3 →
      ∀ (T : ThermalReg c.pod.W.thermalScale),
      let Y := (c.fuel.page b.n s.Y').post
      ∀ g : T ◇ Y ⇝ T ◇ Y,
        dist (run g (basePt T ⊠ (a false b).val.cell))
            (basePt T ⊠ (a true b).val.cell) ≤ δ * signal k m →
        ArchDecay.Within (W := c.pod.W) g (δ * signal k m) →
        let G := adornGate R₀ s.d' b.n T g
        dist (run G (basePt T ⊠ ((R₀).target s.d' s.J' b s.y').cell))
            (basePt T ⊠ ((R₀).target s.d' s.J b l.v).cell) ≤ 7 * ε / 128 * signal k m ∧
          ArchDecay.Within (W := c.pod.W) G (δ * signal k m) := by
  have hk : 1 < c.fuel.k := lt_of_lt_of_le (by norm_num) c.large
  have pay := PassiveWindows.JointCast.scalar_turn_errors R₀ R₀ s.d' (heated I s.M') hk
    (J := s.J) (J' := s.J') (ε := ε) (δ := δ) (θ := 0) (z := s.y') (y := l.v)
    (plays false) (plays true) (by
      rw [add_zero, same, dist_thaw I.G l.pos (l.split.mono le_rfl wide) (cap false),
        dist_thaw I.G l.pos (cap true) (l.transported.mono le_rfl wide)]
      exact room)
  filter_upwards [pay] with b hb m hm T Y g step rate G
  refine ⟨?_, adornGate_within R₀ s.d' b.n T rate⟩
  let u := fun i => ((R₀).adorn s.d' b.n (a i b).val).cell
  have errors := hb m hm (u false) (u true) (by simp [u])
  change _ ≤ (7 * ε / 128 - δ) * signal k m at errors
  have move := adornGate_dist R₀ s.d' b.n T g (a false b).val (a true b).val
  refine (dist_triangle4 _ (run G (basePt T ⊠ u false)) (basePt T ⊠ u true) _).trans ?_
  rw [dist_run, dist_pack_left, dist_pack_left, add_right_comm]
  exact (add_le_add errors (move.trans_le step)).trans_eq (by rw [← add_mul, sub_add_cancel])

end
end SectionConjecture.LogBound
