import SectionConjecture.LogBound.BoundaryCosts.Link
import SectionConjecture.LogBound.PriceChange.AdornSchedule
import SectionConjecture.LogBound.ScalarSteps.FlagLoops

/-!
# Scalar schedules between the prepared link targets

Trcal 449–495 and trchoice 425–438. Apply the two changes of marking
on the original scalar space and pass to the prepared target cells
at the common shift. The raw gates on this output are exactly the
ones that carry the marked schedule.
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

/-- Allow the played representatives to have a larger upper cap than
the two prepared targets. Only the cap in the translation test changes.
The distance is still measured in the original source units. -/
theorem Link.paid_schedule_at_targets (same : s.J' = s.J)
    {L : ℝ} (wide : ScaleCap.width ≤ L)
    {P : ℕ} (orders : SharedOrders k P)
    {shape : Shape} {N : ℕ} [NeZero N] (pc : GL shape.Wire (ZMod N) →* Equiv.Perm s.Y')
    (x : Bool → c.fuel.A s.Y') (cap : ∀ i, Arena.Caps 0 L (x i))
    {a : Bool → ∀ b : (R₀).Cast, Dome c.fuel.C c.fuel.Bin (c.fuel.page b.n s.Y')}
    (plays : ∀ i, I.season.Plays (thaw I.G s.J (x i)) (a i)) :
    ∀ᶠ b : (R₀).Cast in I.season.L, ∀ m, b.n = m + 3 →
      ∀ (v : Bool → c.fuel.ι → shape.Q → ℂ) (roots : ∀ i j, Endpoint N (point (v i j))),
      (∀ᶠ j in c.fuel.C.U,
        let e := fun i => pc (between (s := shape) (marking N (v i j)) (roots i j))
        ∀ i u t, e i (u + t) = e i u + e i t) →
      (∀ᶠ j in c.fuel.C.U,
        let e := fun i => pc (between (s := shape) (marking N (v i j)) (roots i j))
        (dist s.y' (run (e false) (x false)) + dist (run (e true) (x true)) l.v) /
          (ScaleCap.width * √(Real.log k)) < 7 * ε / 128 - δ) →
      ∀ (E : Type) (n : ℕ) (tags : Fin (n + 1) → E),
      let H := (transportModes c orders m n).post
      let T := (transportModes c orders m 0).post
      let V := (c.fuel.page b.n s.Y').post
      let u := fun i => run (R := ThermalReg c.pod.W.thermalScale)
        (turn (pageAction c.fuel b.n pc) (v i) (roots i)) (a i b).val.cell
      ∀ raw : E → T ◇ V ⇝ T ◇ V,
        let g := Schedule.gate c orders m V raw tags
        dist (run g (basePt H ⊠ u false)) (basePt H ⊠ u true) ≤ δ * signal k m →
        ArchDecay.Within (W := c.pod.W) g (δ * signal k m) →
        let G' := Schedule.gate c orders m _ (fun j => adornGate R₀ s.d' b.n T (raw j)) tags
        dist (run G' (basePt H ⊠ ((R₀).target s.d' s.J' b s.y').cell))
            (basePt H ⊠ ((R₀).target s.d' s.J b l.v).cell) ≤ 7 * ε / 128 * signal k m ∧
          ArchDecay.Within (W := c.pod.W) G' (δ * signal k m) := by
  have hk : 1 < c.fuel.k := lt_of_lt_of_le (by norm_num) c.large
  have ev := PriceChange.played_gate_at_targets (r := R₀) (d := s.d') pc (t := R₀)
    (heated I s.M') hk (J := s.J) (J' := s.J') (ε := ε) (δ := δ) (z := s.y') (y := l.v) plays
  filter_upwards [ev] with b hb m hm v roots add room
  have outer := hb m hm v roots
  intro E n tags H T V u raw g hd hw G'
  have eq : adornGate R₀ s.d' b.n H g = G' := adornGate_schedule s.d' b.n c orders m R₀ raw tags
  rw [← eq]
  refine outer ?_ H g hd hw
  filter_upwards [add, room] with j hj hroom
  dsimp only at hj hroom ⊢
  rw [same, thaw_jump I.G l.pos _ (hj false) (cap false) (l.split.mono le_rfl wide),
    dist_comm _ (thaw I.G s.J l.v),
    thaw_jump I.G l.pos _ (hj true) (cap true) (l.transported.mono le_rfl wide),
    dist_comm l.v]
  exact hroom

/-- Trcal 449–495 and trchoice 425–438. Use the split and transported
scalar points of the link as the prepared targets. The two outer changes
of marking are measured on the original scalar space. -/
theorem Link.played_schedule_at_targets (same : s.J' = s.J)
    {P : ℕ} (orders : SharedOrders k P)
    {shape : Shape} {N : ℕ} [NeZero N] (pc : GL shape.Wire (ZMod N) →* Equiv.Perm s.Y')
    (x : Bool → c.fuel.A s.Y') (cap : ∀ i, Arena.Caps 0 ScaleCap.width (x i))
    {a : Bool → ∀ b : (R₀).Cast, Dome c.fuel.C c.fuel.Bin (c.fuel.page b.n s.Y')}
    (plays : ∀ i, I.season.Plays (thaw I.G s.J (x i)) (a i)) :
    ∀ᶠ b : (R₀).Cast in I.season.L, ∀ m, b.n = m + 3 →
      ∀ (v : Bool → c.fuel.ι → shape.Q → ℂ) (roots : ∀ i j, Endpoint N (point (v i j))),
      (∀ᶠ j in c.fuel.C.U,
        let e := fun i => pc (between (s := shape) (marking N (v i j)) (roots i j))
        ∀ i u t, e i (u + t) = e i u + e i t) →
      (∀ᶠ j in c.fuel.C.U,
        let e := fun i => pc (between (s := shape) (marking N (v i j)) (roots i j))
        (dist s.y' (run (e false) (x false)) + dist (run (e true) (x true)) l.v) /
          (ScaleCap.width * √(Real.log k)) < 7 * ε / 128 - δ) →
      ∀ (E : Type) (n : ℕ) (tags : Fin (n + 1) → E),
      let H := (transportModes c orders m n).post
      let T := (transportModes c orders m 0).post
      let V := (c.fuel.page b.n s.Y').post
      let u := fun i => run (R := ThermalReg c.pod.W.thermalScale)
        (turn (pageAction c.fuel b.n pc) (v i) (roots i)) (a i b).val.cell
      ∀ raw : E → T ◇ V ⇝ T ◇ V,
        let g := Schedule.gate c orders m V raw tags
        dist (run g (basePt H ⊠ u false)) (basePt H ⊠ u true) ≤ δ * signal k m →
        ArchDecay.Within (W := c.pod.W) g (δ * signal k m) →
        let G' := Schedule.gate c orders m _ (fun j => adornGate R₀ s.d' b.n T (raw j)) tags
        dist (run G' (basePt H ⊠ ((R₀).target s.d' s.J' b s.y').cell))
            (basePt H ⊠ ((R₀).target s.d' s.J b l.v).cell) ≤ 7 * ε / 128 * signal k m ∧
          ArchDecay.Within (W := c.pod.W) G' (δ * signal k m) := by
  exact l.paid_schedule_at_targets (δ := δ) same le_rfl orders pc x cap plays

end
end SectionConjecture.LogBound
