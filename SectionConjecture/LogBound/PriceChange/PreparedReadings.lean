import SectionConjecture.LogBound.PriceChange.AdornReference
import SectionConjecture.LogBound.PriceChange.LinkReference
import SectionConjecture.LogBound.PriceChange.LinkPlayed

/-!
# One prepared link gate with both arithmetic readings

Trcal 449–495, trchoice 407–438. Pay the comparison to the two
targets just once, in source signal units. At the same cast and
price either family of arithmetic steps reads this one gate.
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
open ShiftedLattice Leakage FlagConstruction Polylogarithm.Shape RecoveryOrders
open PriceChange.TerminalBudget.Schedule
open scoped Alphabet Topology

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {k α ε δ : ℝ} {w : Regime} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}
    {Z : Type} [AddCommGroup Z]
    {z : c.fuel.A Z} (l : Link s z ε)

local notation "R₀" => fest I s.M'

variable {shape : Shape} {N n : ℕ} [NeZero N]
    {pc : GL shape.Wire (ZMod N) →* Equiv.Perm s.Y'}
    {L : ℝ} {P : ℕ}

open VolumeComparison Puiseux Groups

attribute [local instance] Run.fin Run.dec

/-- Both arithmetic readings on one gate, at their own ports. The cast
precedes the price and the two independent lists of markings. The unit
for each list of actions is chosen before its port. -/
theorem Link.paid_reference_path (same : s.J' = s.J) (wide : ScaleCap.width ≤ L)
    (w : Fin (n + 1) → shape.Code) (i : Fin (n + 1) → shape.Q)
    {v : Fin (n + 2) → ℕ → shape.Q → ℂ}
    (x : Fin (n + 2) → c.fuel.A s.Y')
    (outer : ∀ a, Arena.Caps 0 L (x (Link.pathEnd n a)))
    (y : Fin (n + 2) → ∀ b : (R₀).Cast, Dome c.fuel.C c.fuel.Bin (c.fuel.page b.n s.Y'))
    (hy : ∀ a, I.season.Plays (thaw I.G s.J (x a)) (y a))
    (orders : SharedOrders k P) (μ : AbsoluteValue ℂ ℝ)
    (hv : Radicals.Tame N μ)
    (room : (dist s.y' (x (Link.pathEnd n false)) + dist (x (Link.pathEnd n true)) l.v) /
      (ScaleCap.width * √(Real.log k)) < 7 * ε / 128 - δ)
    (path : ∀ᶠ b : (R₀).Cast in I.season.L, ScalarPathPayment c δ w i pc v orders μ b.n
      (fun a => y a b)) :
    ∀ᶠ b : (R₀).Cast in I.season.L, ∀ m, b.n = m + 3 →
      ∀ {price : ∀ j, ThermalPrice.Thermal (c.pod.W.t j)},
      (∀ᶠ j in c.pod.W.U, c.pod.W.price j = price j) →
      GHZ.System (modify c.pod.W price) →
      ∀ f r : ∀ a j, Endpoint N (point (v a j)),
      let Y := (c.fuel.page b.n s.Y').post
      let U := ((R₀).table b.n (s.Y' × s.d'.W) s.d'.pile).post
      let V := (transportModes c orders m 0).post
      let B := (transportModes c orders m n).post
      let action := pageAction c.fuel b.n pc
      ∃ raw : Bool → Fin (n + 1) → (V ◇ Y ⇝ V ◇ Y),
        let gate₀ := referenceGate c orders m Y action v f r raw false
        let G := adornGate R₀ s.d' b.n B gate₀
        (∀ arc t, ArchDecay.Within (W := c.pod.W) (raw arc t)
          (δ / ((n + 1 : ℕ) : ℝ) * signal k m)) ∧
        dist (run G (basePt B ⊠ ((R₀).target s.d' s.J' b s.y').cell))
          (basePt B ⊠ ((R₀).target s.d' s.J b l.v).cell) ≤ 7 * ε / 128 * signal k m ∧
        ArchDecay.Within (W := c.pod.W) G (δ * signal k m) ∧
        ∀ᶠ j in c.pod.W.thermalScale.U,
          ∀ {J K : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+} (arc : Bool)
            (u : Fin (n + 1) → Piece K e (Fin (Calendar.width orders m j) × Y j)),
          ∃ out : Piece K e ((B ◇ U) j),
            out.cost = (List.ofFn (fun t => (u t).cost)).foldr GrowthBudget.merge 0 ∧
              ∀ port : Port J K .arch, (∀ t, (u t).Reads port ((raw arc t).mat j)) →
                out.Reads port (G.mat j) := by
  have pay := l.reference_at_targets (δ := δ) same wide (x ∘ Link.pathEnd n) outer
    (a := y ∘ Link.pathEnd n) (fun a => hy _) room
  filter_upwards [path, pay] with b hp hc m hm price eq sys f r
  intro Y U V B action
  obtain ⟨raw, steps, cost, _, marked⟩ :=
    ScalarPathPayment.reference c hp hv m hm eq sys f r
  refine ⟨raw, ?_⟩
  intro gate₀ G
  have atTargets := hc m hm B gate₀ (cost false).1 (cost false).2
  refine ⟨steps, atTargets.1, atTargets.2, ?_⟩
  filter_upwards [marked] with j hj J K _ _ _ e arc u
  obtain ⟨h, both⟩ := hj
  exact adorn_reference_reads s.d' b.n c orders m j R₀ action v f r raw i w h both hv arc u

end
end SectionConjecture.LogBound
