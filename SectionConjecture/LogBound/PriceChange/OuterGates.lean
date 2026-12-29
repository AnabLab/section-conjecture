import SectionConjecture.LogBound.PriceChange.OuterRoom

/-!
# Scalar gates with measured endpoint comparisons

Trcal 449–495 and trwindow 316–351. The played scalar path uses the same
sampled representatives for both marked schedules. After identifying the
markings on the selected thermal days, use the two sample comparisons to
bound the displacement on the prepared link pages.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT Filter
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts ProductDisks
open ScalarSteps Matrix PadicSchanuel Polylogarithm FourierFrames
open TorusPaths TorusActions TorusCovariance
open OAI.AlgebraicGeometry.ZilberPink.Grid
open PriceChange PriceChange.TerminalBudget PriceBounds
open ShiftedLattice Leakage RecoveryOrders
open PriceChange.TerminalBudget.Schedule
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {k α ε δ L : ℝ} {w : Regime} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}
    {Z : Type} [AddCommGroup Z] {z : c.fuel.A Z} (l : Link s z ε)

local notation "R₀" => fest I s.M'

/-- Use the endpoint comparisons on the same representatives that were
played to pay the path. Additivity is needed for the four sampled turns.
The distance on the prepared pages is paid on both marked schedules. -/
theorem Link.paid_path_of_endpoint_comparisons (same : s.J' = s.J) (wide : ScaleCap.width ≤ L)
    {shape : Shape} {N n P : ℕ} [NeZero N] {pc : GL shape.Wire (ZMod N) →* Equiv.Perm s.Y'}
    (w : Fin (n + 1) → shape.Code) (i : Fin (n + 1) → shape.Q)
    {v : Fin (n + 2) → ℕ → shape.Q → ℂ}
    (x : Fin (n + 2) → c.fuel.A s.Y') (outer : ∀ a, Arena.Caps 0 L (x (Link.pathEnd n a)))
    (y : Fin (n + 2) → ∀ b : (R₀).Cast, Dome c.fuel.C c.fuel.Bin (c.fuel.page b.n s.Y'))
    (hy : ∀ a, I.season.Plays (thaw I.G s.J (x a)) (y a))
    (orders : SharedOrders k P) (μ : AbsoluteValue ℂ ℝ)
    (path : ∀ᶠ b : (R₀).Cast in I.season.L, ScalarPathPayment c δ w i pc v orders μ b.n
      (fun a => y a b))
    (refs : Bool → Bool → c.fuel.A s.Y') (e : Bool → Bool → GL shape.Wire (ZMod N))
    (additive : ∀ arc a u t, pc (e arc a) (u + t) = pc (e arc a) u + pc (e arc a) t)
    {budget : ℝ}
    (sample : ∀ arc, (dist (refs arc false) (run (pc (e arc false)) (x (Link.pathEnd n false))) +
        dist (run (pc (e arc true)) (x (Link.pathEnd n true))) (refs arc true)) /
          (ScaleCap.width * √(Real.log k)) < budget)
    (targets : ∀ arc, (dist s.y' (refs arc false) + dist (refs arc true) l.v) /
      (ScaleCap.width * √(Real.log k)) ≤ 7 * ε / 128 - δ - budget) :
    ∀ᶠ b : (R₀).Cast in I.season.L, ∀ m, b.n = m + 3 →
      ∀ {price : ∀ j, ThermalPrice.Thermal (c.pod.W.t j)},
      (∀ᶠ j in c.pod.W.U, c.pod.W.price j = price j) →
      GHZ.System (modify c.pod.W price) →
      ∀ f r : ∀ a j, Endpoint N (point (v a j)),
      (∀ᶠ j in c.pod.W.thermalScale.U, ∀ arc a,
        between (s := shape) (marking N (v (Link.pathEnd n a) j))
          (roots arc (vertex v f r j (Link.pathEnd n a))) = e arc a) →
      let Y := (c.fuel.page b.n s.Y').post
      let U := ((R₀).table b.n (s.Y' × s.d'.W) s.d'.pile).post
      let V := (transportModes c orders m 0).post
      let base := basePt (transportModes c orders m n).post
      let action := pageAction c.fuel b.n pc
      ∃ raw : Bool → Fin (n + 1) → (V ◇ U ⇝ V ◇ U),
        (∀ arc t, ArchDecay.Within (W := c.pod.W) (raw arc t)
          (δ / ((n + 1 : ℕ) : ℝ) * signal k m)) ∧
        (∀ arc, let G := gate c orders m U (raw arc) id
          ArchDecay.Within (W := c.pod.W) G (δ * signal k m) ∧
          dist (run G (base ⊠ ((R₀).target s.d' s.J' b s.y').cell))
            (base ⊠ ((R₀).target s.d' s.J b l.v).cell) ≤ 7 * ε / 128 * signal k m) ∧
        ∀ᶠ j in c.pod.W.thermalScale.U,
          ∃ h : ∀ t : Fin (n + 1), Admissible μ
              (vertex v f r j t.succ) (vertex v f r j t.castSucc) (i t) (w t),
          let pair := ofSteps (Calendar.width orders m j) (vertex v f r j) i w h id
          let zip := rowZip (pageLen c.fuel.B b.n) s.Y' s.d'.W j
          ∀ p : GL shape.Wire (ZMod N) →* Equiv.Perm (U j),
            (∀ g (x : Y j) z t, p g (zip (x, z), t) = (zip (action j g x, z), t)) →
            ∀ arc, Marked c orders m j U p (raw arc) arc pair.2 := by
  filter_upwards [l.paid_path_at_targets same wide w i x outer y hy orders μ path] with b hb
  intro m hm price eq sys f r turns
  have room := l.outer_room_at_targets (δ := δ) pc x refs f r e turns sample targets
  obtain ⟨raw, steps, rate, marked⟩ := hb m hm eq sys f r
  intro Y U V base action
  refine ⟨raw, steps, ?_, marked⟩
  intro arc G
  refine ⟨(rate arc).1, (rate arc).2 ?_ (room arc)⟩
  filter_upwards [turns] with j hj a u t
  rw [hj arc a]
  exact additive arc a u t

end SectionConjecture.LogBound
