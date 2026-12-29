import SectionConjecture.LogBound.PriceChange.LinkSchedule
import SectionConjecture.LogBound.PriceChange.PlayedPath

/-!
# Paid scalar paths between the two link targets

Trcal 449–495, trchoice 425–438 and pojunction 146–164. Choose a single
cast for the played path and the two ends of the link. At every admissible
price, both markings of the schedule have the same vertices and tags.
The comparison with the link only needs room for the two outer changes
of marking on the side where the estimate is used.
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
    {read : GL shape.Wire ℂ → c.fuel.A s.Y'}
    {D H L B τ θ β γ ρ : ℝ} {C K P : ℕ}

/-- The two end vertices of the schedule, in order of application. -/
def Link.pathEnd (n : ℕ) (i : Bool) : Fin (n + 2) :=
  if i then 0 else Fin.last (n + 1)

/-- Use the full path payments at the link targets. The hypotheses on the
path are independent of how its gates were obtained. In particular the
measured scalar representatives may use the whole unit band. -/
theorem Link.paid_path_at_targets (same : s.J' = s.J) (wide : ScaleCap.width ≤ L)
    (w : Fin (n + 1) → shape.Code) (i : Fin (n + 1) → shape.Q)
    {v : Fin (n + 2) → ℕ → shape.Q → ℂ}
    (x : Fin (n + 2) → c.fuel.A s.Y')
    (outer : ∀ a, Arena.Caps 0 L (x (Link.pathEnd n a)))
    (y : Fin (n + 2) → ∀ b : (R₀).Cast, Dome c.fuel.C c.fuel.Bin (c.fuel.page b.n s.Y'))
    (hy : ∀ a, I.season.Plays (thaw I.G s.J (x a)) (y a))
    (orders : SharedOrders k P) (μ : AbsoluteValue ℂ ℝ)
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
      let base := basePt (transportModes c orders m n).post
      let action := pageAction c.fuel b.n pc
      let perm := fun arc a j => pc (between (s := shape) (marking N (v (Link.pathEnd n a) j))
        (roots arc (vertex v f r j (Link.pathEnd n a))))
      ∃ raw : Bool → Fin (n + 1) → (V ◇ U ⇝ V ◇ U),
        (∀ arc t, ArchDecay.Within (W := c.pod.W) (raw arc t)
          (δ / ((n + 1 : ℕ) : ℝ) * signal k m)) ∧
        (∀ arc, let G := gate c orders m U (raw arc) id
          ArchDecay.Within (W := c.pod.W) G (δ * signal k m) ∧
          ((∀ᶠ j in c.pod.W.thermalScale.U,
              ∀ a u t, perm arc a j (u + t) = perm arc a j u + perm arc a j t) →
            (∀ᶠ j in c.pod.W.thermalScale.U,
              (dist s.y' (run (perm arc false j) (x (Link.pathEnd n false))) +
                dist (run (perm arc true j) (x (Link.pathEnd n true))) l.v) /
                  (ScaleCap.width * √(Real.log k)) < 7 * ε / 128 - δ) →
            dist (run G (base ⊠ ((R₀).target s.d' s.J' b s.y').cell))
              (base ⊠ ((R₀).target s.d' s.J b l.v).cell) ≤ 7 * ε / 128 * signal k m)) ∧
        ∀ᶠ j in c.pod.W.thermalScale.U,
          ∃ h : ∀ t : Fin (n + 1), Admissible μ
              (vertex v f r j t.succ) (vertex v f r j t.castSucc) (i t) (w t),
          let pair := ofSteps (Calendar.width orders m j) (vertex v f r j) i w h id
          let zip := rowZip (pageLen c.fuel.B b.n) s.Y' s.d'.W j
          ∀ p : GL shape.Wire (ZMod N) →* Equiv.Perm (U j),
            (∀ g (x : Y j) z t, p g (zip (x, z), t) = (zip (action j g x, z), t)) →
            ∀ arc, Marked c orders m j U p (raw arc) arc pair.2 := by
  have cost := l.paid_schedule_at_targets (δ := δ) same wide orders pc (x ∘ Link.pathEnd n)
    outer (a := y ∘ Link.pathEnd n) (fun a => hy _)
  filter_upwards [path, cost] with b hp hc m hm price eq sys f r
  obtain ⟨g, steps, rate, marked⟩ := hp m hm eq sys f r
  intro Y U V base action perm
  refine ⟨fun arc t => adornGate R₀ s.d' b.n V (g arc t),
    fun arc t => adornGate_within R₀ s.d' b.n V (steps arc t).2, ?_, ?_⟩
  · intro arc G
    have pair := rate arc
    refine ⟨?_, ?_⟩
    · have h := adornGate_within R₀ s.d' b.n _ pair.2
      rw [adornGate_schedule] at h
      exact h
    · intro additive room
      exact (hc m hm (v ∘ Link.pathEnd n) (fun a j => roots arc (vertex v f r j (Link.pathEnd n a)))
        additive room _ n id (g arc) pair.1 pair.2).1
  · filter_upwards [marked] with j hj
    obtain ⟨h, hh⟩ := hj
    refine ⟨h, ?_⟩
    intro pair zip p act arc
    exact adornGate_marked s.d' b.n c orders m j R₀ (action j) p
      (fun a x z => act a x z.1 z.2) (g arc) pair.2 (hh arc).1

/-- The played scalar path now acts on the terminal pages themselves.
The common and arc expressions read the same ordered path, and the
bounds are in the source signal units of that cast. -/
theorem Link.played_path_at_targets (same : s.J' = s.J)
    (q : FlagReading pc read H K L θ β)
    (bounds : ScalarStepBounds shape C K D B (δ / ((n + 1 : ℕ) : ℝ)) ρ τ k H)
    (hd : 0 ≤ D) (hB : 0 ≤ B)
    (hw : Schanuel.width s.Y' ≤ D * Real.log k) (hL : L + s.J ≤ B)
    (hb : 0 ≤ β) (small : θ + (β + γ) < √2 * √(Real.log k) * (τ / 2))
    (order : H ^ K ≤ (N : ℝ))
    (w : Fin (n + 1) → shape.Code) (i : Fin (n + 1) → shape.Q)
    (code : ∀ l, shape.CodeBounds (w l) (H ^ C))
    {u : Fin (n + 2) → shape.Q → ℂ} {v : Fin (n + 2) → ℕ → shape.Q → ℂ}
    (ends : ∀ l a, shape.AdmissibleEndpoint (w l) H (u (stepVertex l a)))
    (off : ∀ l, EqOutside (i l) (u l.succ) (u l.castSucc))
    (drift : ∀ a, Tendsto (v a) c.pod.W.thermalScale.U (𝓝 (u a)))
    (fixed : ∀ l, ∀ᶠ j in c.pod.W.thermalScale.U,
      EqOutside (i l) (v l.succ j) (v l.castSucc j))
    (add : ∀ l, ∀ e ∈ shape.returns (w l) (i l) (ZMod N), ∀ x y, pc e (x + y) = pc e x + pc e y)
    (x : Fin (n + 2) → c.fuel.A s.Y') (cap : ∀ a, Arena.Caps 0 L (x a))
    (outer : ∀ a, Arena.Caps 0 ScaleCap.width (x (Link.pathEnd n a)))
    (near : ∀ l a T, shape.GradedGLBounds H K T →
      shape.Close H T (shape.flag (w l) (u (stepVertex l a))) →
      dist (read T) (x (stepVertex l a)) ≤ γ)
    (y : Fin (n + 2) → ∀ b : (R₀).Cast, Dome c.fuel.C c.fuel.Bin (c.fuel.page b.n s.Y'))
    (hy : ∀ a, I.season.Plays (thaw I.G s.J (x a)) (y a))
    (orders : SharedOrders k P)
    (μ : AbsoluteValue ℂ ℝ) (hμ : ∀ z, μ z = ‖z‖) :
    ∀ᶠ b : (R₀).Cast in I.season.L, ∀ m, b.n = m + 3 →
      ∀ {price : ∀ j, ThermalPrice.Thermal (c.pod.W.t j)},
      (∀ᶠ j in c.pod.W.U, c.pod.W.price j = price j) →
      GHZ.System (modify c.pod.W price) →
      ∀ f r : ∀ a j, Endpoint N (point (v a j)),
      let Y := (c.fuel.page b.n s.Y').post
      let U := ((R₀).table b.n (s.Y' × s.d'.W) s.d'.pile).post
      let V := (transportModes c orders m 0).post
      let base := basePt (transportModes c orders m n).post
      let action := pageAction c.fuel b.n pc
      let perm := fun arc a j => pc (between (s := shape) (marking N (v (Link.pathEnd n a) j))
        (roots arc (vertex v f r j (Link.pathEnd n a))))
      ∃ raw : Bool → Fin (n + 1) → (V ◇ U ⇝ V ◇ U),
        (∀ arc t, ArchDecay.Within (W := c.pod.W) (raw arc t)
          (δ / ((n + 1 : ℕ) : ℝ) * signal k m)) ∧
        (∀ arc, let G := gate c orders m U (raw arc) id
          ArchDecay.Within (W := c.pod.W) G (δ * signal k m) ∧
          ((∀ᶠ j in c.pod.W.thermalScale.U,
              ∀ a u t, perm arc a j (u + t) = perm arc a j u + perm arc a j t) →
            (∀ᶠ j in c.pod.W.thermalScale.U,
              (dist s.y' (run (perm arc false j) (x (Link.pathEnd n false))) +
                dist (run (perm arc true j) (x (Link.pathEnd n true))) l.v) /
                  (ScaleCap.width * √(Real.log k)) < 7 * ε / 128 - δ) →
            dist (run G (base ⊠ ((R₀).target s.d' s.J' b s.y').cell))
              (base ⊠ ((R₀).target s.d' s.J b l.v).cell) ≤ 7 * ε / 128 * signal k m)) ∧
        ∀ᶠ j in c.pod.W.thermalScale.U,
          ∃ h : ∀ t : Fin (n + 1), Admissible μ
              (vertex v f r j t.succ) (vertex v f r j t.castSucc) (i t) (w t),
          let pair := ofSteps (Calendar.width orders m j) (vertex v f r j) i w h id
          let zip := rowZip (pageLen c.fuel.B b.n) s.Y' s.d'.W j
          ∀ p : GL shape.Wire (ZMod N) →* Equiv.Perm (U j),
            (∀ g (x : Y j) z t, p g (zip (x, z), t) = (zip (action j g x, z), t)) →
            ∀ arc, Marked c orders m j U p (raw arc) arc pair.2 := by
  have path := played_scalar_path c q bounds I hd hB hw l.pos hL hb small order w i code
    ends off drift fixed add x cap near y hy orders μ hμ
  exact l.paid_path_at_targets same le_rfl w i x outer y hy orders μ path

end
end SectionConjecture.LogBound
