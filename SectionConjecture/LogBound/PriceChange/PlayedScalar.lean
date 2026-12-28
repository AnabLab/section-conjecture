import SectionConjecture.LogBound.PriceChange.RawMotor
import SectionConjecture.LogBound.ScalarSteps.PlayedMenu

/-!
# Scalar transport on the played representatives

For the single scalar step in trcal 449–495, choose the tolerances in the order
of §23.8 and the addendum, Supplement 3. Use the horizontal disks on the full
flags, before restriction. On the common plays from pojunction 187–201 the
resulting Taylor gate pays both the distance and the two operator estimates
in source signal units. The estimates hold for any choice of endpoint markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit CAT ShiftedLattice Leakage
open PeriodBounds HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open SurfaceEnergy.JetCost RecoveryOrders Matrix
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames FlagConstruction TorusPaths
open TorusActions TorusCovariance
open ScalarSteps PriceBounds
open scoped Alphabet Topology

/-- Bounds fixed before choosing the played representatives, in the order of
trcal 449–495. The width and the shifted cap determine the two strip depths.
The same fraction pays the displacement and both operator norms. -/
structure ScalarStepBounds (s : Shape) (C K : ℕ) (D M ε ρ τ k H : ℝ) : Prop where
  /-- The horizontal disk construction uses this height. -/
  height : H = 2 * ρ * k ^ 9
  /-- Lower bound for the endpoint estimates. -/
  large : 100 ≤ H
  /-- The disk estimate is uniform over the allowed codes. -/
  disks : DiskEstimates s C K τ H
  /-- Paired fees are bounded in the original signal units. -/
  fee : ∀ m : ℕ, 3 * 10 ^ 6 * (signal k (m + 3) * ρ) ≤ ε * signal k m
  /-- A single radius and a single deep tolerance suffice for every played pair. -/
  strips : ∃ B ζ : ℝ, 2 * M * √D < √2 * B ∧
    ErrorBudget ρ (stripDepth (40 * M * √D) ρ) (stripDepth (40 * M * √D) ζ)
      (B * 2) ζ τ τ

/-- Choose the fraction and the exponent before the width and cap, then the
disk tolerance before the scale and the finite diagram (pojunction 187–201). -/
theorem scalar_step_bounds (s : Shape) (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (ρ : ℝ) (K : ℕ), 0 < ρ ∧ ∀ D M : ℝ, 0 ≤ D → 0 ≤ M → ∃ τ : ℝ, 0 < τ ∧
      ∀ᶠ k : ℝ in atTop, ScalarStepBounds s C K D M ε ρ τ k (2 * ρ * k ^ 9) := by
  obtain ⟨ρ, K, hr, fee, first⟩ := strip_schedule s C he
  refine ⟨ρ, K, hr, fun D M hd hm => ?_⟩
  obtain ⟨ζ, _, later⟩ := first D M hd hm
  let B := 2 * M * √D + 1
  have pos : 0 < B := by unfold B; positivity
  have room : 2 * M * √D < √2 * B := by
    have h : 1 ≤ √(2 : ℝ) := by norm_num
    exact (lt_add_one _).trans_le (le_mul_of_one_le_left pos.le h)
  obtain ⟨τ, budget, last⟩ := later B pos
  refine ⟨τ, budget.tau_pos, ?_⟩
  filter_upwards [last] with k hk
  exact ⟨rfl, hk.2.1, hk.2.2.1, fee k hk.1, B, ζ, room, budget⟩

/-- Increase the common exponential allowance for a gate and its inverse. -/
private theorem within_mono {ι : Type} {W : Env ι} {V : ThermalReg W.thermalScale}
    {d : V ⇝ V} {a b : ℝ} (h : ArchDecay.Within (W := W) d a) (hab : a ≤ b) :
    ArchDecay.Within (W := W) d b := by
  have key (η : ℝ) (i : ι) : Real.exp ((a + η) / W.t i) ≤ Real.exp ((b + η) / W.t i) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by gcongr) (W.t_pos i).le)
  exact ⟨fun η he => (h.1 η he).mono fun i hi => hi.trans (key η i),
    fun η he => (h.2 η he).mono fun i hi => hi.trans (key η i)⟩

variable [OriginalSpaceLaws] [Digit]
  {k : ℝ} (g : GateScale k) [g.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws g.fuel.C)]
  {A : Arena} [A.Fold] {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]
  {s : Shape} {N : ℕ} [NeZero N] {w : s.Code} {i : s.Q}
  {pc : GL s.Wire (ZMod N) →* Equiv.Perm X} {read : GL s.Wire ℂ → A X}
  {D H J L M τ δ β α ρ ε : ℝ} {C K P : ℕ}

local instance order_ne (orders : SharedOrders k P) (m j : ℕ) :
    NeZero (Calendar.width orders m j) :=
  ⟨(Calendar.positive orders).ne'⟩

/-- The gate at this replica uses the paired Taylor order for every
admissible price and every endpoint marking. Both estimates are charged
in the source signal units of trcal 449–495. -/
def ScalarPayment (ε : ℝ) (w : s.Code) (i : s.Q)
    (pc : GL s.Wire (ZMod N) →* Equiv.Perm X) (v : Bool → ℕ → s.Q → ℂ)
    (orders : SharedOrders k P) (μ : AbsoluteValue ℂ ℝ) (n : ℕ)
    (y : Bool → Dome g.fuel.C g.fuel.Bin (g.fuel.page n X)) : Prop :=
  ∀ m, n = m + 3 →
    ∀ {price : ∀ j, ThermalPrice.Thermal (g.pod.W.t j)},
    (∀ᶠ j in g.pod.W.U, g.pod.W.price j = price j) →
    GHZ.System (modify g.pod.W price) →
    ∀ r : ∀ b j, Endpoint N (point (v b j)),
    let act := pageAction g.fuel n pc
    let d := Calendar.width orders m
    ∃ e : JetRegister (g.fuel.page n X).post d ⇝ JetRegister (g.fuel.page n X).post d,
      (∀ᶠ j in g.pod.W.thermalScale.U, EqOutside i (v false j) (v true j) ∧
        Small μ w i (point (v false j)) ∧ Small μ w i (point (v true j)) ∧
        ∀ a : Route N i (point (v false j)) (point (v true j)),
          evalGL j e = Route.port (act j) μ w (d j) a (r false j) (r true j)) ∧
      dist (run e (basePt (mode g.pod.W.thermalScale d) ⊠
          run (R := ThermalReg g.pod.W.thermalScale) (turn act (v false) (r false))
            (y false).val.cell))
        (basePt (mode g.pod.W.thermalScale d) ⊠
          run (R := ThermalReg g.pod.W.thermalScale) (turn act (v true) (r true))
            (y true).val.cell) ≤ ε * signal k m ∧
      ArchDecay.Within (W := g.pod.W) e (ε * signal k m)

omit [Fact (FlagTests.FlagTemplateLaws g.fuel.C)] [AddCommGroup X] in
/-- One step of the scalar junction (pojunction 187–201) once the menus,
the two strips and their boundary loops have been supplied at this replica. -/
theorem scalar_payment_of_menu {B ζ : ℝ} (n : ℕ)
    (supply : DiskEstimates s C K τ H) (hH : 100 ≤ H) (hscale : H = 2 * ρ * k ^ 9)
    (cost_bound : ∀ m : ℕ, 3 * 10 ^ 6 * (signal k (m + 3) * ρ) ≤ ε * signal k m)
    (budget : ErrorBudget ρ (stripDepth (40 * M * √D) ρ) (stripDepth (40 * M * √D) ζ)
      (B * 2) ζ τ τ)
    (order : H ^ K ≤ (N : ℝ))
    (code : s.CodeBounds w (H ^ C))
    {u : Bool → s.Q → ℂ} {v : Bool → ℕ → s.Q → ℂ}
    (ends : ∀ a, s.AdmissibleEndpoint w H (u a))
    (off : ∀ a b, EqOutside i (u a) (u b))
    (drift : ∀ a, Tendsto (v a) g.pod.W.thermalScale.U (𝓝 (u a)))
    (fixed : ∀ a b, ∀ᶠ j in g.pod.W.thermalScale.U, EqOutside i (v a j) (v b j))
    (y : Bool → Dome g.fuel.C g.fuel.Bin (g.fuel.page n X))
    (orders : SharedOrders k P)
    (μ : AbsoluteValue ℂ ℝ) (hμ : ∀ z, μ z = ‖z‖)
    (menu : Bool → Bool → Finset (s.Label w i N))
    (tests : ∀ a b, ∀ l ∈ menu a b, HasHorizontalDisk τ H K (u a) (u b) l)
    (fetch : ∀ a b, ∃ B', ∀ᶠ j in g.pod.W.thermalScale.U,
      HasLogDisks H B' (menu a b) (v a j) (v b j))
    (strips : StripApprox n y (stripDepth (40 * M * √D) ρ) ρ ∧
      StripApprox n y (stripDepth (40 * M * √D) ζ) ζ ∧
      ∀ a b, ∀ l ∈ menu a b,
        ∃ f : C(Circle, Dome g.fuel.C g.fuel.Bin (g.fuel.page n X)),
          dist (wCenter f) (y b) ≤ signal k n * τ / 2 ∧
          (∀ z, dist (f z) (y a) ≤ signal k n * B) ∧ ∀ z ∈ l.good,
            dist (f z).val.cell
              (run (MatrixIso.perm fun j => pageAction g.fuel n pc j (l.jump z))
                (y a).val.cell) ≤ signal k n * τ / 2) :
    ScalarPayment g ε w i pc v orders μ n y := by
  let : PeriodBounds.Mask.Full (show PeriodBounds.Mask (Safe g.pod.b.arch) from g.fuel.Bin) :=
    inferInstanceAs (PeriodBounds.Mask.Full g.fuel.Bin)
  have hk := g.large
  have hρ := budget.eta_pos
  intro m hm price h U r
  obtain ⟨⟨z₁, strip₁, short⟩, ⟨z₂, strip₂, deep⟩, loops⟩ := strips
  have tuned : Tuned g.pod.W.thermalScale (Calendar.width orders m) (signal k n * ρ) H := by
    rw [hm, hscale]
    exact Calendar.tuned (w := g.pod.W.thermalScale) orders hk hρ m id
      (tendsto_id.mono_left g.free) (.of_forall (congrFun g.tick))
  obtain ⟨e, route, dist, cost⟩ := scaled_marked_transport_of_menu (F := g.pod) (S := g.fuel.Bin)
    (A := g.fuel.page n X) h U (pageAction g.fuel n pc) r μ hμ supply order code ends off
    drift fixed hH y hk (congrArg (signal k) hm) tuned budget z₁ z₂ strip₁ strip₂
    short deep menu tests fetch loops
  have fee : 3 * 10 ^ 6 * (signal k n * ρ) ≤ ε * signal k m := by
    rw [hm]
    exact cost_bound m
  exact ⟨e, route, dist.trans fee, within_mono cost fee⟩

/-- The selected scalar step in trcal 449–495, before restriction of the inputs.
Use the same plays for the initial comparison and every horizontal disk in the menu
(pojunction 187–201). The route, displacement and both operator bounds use one gate
at the original prices, with the paired Taylor order for the actual replica. -/
theorem played_scalar_step (q : FlagReading pc read H K L δ β)
    (bounds : ScalarStepBounds s C K D M ε ρ τ k H)
    (p : g.fuel.SynchronizedShift A) (hd : 0 ≤ D) (hM : 0 ≤ M)
    (hw : width X ≤ D * Real.log k) (hJ : 0 ≤ J) (hL : L + J ≤ M)
    (hb : 0 ≤ β)
    (small : δ + (β + α) < √2 * √(Real.log k) * (τ / 2))
    (order : H ^ K ≤ (N : ℝ))
    (code : s.CodeBounds w (H ^ C))
    {u : Bool → s.Q → ℂ} {v : Bool → ℕ → s.Q → ℂ}
    (ends : ∀ a, s.AdmissibleEndpoint w H (u a))
    (off : ∀ a b, EqOutside i (u a) (u b))
    (drift : ∀ a, Tendsto (v a) g.pod.W.thermalScale.U (𝓝 (u a)))
    (fixed : ∀ a b, ∀ᶠ j in g.pod.W.thermalScale.U, EqOutside i (v a j) (v b j))
    (add : ∀ e ∈ s.returns w i (ZMod N), ∀ x y, pc e (x + y) = pc e x + pc e y)
    (x : Bool → A X) (cap : ∀ a, Arena.Caps 0 L (x a))
    (near : ∀ a Z, s.GradedGLBounds H K Z → s.Close H Z (s.flag w (u a)) →
      dist (read Z) (x a) ≤ α)
    (y : Bool → ∀ c : Visor.Window p, Dome g.fuel.C g.fuel.Bin (g.fuel.page c.n X))
    (hy : ∀ a, p.season.Plays (thaw p.G J (x a)) (y a))
    (orders : SharedOrders k P)
    (μ : AbsoluteValue ℂ ℝ) (hμ : ∀ z, μ z = ‖z‖) :
    ∀ᶠ c : Visor.Window p in p.season.L, ∀ m, c.n = m + 3 →
      ∀ {price : ∀ j, ThermalPrice.Thermal (g.pod.W.t j)},
      (∀ᶠ j in g.pod.W.U, g.pod.W.price j = price j) →
      GHZ.System (modify g.pod.W price) →
      ∀ r : ∀ b j, Endpoint N (point (v b j)),
      let act := pageAction g.fuel c.n pc
      let d := Calendar.width orders m
      ∃ e : JetRegister (g.fuel.page c.n X).post d ⇝ JetRegister (g.fuel.page c.n X).post d,
        (∀ᶠ j in g.pod.W.thermalScale.U, EqOutside i (v false j) (v true j) ∧
          Small μ w i (point (v false j)) ∧ Small μ w i (point (v true j)) ∧
          ∀ a : Route N i (point (v false j)) (point (v true j)),
            evalGL j e = Route.port (act j) μ w (d j) a (r false j) (r true j)) ∧
        dist (run e (basePt (mode g.pod.W.thermalScale d) ⊠
            run (R := ThermalReg g.pod.W.thermalScale) (turn act (v false) (r false))
              (y false c).val.cell))
          (basePt (mode g.pod.W.thermalScale d) ⊠
            run (R := ThermalReg g.pod.W.thermalScale) (turn act (v true) (r true))
              (y true c).val.cell) ≤ ε * signal k m ∧
        ArchDecay.Within (W := g.pod.W) e (ε * signal k m) := by
  have hk := g.large
  obtain ⟨B, ζ, hr, budget⟩ := bounds.strips
  have room : 2 * L * √D < √2 * B := by
    apply lt_of_le_of_lt _ hr
    have hl : L ≤ M := (le_add_of_nonneg_right hJ).trans hL
    gcongr
  have hρ := budget.eta_pos
  have hζ := budget.zeta_pos
  have supply := bounds.disks
  have hH := bounds.large
  have hscale := bounds.height
  obtain ⟨menu, tests, fetch, event⟩ :=
    q.played_menu (scale := g.pod.W.thermalScale) p
      (show 1 < k by linarith) hd hM hw hJ hL room hb small hρ hζ
      supply order code ends off drift fixed add x cap near y hy
  filter_upwards [event] with c hc
  exact scalar_payment_of_menu g c.n supply hH hscale bounds.fee budget order code ends off
    drift fixed (fun a => y a c) orders μ hμ menu tests fetch hc

end

end SectionConjecture.LogBound.PriceChange
