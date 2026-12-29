import SectionConjecture.LogBound.InitialMotions.WalkLimits
import SectionConjecture.LogBound.PriceChange.LinkPlayed

/-!
# Scalar calibration along the ordinary walk

Trwindow 316–335, pojunction 146–164 and trcal 449–495. Realize the coordinate
steps from the identity to the deep point and then the ramp. The index zero
stores the ramp, which acts last. All occurrences of a junction use the same
played representative and the two markings of the prescribed vertex.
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
open InitialMotions (walk walkLog walk_limits walk_ends walk_tendsto walk_markings walk_point)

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

/-- Change from the logarithmic marking to one of the two supplied
markings of this vertex, with the point identification made explicit. -/
def InitialMotions.vertexTurn (z : Vertex shape N) (u : shape.Q → ℂ)
    (hu : point u = z.y) (arc : Bool) : GL shape.Wire (ZMod N) :=
  between (s := shape) (ScalarSteps.marking N u) (hu.symm ▸ roots arc z)

private theorem turn_at_vertex {z : Vertex shape N} {u : shape.Q → ℂ}
    {f r : Endpoint N (point u)} (hz : (⟨point u, f, r⟩ : Vertex shape N) = z)
    (hu : point u = z.y) (arc : Bool) :
    between (s := shape) (ScalarSteps.marking N u)
      (roots arc (⟨point u, f, r⟩ : Vertex shape N)) =
      InitialMotions.vertexTurn z u hu arc := by
  subst z
  rfl

/-- At the identity the two turns agree if the generator is common.
The actual roots at the deep point can still differ. -/
theorem InitialMotions.walk_start_turn (ord : Fin n ≃ shape.Q)
    (X Y : Vertex shape N) (u v : shape.Q → ℂ) (hu : point u = X.y) (hv : point v = Y.y)
    (hζ : X.first.ζ = X.second.ζ) :
    let j := Fin.last (n + 1)
    let e := vertexTurn (walk ord X Y j) (walkLog ord u v j)
      (walk_point ord X Y u v hu hv j)
    e false = e true := by
  have he : walk ord X Y (Fin.last (n + 1)) = vertex X ∅ := by
    change walk ord X Y (Fin.last n).succ = _
    rw [walk, Fin.cons_succ, visited_last]
  have hr : (walk ord X Y (Fin.last (n + 1))).first =
      (walk ord X Y (Fin.last (n + 1))).second := by
    rw [he]
    exact begin_same X hζ
  simp [vertexTurn, Schedule.roots, hr]

/-- The pure steps visit every coordinate. Their return actions therefore
preserve addition for an arbitrary simultaneous translation of the roots. -/
theorem InitialMotions.translation_add {X : Type} [AddCommGroup X]
    (p : GL shape.Wire (ZMod N) →* Equiv.Perm X)
    (pure : ∀ i, ∀ e ∈ shape.returns 0 i (ZMod N), ∀ x y, p e (x + y) = p e x + p e y)
    (v : shape.Q → ZMod N) : ∀ x y, p (shape.trans v) (x + y) =
      p (shape.trans v) x + p (shape.trans v) y := by
  refine Pi.single_induction (fun v => ∀ x y, p (shape.trans v) (x + y) =
    p (shape.trans v) x + p (shape.trans v) y) v ?_ ?_ ?_
  · simp
  · intro f g hf hg x y
    rw [Shape.trans_add, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, hg, hf]
  · intro i m
    exact pure i _ (shape.trans_mem_returns 0 i m)

/-- The generator part of the change of marking, including the Tate factor. -/
def InitialMotions.generatorTurn (z : Vertex shape N) (u : shape.Q → ℂ)
    (hu : point u = z.y) (arc : Bool) : GL shape.Wire (ZMod N) :=
  normalized shape ((ScalarSteps.marking N u).ratio (hu.symm ▸ Schedule.roots arc z)) 0

/-- After testing the pure steps, additivity of a vertex change only depends
on its change of generator. The displacement estimate still uses the full turn. -/
theorem InitialMotions.vertexTurn_add_iff {X : Type} [AddCommGroup X]
    (p : GL shape.Wire (ZMod N) →* Equiv.Perm X)
    (pure : ∀ i, ∀ e ∈ shape.returns 0 i (ZMod N), ∀ x y, p e (x + y) = p e x + p e y)
    (z : Vertex shape N) (u : shape.Q → ℂ) (hu : point u = z.y) (arc : Bool) :
    let a := p (vertexTurn z u hu arc)
    let b := p (generatorTurn z u hu arc)
    (∀ x y, a (x + y) = a x + a y) ↔ ∀ x y, b (x + y) = b x + b y := by
  intro a b
  let v := (ScalarSteps.marking N u).offsets (hu.symm ▸ Schedule.roots arc z)
  have he : a = b * p (shape.trans v) := by
    unfold a b vertexTurn generatorTurn between normalized
    rw [← map_mul]
    simp [Shape.twist, v, mul_assoc]
  have ht := translation_add p pure v
  rw [he]
  simp only [Equiv.Perm.mul_apply, ht]
  constructor
  · intro h x y
    obtain ⟨x, rfl⟩ := (p (shape.trans v)).surjective x
    obtain ⟨y, rfl⟩ := (p (shape.trans v)).surjective y
    exact h x y
  · exact fun h x y => h _ _

/-- Use the two supplied daily logarithms and their two marked vertices
to obtain a paid schedule on the actual terminal pages. Only the two ramp
points require code and endpoint estimates. The prescribed walk supplies
the intermediate vertices, and the same play is used on both adjacent legs. -/
theorem Link.played_walk_at_targets (same : s.J' = s.J)
    (q : FlagReading pc read H K L θ β)
    (bounds : ScalarStepBounds shape C K D B (δ / ((n + 1 : ℕ) : ℝ)) ρ τ k H)
    (hd : 0 ≤ D) (hB : 0 ≤ B)
    (hw : Schanuel.width s.Y' ≤ D * Real.log k) (hL : L + s.J ≤ B)
    (hb : 0 ≤ β) (small : θ + (β + γ) < √2 * √(Real.log k) * (τ / 2))
    (order : H ^ K ≤ (N : ℝ))
    (ord : Fin n ≃ shape.Q) (axis : shape.Q) (ramp : shape.Code)
    (code : shape.CodeBounds ramp (H ^ C))
    {u₀ u₁ : shape.Q → ℂ} {v₀ v₁ : ℕ → shape.Q → ℂ}
    (hu : shape.AdmissibleEndpoint ramp H u₀) (hv : shape.AdmissibleEndpoint ramp H u₁)
    (drift₀ : Tendsto v₀ c.pod.W.thermalScale.U (𝓝 u₀))
    (drift₁ : Tendsto v₁ c.pod.W.thermalScale.U (𝓝 u₁))
    (fixed : ∀ᶠ j in c.pod.W.thermalScale.U, EqOutside axis (v₀ j) (v₁ j))
    (add : ∀ l : Fin (n + 1), ∀ e ∈ shape.returns
      (Fin.cons (α := fun _ => shape.Code) ramp (fun _ => 0) l)
      (Fin.cons (α := fun _ => shape.Q) axis ord l) (ZMod N),
      ∀ a b, pc e (a + b) = pc e a + pc e b)
    (x : Fin (n + 2) → c.fuel.A s.Y') (cap : ∀ a, Arena.Caps 0 L (x a))
    (outer : ∀ a, Arena.Caps 0 ScaleCap.width (x (Link.pathEnd n a)))
    (near : ∀ l a T, shape.GradedGLBounds H K T →
      shape.Close H T (shape.flag (Fin.cons (α := fun _ => shape.Code) ramp (fun _ => 0) l)
        (walkLog ord u₀ u₁ (stepVertex l a))) →
      dist (read T) (x (stepVertex l a)) ≤ γ)
    (orders : SharedOrders k P)
    (μ : AbsoluteValue ℂ ℝ) (hμ : ∀ z, μ z = ‖z‖) :
    let w := Fin.cons (α := fun _ => shape.Code) ramp (fun _ : Fin n => 0)
    let i := Fin.cons (α := fun _ => shape.Q) axis ord
    ∀ᶠ b : (R₀).Cast in I.season.L, ∀ m, b.n = m + 3 →
      ∀ {price : ∀ j, ThermalPrice.Thermal (c.pod.W.t j)},
      (∀ᶠ j in c.pod.W.U, c.pod.W.price j = price j) →
      GHZ.System (modify c.pod.W price) →
      ∀ X Y : ℕ → Vertex shape N,
      ∀ (hX : ∀ j, point (v₀ j) = (X j).y) (hY : ∀ j, point (v₁ j) = (Y j).y),
      let W := fun j => walk ord (X j) (Y j)
      let Y₀ := (c.fuel.page b.n s.Y').post
      let U := ((R₀).table b.n (s.Y' × s.d'.W) s.d'.pile).post
      let V := (transportModes c orders m 0).post
      let base := basePt (transportModes c orders m n).post
      let action := pageAction c.fuel b.n pc
      let perm := fun arc a j => pc (InitialMotions.vertexTurn (W j (Link.pathEnd n a))
        (walkLog ord (v₀ j) (v₁ j) (Link.pathEnd n a))
        (walk_point ord (X j) (Y j) (v₀ j) (v₁ j) (hX j) (hY j) _) arc)
      let gen := fun arc a j => pc (InitialMotions.generatorTurn (W j (Link.pathEnd n a))
        (walkLog ord (v₀ j) (v₁ j) (Link.pathEnd n a))
        (walk_point ord (X j) (Y j) (v₀ j) (v₁ j) (hX j) (hY j) _) arc)
      ∃ raw : Bool → Fin (n + 1) → (V ◇ U ⇝ V ◇ U),
        (∀ arc t, ArchDecay.Within (W := c.pod.W) (raw arc t)
          (δ / ((n + 1 : ℕ) : ℝ) * signal k m)) ∧
        (∀ arc, let G := gate c orders m U (raw arc) id
          ArchDecay.Within (W := c.pod.W) G (δ * signal k m) ∧
          ((∀ᶠ j in c.pod.W.thermalScale.U,
              ∀ a u t, gen arc a j (u + t) = gen arc a j u + gen arc a j t) →
            (∀ᶠ j in c.pod.W.thermalScale.U,
              (dist s.y' (run (perm arc false j) (x (Link.pathEnd n false))) +
                dist (run (perm arc true j) (x (Link.pathEnd n true))) l.v) /
                  (ScaleCap.width * √(Real.log k)) < 7 * ε / 128 - δ) →
            dist (run G (base ⊠ ((R₀).target s.d' s.J' b s.y').cell))
              (base ⊠ ((R₀).target s.d' s.J b l.v).cell) ≤ 7 * ε / 128 * signal k m)) ∧
        ∀ᶠ j in c.pod.W.thermalScale.U,
          ∃ h : ∀ t : Fin (n + 1), Admissible μ
              (W j t.succ) (W j t.castSucc) (i t) (w t),
          let pair := ofSteps (Calendar.width orders m j) (W j) i w h id
          let zip := rowZip (pageLen c.fuel.B b.n) s.Y' s.d'.W j
          ∀ p : GL shape.Wire (ZMod N) →* Equiv.Perm (U j),
            (∀ g (x : Y₀ j) z t, p g (zip (x, z), t) = (zip (action j g x, z), t)) →
            ∀ arc, Marked c orders m j U p (raw arc) arc pair.2 := by
  intro w i
  have hH : 0 ≤ H := le_trans (by norm_num) bounds.large
  have pure : ∀ i, ∀ e ∈ shape.returns 0 i (ZMod N),
      ∀ a b, pc e (a + b) = pc e a + pc e b := by
    intro i
    obtain ⟨j, rfl⟩ := ord.surjective i
    simpa only [Fin.cons_succ] using add j.succ
  have ends := walk_ends ord hH code hu hv
  have limits := walk_limits ord drift₀ drift₁ fixed
  let v (a : Fin (n + 2)) (j : ℕ) := walkLog ord (v₀ j) (v₁ j) a
  have path := l.played_path_at_targets (δ := δ) same q bounds hd hB hw hL hb small order w i
    (fun t => (ends t).1) (u := walkLog ord u₀ u₁) (v := v) (fun t => (ends t).2)
    (fun t => (limits t).1 false true) (walk_tendsto ord drift₀ drift₁)
    (fun t => (limits t).2.2 false true) add x cap outer near _
    (fun a => I.season.plays_act (thaw I.G s.J (x a))) orders μ hμ
  filter_upwards [path] with b hp m hm price eq sys X Y hX hY
  obtain ⟨f, r, hwalk⟩ := walk_markings ord X Y v₀ v₁ hX hY
  obtain ⟨raw, rate, cost, marked⟩ := hp m hm eq sys f r
  intro W Y₀ U V base action perm gen
  refine ⟨raw, rate, ?_, ?_⟩
  · have he (arc a j) : pc (between (s := shape) (ScalarSteps.marking N (v (Link.pathEnd n a) j))
        (roots arc (vertex v f r j (Link.pathEnd n a)))) = perm arc a j :=
      congrArg pc (turn_at_vertex (congrFun (hwalk j) (Link.pathEnd n a))
        (walk_point ord (X j) (Y j) (v₀ j) (v₁ j) (hX j) (hY j) _) arc)
    intro arc G
    have hc := cost arc
    simp only [he] at hc
    refine ⟨hc.1, fun hgen room => hc.2 ?_ room⟩
    filter_upwards [hgen] with j hj a
    exact (InitialMotions.vertexTurn_add_iff pc pure (W j (Link.pathEnd n a))
      _ (walk_point ord (X j) (Y j) (v₀ j) (v₁ j) (hX j) (hY j) _) arc).mpr (hj a)
  · filter_upwards [marked] with j hj
    have e : vertex v f r j = W j := hwalk j
    rw [← e]
    exact hj

end
end SectionConjecture.LogBound
