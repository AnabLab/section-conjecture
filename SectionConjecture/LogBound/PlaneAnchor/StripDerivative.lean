import SectionConjecture.LogBound.PlaneAnchor.StripRay

/-!
# Differentiating the period on the actual sheet
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink
open Matrix Filter Topology Set
open scoped Matrix.Norms.Elementwise

variable {J : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {V : Panel 2 J n} {X : Type*} [TopologicalSpace X] {x : X} {w : X → ℂ}
    (S : MarkedStrip V x w)

local notation "φ" => algebraMap ℚ ℂ

/-- A pointwise sheet with a continuous lifted plot at the same locations.
The comparison is applied to the given smooth connection. -/
def SheetLaw (V : Panel 2 J n) : Prop :=
  ∀ (p : Plot J) (s : ℂ → J.Mark) (P : ℂ → Matrix n n ℂ),
    (∀ᶠ z in 𝓝 (0 : ℂ), J.loc (s z) = J.loc (p.pt z) ∧ (V.P (s z)).val = P z ∧
      ContinuousAt P z ∧ ContinuousAt (fun u => (V.P (p.pt u)).val) z) →
    ∀ i j, HasDerivAt (fun z => P z i j) ((P 0 * V.conn.map p.hit) i j) 0

/-- A plot through the given mark that is continuous on a neighbourhood. -/
def PlotLaw (J : Hall) : Prop :=
  ∀ (u : ℂ → J.Pt) (s : J.Mark), J.loc s = u 0 →
    (∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt u z) →
    (∀ a : J.A, AnalyticAt ℂ (fun z => u z a) 0) →
    ∃ p : Plot J, p.pt 0 = s ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), J.loc (p.pt z) = u z ∧ ContinuousAt p.pt z

/-- The actual motion of the open point, its chosen sheet and the
value of the smooth connection in this direction. -/
structure Motion (y : ℂ → X) (z : ℂ → ℂ) (G : Matrix n n ℂ) where
  u : ℂ → J.Pt
  analytic : ∀ a : J.A, AnalyticAt ℂ (fun t => u t a) 0
  cont : ∀ᶠ t in 𝓝 (0 : ℂ), ContinuousAt u t
  chart : ∀ᶠ t in 𝓝 (0 : ℂ), ContinuousAt y t ∧ ContinuousAt z t ∧
    Puiseux.q (z t) = w (y t) ∧ J.loc (S.mark (y t) (z t)) = u t
  hit : ∀ p : Plot J, (∀ᶠ t in 𝓝 (0 : ℂ), J.loc (p.pt t) = u t) → V.conn.map p.hit = G

variable {S} {y : ℂ → X} {z : ℂ → ℂ} {G : Matrix n n ℂ}

/-- The left marking changes disappear from the differential equation.
Only the input plot needs a continuous lift. -/
theorem Motion.derivative (D : S.Motion y z G) (lift : PlotLaw J) (sheet : SheetLaw V)
    (hc : Continuous V.P) (inside : y 0 ∈ S.domain) :
    ∀ i j, HasDerivAt (fun t => ((1 + z t • S.N.map φ) * S.U (y t)) i j)
      (((1 + z 0 • S.N.map φ) * S.U (y 0) * G) i j) 0 := by
  have h := D.chart.self_of_nhds
  obtain ⟨p, -, hp⟩ := lift D.u _ h.2.2.2 D.cont D.analytic
  rw [← D.hit p (hp.mono fun _ ht => ht.1)]
  apply sheet p (fun t => S.mark (y t) (z t)) (fun t => (1 + z t • S.N.map φ) * S.U (y t))
  filter_upwards [D.chart, hp, h.1.eventually (isOpen_interior.mem_nhds inside)] with t ht hv hd
  have hs := interior_subset hd
  refine ⟨ht.2.2.2.trans hv.1.symm, hs.2 _ ht.2.2.1, ?_, ?_⟩
  · exact (continuousAt_const.add (ht.2.1.smul continuousAt_const)).mul (hs.1.comp ht.1)
  · exact (Units.continuous_val.comp hc).continuousAt.comp hv.2

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
