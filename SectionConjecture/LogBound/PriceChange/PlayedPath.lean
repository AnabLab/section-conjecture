import SectionConjecture.LogBound.PriceChange.GateWithin
import SectionConjecture.LogBound.PriceChange.MarkedSchedule
import SectionConjecture.LogBound.PriceChange.PlayedScalar
import SectionConjecture.LogBound.PriceChange.TerminalDistance

/-!
# The scalar gates along a finite list of played representatives

Trcal 449–495 and pojunction 146–201. Fix the plays at all the vertices
before selecting the cast. Use the same intermediate representative and its
markings in adjacent steps. Each gate pays the step error and both norm
bounds in source signal units, at the common Taylor order.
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

open TerminalBudget TerminalBudget.Schedule

/-- Vertices of a step in the order of application, with the target numbered first. -/
abbrev stepVertex {n : ℕ} (l : Fin (n + 1)) (side : Bool) : Fin (n + 2) :=
  if side then l.castSucc else l.succ

private theorem step_agree {n : ℕ} {Q : Type} {q : Q} {u : Fin (n + 2) → Q → ℂ}
    {l : Fin (n + 1)} (h : EqOutside q (u l.succ) (u l.castSucc)) (a b : Bool) :
    EqOutside q (u (stepVertex l a)) (u (stepVertex l b)) := by
  cases a <;> cases b
  · exact EqOutside.rfl _ _
  · exact h
  · exact fun j hj => (h j hj).symm
  · exact EqOutside.rfl _ _

/-- The two orientations of a step agree off the chosen coordinate
exactly when the source and target do. -/
theorem step_agree_iff {n : ℕ} {Q : Type} {q : Q} {u : Fin (n + 2) → Q → ℂ} {l : Fin (n + 1)} :
    (∀ a b, EqOutside q (u (stepVertex l a)) (u (stepVertex l b))) ↔
      EqOutside q (u l.succ) (u l.castSucc) :=
  ⟨fun h => h false true, step_agree⟩

variable [OriginalSpaceLaws] [Digit]
  {k : ℝ} (g : GateScale k) [g.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws g.fuel.C)]
  {A : Arena} [A.Fold] {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]
  {s : Shape} {N : ℕ} [NeZero N] {n : ℕ}
  {pc : GL s.Wire (ZMod N) →* Equiv.Perm X} {read : GL s.Wire ℂ → A X}
  {D H J L M τ δ β α ρ ε : ℝ} {C K P : ℕ}


attribute [local instance] Run.fin Run.dec

/-- A single replica pays for both products of the ordered path. It must
work for every price and every pair of markings at each vertex. -/
def ScalarPathPayment (ε : ℝ) (w : Fin (n + 1) → s.Code) (i : Fin (n + 1) → s.Q)
    (pc : GL s.Wire (ZMod N) →* Equiv.Perm X) (v : Fin (n + 2) → ℕ → s.Q → ℂ)
    (orders : SharedOrders k P) (μ : AbsoluteValue ℂ ℝ) (t : ℕ)
    (y : Fin (n + 2) → Dome g.fuel.C g.fuel.Bin (g.fuel.page t X)) : Prop :=
  ∀ m, t = m + 3 →
    ∀ {price : ∀ j, ThermalPrice.Thermal (g.pod.W.t j)},
    (∀ᶠ j in g.pod.W.U, g.pod.W.price j = price j) →
    GHZ.System (modify g.pod.W price) →
    ∀ b r : ∀ a j, Endpoint N (point (v a j)),
    let act := pageAction g.fuel t pc
    let Y := (g.fuel.page t X).post
    let V := (transportModes g orders m 0).post
    let z := fun arc a =>
      run (R := ThermalReg g.pod.W.thermalScale)
        (turn act (v a) (fun j => roots arc (vertex v b r j a))) (y a).val.cell
    ∃ raw : Bool → Fin (n + 1) → (V ◇ Y ⇝ V ◇ Y),
      (∀ arc l, dist (run (raw arc l) (basePt V ⊠ z arc l.succ))
        (basePt V ⊠ z arc l.castSucc) ≤ ε / ((n + 1 : ℕ) : ℝ) * signal k m ∧
        ArchDecay.Within (W := g.pod.W) (raw arc l) (ε / ((n + 1 : ℕ) : ℝ) * signal k m)) ∧
      (∀ arc, let G := gate g orders m Y (raw arc) id
        let base := basePt (transportModes g orders m n).post
        dist (run G (base ⊠ z arc (Fin.last (n + 1)))) (base ⊠ z arc 0) ≤ ε * signal k m ∧
        ArchDecay.Within (W := g.pod.W) G (ε * signal k m)) ∧
      ∀ᶠ j in g.pod.W.thermalScale.U,
        ∃ h : ∀ l : Fin (n + 1), Admissible μ
            (vertex v b r j l.succ) (vertex v b r j l.castSucc) (i l) (w l),
        let pair := ofSteps (Calendar.width orders m j) (vertex v b r j) i w h id
        let e := labels g orders m j (act j) pair.2
        ∀ arc, Marked g orders m j Y (act j) (raw arc) arc pair.2 ∧
          (gate g orders m Y (raw arc) id).mat j = Matrix.reindex e e
            (if arc then (pair.1.products (act j)).arc.val
             else (pair.1.products (act j)).common.val)

omit [Fact (FlagTests.FlagTemplateLaws g.fuel.C)] [AddCommGroup X] in
/-- Compose the single-step payments on the same representatives. The
given markings at an intermediate vertex serve both of its incident steps. -/
theorem scalar_path_of_payments (ε : ℝ) (w : Fin (n + 1) → s.Code) (i : Fin (n + 1) → s.Q)
    (pc : GL s.Wire (ZMod N) →* Equiv.Perm X) (v : Fin (n + 2) → ℕ → s.Q → ℂ)
    (orders : SharedOrders k P) (μ : AbsoluteValue ℂ ℝ) (t : ℕ)
    (y : Fin (n + 2) → Dome g.fuel.C g.fuel.Bin (g.fuel.page t X))
    (steps : ∀ l, ScalarPayment g (ε / ((n + 1 : ℕ) : ℝ)) (w l) (i l) pc
      (v ∘ stepVertex l) orders μ t (y ∘ stepVertex l)) :
    ScalarPathPayment g ε w i pc v orders μ t y := by
  intro m hm price h U b r
  have raw (arc : Bool) (l : Fin (n + 1)) := steps l m hm h U
    (fun a j => roots arc (vertex v b r j (stepVertex l a)))
  choose e he using raw
  intro act Y V z
  refine ⟨e, fun a l => (he a l).2, ?_, ?_⟩
  · intro arc G base
    let fee := fun _ : Fin (n + 1) => ε / ((n + 1 : ℕ) : ℝ) * signal k m
    have sum : (∑ l, fee l) = ε * signal k m := by
      have pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      unfold fee
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_div_cancel₀ _ pos.ne']
    rw [← sum]
    exact ⟨gate_dist g orders m _ (e arc) id (z arc) fee (fun l => (he arc l).2.1),
      gate_within g orders m _ (e arc) id fee (fun l => (he arc l).2.2)⟩
  · filter_upwards [eventually_all.mpr fun arc => eventually_ordered i w id g orders m Y
      act (e arc) arc v b r (fun l => (he arc l).1)] with j hj
    obtain ⟨hadm, _⟩ := hj false
    refine ⟨hadm, ?_⟩
    intro pair labels arc
    obtain ⟨_, hArc⟩ := hj arc
    exact hArc

/-- Keep the same plays at consecutive steps. Choose both systems of markings
after the cast. Splitting the tolerance equally among the steps gives the
full path estimate in trcal 449–495, with a single ordered path witnessing
both products on every retained day. -/
theorem played_scalar_path (q : FlagReading pc read H K L δ β)
    (bounds : ScalarStepBounds s C K D M (ε / ((n + 1 : ℕ) : ℝ)) ρ τ k H)
    (p : g.fuel.SynchronizedShift A) (hd : 0 ≤ D) (hM : 0 ≤ M)
    (hw : Schanuel.width X ≤ D * Real.log k) (hJ : 0 ≤ J) (hL : L + J ≤ M)
    (hb : 0 ≤ β)
    (small : δ + (β + α) < √2 * √(Real.log k) * (τ / 2))
    (order : H ^ K ≤ (N : ℝ))
    (w : Fin (n + 1) → s.Code) (i : Fin (n + 1) → s.Q)
    (code : ∀ l, s.CodeBounds (w l) (H ^ C))
    {u : Fin (n + 2) → s.Q → ℂ} {v : Fin (n + 2) → ℕ → s.Q → ℂ}
    (ends : ∀ l a, s.AdmissibleEndpoint (w l) H (u (stepVertex l a)))
    (off : ∀ l, EqOutside (i l) (u l.succ) (u l.castSucc))
    (drift : ∀ a, Tendsto (v a) g.pod.W.thermalScale.U (𝓝 (u a)))
    (fixed : ∀ l, ∀ᶠ j in g.pod.W.thermalScale.U,
      EqOutside (i l) (v l.succ j) (v l.castSucc j))
    (add : ∀ l, ∀ e ∈ s.returns (w l) (i l) (ZMod N), ∀ x y, pc e (x + y) = pc e x + pc e y)
    (x : Fin (n + 2) → A X) (cap : ∀ a, Arena.Caps 0 L (x a))
    (near : ∀ l a Z, s.GradedGLBounds H K Z → s.Close H Z (s.flag (w l) (u (stepVertex l a))) →
      dist (read Z) (x (stepVertex l a)) ≤ α)
    (y : Fin (n + 2) → ∀ c : Visor.Window p, Dome g.fuel.C g.fuel.Bin (g.fuel.page c.n X))
    (hy : ∀ a, p.season.Plays (thaw p.G J (x a)) (y a))
    (orders : SharedOrders k P)
    (μ : AbsoluteValue ℂ ℝ) (hμ : ∀ z, μ z = ‖z‖) :
    ∀ᶠ c : Visor.Window p in p.season.L, ∀ m, c.n = m + 3 →
      ∀ {price : ∀ j, ThermalPrice.Thermal (g.pod.W.t j)},
      (∀ᶠ j in g.pod.W.U, g.pod.W.price j = price j) →
      GHZ.System (modify g.pod.W price) →
      ∀ b r : ∀ a j, Endpoint N (point (v a j)),
      let act := pageAction g.fuel c.n pc
      let Y := (g.fuel.page c.n X).post
      let V := (transportModes g orders m 0).post
      let z := fun arc a =>
        run (R := ThermalReg g.pod.W.thermalScale)
          (turn act (v a) (fun j => roots arc (vertex v b r j a))) (y a c).val.cell
      ∃ raw : Bool → Fin (n + 1) → (V ◇ Y ⇝ V ◇ Y),
        (∀ arc l, dist (run (raw arc l) (basePt V ⊠ z arc l.succ))
          (basePt V ⊠ z arc l.castSucc) ≤ ε / ((n + 1 : ℕ) : ℝ) * signal k m ∧
          ArchDecay.Within (W := g.pod.W) (raw arc l) (ε / ((n + 1 : ℕ) : ℝ) * signal k m)) ∧
        (∀ arc, let G := gate g orders m Y (raw arc) id
          let base := basePt (transportModes g orders m n).post
          dist (run G (base ⊠ z arc (Fin.last (n + 1)))) (base ⊠ z arc 0) ≤ ε * signal k m ∧
          ArchDecay.Within (W := g.pod.W) G (ε * signal k m)) ∧
        ∀ᶠ j in g.pod.W.thermalScale.U,
          ∃ h : ∀ l : Fin (n + 1), Admissible μ
              (vertex v b r j l.succ) (vertex v b r j l.castSucc) (i l) (w l),
          let pair := ofSteps (Calendar.width orders m j) (vertex v b r j) i w h id
          let e := labels g orders m j (act j) pair.2
          ∀ arc, Marked g orders m j Y (act j) (raw arc) arc pair.2 ∧
            (gate g orders m Y (raw arc) id).mat j = Matrix.reindex e e
              (if arc then (pair.1.products (act j)).arc.val
               else (pair.1.products (act j)).common.val) := by
  have step (l : Fin (n + 1)) := played_scalar_step g (i := i l) q bounds p hd hM hw hJ hL
    hb small order (code l) (u := u ∘ stepVertex l) (v := v ∘ stepVertex l)
    (ends l) (step_agree (off l)) (fun a => drift (stepVertex l a))
    (fun a b => (fixed l).mono fun j hj => step_agree (u := fun t => v t j) hj a b)
    (add l) (x ∘ stepVertex l) (fun a => cap _) (near l)
    (y ∘ stepVertex l) (fun a => hy _) orders μ hμ
  filter_upwards [eventually_all.mpr step] with c hc
  exact scalar_path_of_payments g ε w i pc v orders μ c.n (fun a => y a c) hc

end
end SectionConjecture.LogBound.PriceChange
