import SectionConjecture.LogBound.PriceChange.ShutterPlays

/-!
# The scalar plays at two different locations

Trcal 449–475 and trwindow 316–352. The ordinary and arc locations
have a common split input, but their deep starts and their physical
endpoints can be different. The shared input uses one actual play
throughout, before the logarithmic drifts or the orders are chosen.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit CAT MovingFlags Growth
open PeriodBounds HodgeBounds HodgeBounds.DiagramBounds RecoveryOrders Matrix
open ShiftedLattice Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames
open ScalarSteps PriceBounds InitialMotions
open scoped Alphabet Topology

attribute [local instance] binaryDigit registerAlphabet

variable {s : Shape} {n : ℕ} {order : Fin n ≃ s.Q}
  [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
  {K S : LogScale B.U} {N R : ℕ} {η : ℝ} {F : Measurement B K S N R η}
  {E : ℕ} {ε M J : ℝ} {c : ι → Option Bool → s.Code}
  {j q : s.Q} {u : ι → Option Bool → s.Q → ℂ} {i : ι} {d : s.Q → ℂ}

/-- Retain the ordinary path at its own location alongside the short
and extended paths at the arc location. All three costs are available
on one replica with the same play at the common split origin. -/
theorem MeasuredRoute.paired_on_shift [OriginalSpaceLaws]
    (route : MeasuredRoute order F E ε M c j q u i d)
    {r : ι → s.Q → ℂ} {d₀ : s.Q → ℂ}
    (ordinary : MeasuredWalk order F E (ε / ((n + 3 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) M
      (fun a => c a none) (fun _ => j) r i d₀)
    (g : GateScale (K.height i)) [g.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws g.fuel.C)]
    [(binaryArena (B.arena i)).Fold] (p : g.fuel.SynchronizedShift (binaryArena (B.arena i)))
    (hJ : 0 ≤ J) (hM : 1 + J ≤ M) :
    let read := fun t => calendarFlag F E (fun a => c a t) (fun a => u a t) i
    let w := Fin.cons (α := fun _ => s.Code) (c i none) (fun _ : Fin n => 0)
    let axes := Fin.cons (α := fun _ => s.Q) j order
    let δ := ε / ((n + 3 : ℕ) : ℝ)
    ∃ x₀ : Fin (n + 2) → (B.arena i).S (ComplexDigits (screen K R i) s.Wire),
    ∃ x : Fin (n + 4) → (B.arena i).S (ComplexDigits (screen K R i) s.Wire),
      x₀ 0 = calendarFlag F E (fun a => c a none) r i ∧
      x₀ (Fin.last (n + 1)) = x (Fin.last (n + 3)) ∧
      x 0 = read (some true) ∧ x 1 = read (some false) ∧ x 2 = read none ∧
      x (Fin.last (n + 3)) = calendarFlag (s := s) F E 0 0 i ∧
      (∀ a, Arena.Caps (A := binaryArena (B.arena i)) 0 1 (x₀ a)) ∧
      (∀ a, Arena.Caps (A := binaryArena (B.arena i)) 0 1 (x a)) ∧
      ∃ y₀ : Fin (n + 2) → ∀ t : Visor.Window p, Dome g.fuel.C g.fuel.Bin
          (g.fuel.page t.n (ComplexDigits (screen K R i) s.Wire)),
      ∃ y : Fin (n + 4) → ∀ t : Visor.Window p, Dome g.fuel.C g.fuel.Bin
          (g.fuel.page t.n (ComplexDigits (screen K R i) s.Wire)),
        (∀ a, p.season.Plays (thaw p.G J (x₀ a)) (y₀ a)) ∧
        (∀ a, p.season.Plays (thaw p.G J (x a)) (y a)) ∧
        y₀ (Fin.last (n + 1)) = y (Fin.last (n + 3)) ∧
        ∀ (z₀ v₀ : ℕ → s.Q → ℂ) (z : ℕ → s.Q → ℂ) (v : ℕ → Option Bool → s.Q → ℂ),
        Tendsto z₀ g.pod.W.thermalScale.U (𝓝 d₀) →
        Tendsto v₀ g.pod.W.thermalScale.U (𝓝 (r i)) →
        (∀ᶠ a in g.pod.W.thermalScale.U, EqOutside j (z₀ a) (v₀ a)) →
        Tendsto z g.pod.W.thermalScale.U (𝓝 d) →
        (∀ t, Tendsto (fun a => v a t) g.pod.W.thermalScale.U (𝓝 (u i t))) →
        (∀ᶠ a in g.pod.W.thermalScale.U, EqOutside j (z a) (v a none) ∧
          EqOutside q (v a none) (v a (some false)) ∧
          EqOutside q (v a (some false)) (v a (some true))) →
        ∀ {P : ℕ} (orders : SharedOrders (K.height i) P) (μ : AbsoluteValue ℂ ℝ),
        (∀ z, μ z = ‖z‖) →
        ∀ᶠ t : Visor.Window p in p.season.L,
          ScalarPathPayment g (δ * ((n + 1 : ℕ) : ℝ)) w axes ComplexDigits.dual
            (fun l a => walkLog order (z₀ a) (v₀ a) l) orders μ t.n (fun l => y₀ l t) ∧
          ScalarPathPayment g (δ * ((n + 1 : ℕ) : ℝ)) w axes ComplexDigits.dual
            (fun l a => walkLog order (z a) (v a none) l) orders μ t.n
            (fun l => y l.succ.succ t) ∧
          ScalarPathPayment (n := n + 2) g ε
            (Fin.cons (c i (some true)) (Fin.cons (c i (some false)) w))
            (shutterAxes order j q) ComplexDigits.dual
            (fun l a => shutterLog order (z a) (v a) l) orders μ t.n (fun l => y l t) := by
  intro read w axes δ
  obtain ⟨x₀, end₀, start₀, cap₀, pay₀, _⟩ := ordinary
  obtain ⟨x, last, mid, first, start, cap, y, hy, pay⟩ := route.on_shift g p hJ hM
  have common : x₀ (Fin.last (n + 1)) = x (Fin.last (n + 3)) := start₀.trans start.symm
  let y₀ (a : Fin (n + 2)) := if a = Fin.last (n + 1) then y (Fin.last (n + 3))
    else fun t : Visor.Window p => t.act (thaw p.G J (x₀ a))
  have hy₀ (a) : p.season.Plays (thaw p.G J (x₀ a)) (y₀ a) := by
    by_cases h : a = Fin.last (n + 1)
    · subst a
      rw [common, show y₀ (Fin.last (n + 1)) = y (Fin.last (n + 3)) by simp [y₀]]
      exact hy _
    · simp only [y₀, ite_eq_right h]
      exact p.season.plays_act _
  refine ⟨x₀, x, end₀, common, last, mid, first, start, cap₀, cap, y₀, y,
    hy₀, hy, by simp [y₀], ?_⟩
  intro z₀ v₀ z v hz₀ hv₀ eq₀ hz hv fixed P orders μ hμ
  have one := pay₀ g p hJ hM (fun l a => walkLog order (z₀ a) (v₀ a) l)
    (walk_tendsto order hz₀ hv₀)
    (fun l => eq₀.mono fun a h => walk_fixed order (z₀ a) (v₀ a) j h l)
    y₀ hy₀ orders μ hμ
  exact one.and (pay z v hz hv fixed orders μ hμ)

end
end SectionConjecture.LogBound.PriceChange
