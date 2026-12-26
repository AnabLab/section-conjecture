import SectionConjecture.LogBound.TorusExpansion.OnTower
import SectionConjecture.LogBound.TorusSamples.ChartTape

/-!
# Interpolation at the genuine local divisions

Trperiod 815–855. Choose the chart and the digit rule over the same
field. After the last prime power scaling, one restriction on the
original multiple works for the whole tower, with the prescribed
constant jets of order two times the row order minus one.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open InverseChart FormalExtension Vertical.Family

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k} (D : FixedField K I)

open OAI.NumberTheory.Transcendence.Groups
attribute [local instance] FixedField.number

variable [Finite σ] [Finite ρ] [Finite τ] {R c a : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {b : Parameters l.T.origin u}
  (A : OnTower Q.ground hv hw z b a)

/-- A simultaneous choice of digit targets for all levels of one centre.
It depends only on the local division and the fixed chart. -/
structure Interpolation (c : ℕ) {s : l.Multiple} (d : LocalData W z I s) where
  mem : s.tuple ∈ A.domain
  targets : ℕ → b.J → Ground.Small Q.ground.φ (localPlace Q.ground.ξ) Q.rule.t (2 * R - 1)
  correct : ∀ n, Q.Targets d n b.index c a (targets n)

theorem interpolation (hs : ∀ i, u i ∈ W.ball.s)
    (hI : ∀ i, l.T.atZero (PadicAlgCl p) (u i) ∈ field ℚ_[p] I)
    (c : ℕ) (ha : 0 < a) :
    ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z I s,
      Nonempty (Interpolation A c d) := by
  obtain ⟨H, hH, h⟩ := Q.parameters W z hs hI c ha
  refine ⟨A.domain ∩ H, inter_mem A.near hH, fun s ht d => ?_⟩
  choose Y hY using fun n => h s ht.2 d n b.index
  exact ⟨ht.1, Y, hY⟩

namespace Interpolation

variable {A} {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)

/-- The series used for both the physical tape and the deep corrections. -/
def arc (n : ℕ) : Slots σ ρ P.a ⊕ τ → PowerSeries Q.ground.F :=
  Q.rule.arc (RationalRows.weight Complexity.lie) c A.expansion.chart (Y.targets n)

theorem values (n : ℕ) :
    Q.rule.Values (RationalRows.weight Complexity.lie) c A.expansion.chart (Y.targets n)
      (completion k p ∘ input hv hw d n) := by
  have hψ : (localPlace Q.ground.ξ).cHom.comp Q.ground.φ =
      (algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom :=
    congrArg (algebraMap (PadicAlgCl p) ℂ_[p]).comp Q.ground.agrees
  exact A.expansion.scaled_values Q.rule c a (Y.targets n) (differenceAt d n b.index)
    (Y.correct n) (by rw [hψ]; exact A.values s Y.mem d n)

theorem jet (n : ℕ) (i : Slots σ ρ P.a ⊕ τ) :
    Jet.Constant (Q.ground.φ Q.rule.t) (localPlace Q.ground.ξ).cHom (2 * R - 1)
      (PowerSeries.map Q.ground.φ (Y.arc n i)) (completion k p (input hv hw d n i)) :=
  Q.rule.arc_jet _ _ _ _ (Y.values n) i

end Interpolation

end
end SectionConjecture.LogBound.TorusExpansion
