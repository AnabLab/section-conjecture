import SectionConjecture.LogBound.TorusSamples.ArcInput
import SectionConjecture.LogBound.MovingGates.ScaledValues

/-!
# Parameters of a single inverse chart on the whole tower

Trperiod 779–855. The parameters are differences from the
origin in designated group slots. One neighbourhood suffices
for all levels and for every choice of those slots.
-/

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds MovingGates.Radial

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {K : IntermediateField ℚ k}
  {V : FI} {I : Finset (PadicAlgCl p)} {R : ℕ} (Q : ArcInput V K I R)
  {s : l.Multiple} {J : Type}

/-- The genuine coordinates before scaling, in the selected completion. -/
def differenceAt (d : LocalData W z I s) (n : ℕ) (ν : J → σ) (j : J) : ℂ_[p] :=
  algebraMap (PadicAlgCl p) ℂ_[p] ((d.root n).val (u (ν j)) - l.T.atZero (PadicAlgCl p) (u (ν j)))

namespace ArcInput

/-- The targets are the scaled genuine parameters, independently
of which translation record will be used. -/
def Targets (d : LocalData W z I s) (n : ℕ) (ν : J → σ) (c m : ℕ)
    (Y : J → Ground.Small Q.ground.φ (localPlace Q.ground.ξ) Q.rule.t (2 * R - 1)) : Prop :=
  ∀ j, (Y j).val.val = differenceAt d n ν j / (↑(m * p ^ (c + 1) : ℕ) : ℂ_[p])

theorem parameters (W : Patch T (PadicAlgCl p)) (z : ρ → l.T.R)
    (hu : ∀ i, u i ∈ W.ball.s)
    (hI : ∀ i, l.T.atZero (PadicAlgCl p) (u i) ∈ field ℚ_[p] I)
    (c : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z I s, ∀ n,
      ∀ {J : Type} (ν : J → σ), ∃ Y, Q.Targets d n ν c m Y := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨H, hH, h⟩ := local_parameters W z hu hI Q.ground Q.rule
    (show 0 < m * p ^ (c + 1) by positivity)
  refine ⟨H, hH, fun s hs d n J ν => ?_⟩
  obtain ⟨Y, hY⟩ := h s hs d n
  refine ⟨Y ∘ ν, fun j => ?_⟩
  rw [Function.comp_apply, hY, map_div₀, map_natCast, differenceAt]

end ArcInput
end
end SectionConjecture.LogBound.TorusSamples
