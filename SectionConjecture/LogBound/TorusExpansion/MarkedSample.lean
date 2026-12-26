import SectionConjecture.LogBound.TorusExpansion.ArcPosition
import SectionConjecture.LogBound.TorusExpansion.BranchSamples
import SectionConjecture.LogBound.TorusExpansion.SampleTime

/-!
# Read the analytic graph at the time of a physical mark

Pocode 74–83. The branch and the time disc are fixed before the level or
the mark. The complex root at the time slot is raised to its mesh order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.RankCircuits.EC MvPowerSeries ComplexGraph

local notation "w∞" => World.inf (RingEquiv.refl ℂ)
attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k}

variable [Finite σ] [Finite ρ] [Finite τ] {h R : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {S : ArcSource l u}
  {A : OnTower Q.ground hv hw z S.b (S.a ^ 2)}
  {tor : Fin h ↪ τ} {lie : Fin h ↪ ρ ⊕ Fin P.a}
  {log : Fin h → MvPowerSeries (Fin h) k}

open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

/-- Uniform in the entire complex root cover. The analytic centre uses
the full series, before truncation and deep perturbation. -/
theorem ArcSource.LogOn.marked_samples (hlog : S.LogOn V z tor lie log)
    (hA : S.Matches A) (c : ℕ) (recenter : Recenters)
    {ε : ℝ} (hε : 0 < ε)
    (hconv : ∀ (ψ : k →+* ℂ) j, w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (log j)))
    (D : Scales.Band) {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ κ : ℝ in atTop, ∀ {a s : ℝ}, D.admits a s →
      ∀ {J : Type} (e : J → ℕ+) (W₀ : J → ℝ) (ξ : J → Circle) (t : J),
      c₀ * κ ^ a ≤ W₀ t →
      ∀ {v : l.Multiple} {d : LocalData W z I v} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ),
      let τ₀ : Unit → ℂ := fun _ => tint e W₀ ξ t ^ (e t : ℕ)
      let α := ψ.comp Q.ground.F.val.toRingHom
      let slots := Reserved.select tor (lie.trans (Function.Embedding.inr (α := σ)))
      let δ := displacement α (Y.arc n)
      α Q.rule.t ≠ 0 ∧ ∃ b : Reserved.Sample slots,
        b.time = τ₀ () ∧ ‖b.time‖ < complexRadius Q A c ∧
        (∀ i, b.point i = w∞.sum (PowerSeries.map α (Y.arc n i)) τ₀) ∧
        b.delta = shift δ τ₀ ∧
        b.log = shiftedLog δ slots (fun j => MvPowerSeries.map ψ (log j)) τ₀ ∧
        ∀ j, b.point (slots (.inr j)) - 1 = value δ τ₀ (slots (.inr j)) := by
  obtain ⟨r, hr, hr', h⟩ := hlog.branch_samples hA c recenter hε hconv
  filter_upwards [eventually_tint_time D hc hr] with κ hk
  intro a s had J e W₀ ξ t ht v d Y ψ n τ₀ α slots δ
  obtain ⟨hne, hlt⟩ := hk had e W₀ ξ t ht
  obtain ⟨b, hb, hp, hd, hl, hv⟩ := h Y ψ n τ₀ hne hlt
  have hsmall : ‖τ₀ ()‖ < complexRadius Q A c := hlt.trans hr'
  refine ⟨Interpolation.common_time_ne (Q := Q) α, b, hb, hb.symm ▸ hsmall,
    fun i => ?_, hd, hl, hv⟩
  rw [hp]
  exact Y.graph_point α n i hsmall

end
end SectionConjecture.LogBound.TorusExpansion
