import SectionConjecture.LogBound.TorusExpansion.GraphSamples

/-!
# The arc input for the paired locations

Trperiod 946–969 and pocode 74–83. The same sampled displacement
and shifted logarithm work for each lift, independently of the periods
and of the logarithm chosen at the ordinary point.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSamples.Reserved

/-- The endpoint, Lie values and logarithm jets at one nonzero
sample time, before the choice of a representative of the fibre. -/
structure Sample {h : ℕ} {V : Type} (slots : (Fin h ⊕ Fin h) ↪ V) where
  time : ℂ
  ne_zero : time ≠ 0
  point : V → ℂ
  delta : V → PowerSeries ℂ
  delta_zero : ∀ i, PowerSeries.constantCoeff (delta i) = 0
  log : Fin h → MvPowerSeries (Fin h) ℂ
  log_zero : ∀ j, MvPowerSeries.constantCoeff (log j) = 0
  graph : ∀ j, MvPowerSeries.subst (fun i => delta (slots (.inl i))) (log j) =
    delta (slots (.inr j))

end SectionConjecture.LogBound.TorusSamples.Reserved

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

/-- Form the sample before choosing the path markings, keeping the
sample time and the exact value subtracted from every Lie logarithm. -/
theorem ArcSource.LogOn.branch_samples (hlog : S.LogOn V z tor lie log)
    (hA : S.Matches A) (c : ℕ) (recenter : Recenters)
    {ε : ℝ} (hε : 0 < ε)
    (hconv : ∀ (ψ : k →+* ℂ) j, w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (log j))) :
    ∃ r : ℝ, 0 < r ∧ r < complexRadius Q A c ∧
      ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ) (t : Unit → ℂ), t () ≠ 0 → ‖t ()‖ < r →
      let α := ψ.comp Q.ground.F.val.toRingHom
      let slots := Reserved.select tor (lie.trans (Function.Embedding.inr (α := σ)))
      let δ := displacement α (Y.arc n)
      ∃ b : Reserved.Sample slots,
        b.time = t () ∧ b.point = arcPoint α (Y.arc n) + value δ t ∧
        b.delta = shift δ t ∧ b.log = shiftedLog δ slots (fun j => MvPowerSeries.map ψ (log j)) t ∧
        ∀ j, b.point (slots (.inr j)) - 1 = value δ t (slots (.inr j)) := by
  obtain ⟨r, hr, hr', h⟩ := hlog.samples hA c recenter hε hconv
  refine ⟨r, hr, hr', ?_⟩
  intro s d Y ψ n t ht hlt α slots δ
  obtain ⟨hz, hp, hg, he⟩ := h Y ψ n t hlt
  exact ⟨⟨t (), ht, arcPoint α (Y.arc n) + value δ t, shift δ t, hz, _, hg, he⟩, rfl, rfl, rfl, rfl, hp⟩

end
end SectionConjecture.LogBound.TorusExpansion
