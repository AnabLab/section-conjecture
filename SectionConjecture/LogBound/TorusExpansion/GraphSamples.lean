import SectionConjecture.LogBound.TorusExpansion.ArcConvergence
import SectionConjecture.LogBound.TorusExpansion.ArcSources
import SectionConjecture.LogBound.TorusExpansion.ComplexGraph
import SectionConjecture.LogBound.TorusSamples.ReservedGeometry

/-!
# A common disc for the actual logarithm graph

Pocode 74–83 and trperiod 950–969. The sample times are chosen
after the identity of formal logarithms. A common radius for the
logarithm gives one time disc for the entire fixed tower.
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

/-- All level choices, complex places and time samples use the
same disc. The point and displacement are read directly from the
interpolated series on the reserved register. -/
theorem ArcSource.LogOn.samples (hlog : S.LogOn V z tor lie log)
    (hA : S.Matches A) (c : ℕ) (recenter : Recenters)
    {ε : ℝ} (hε : 0 < ε)
    (hconv : ∀ (ψ : k →+* ℂ) j, w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (log j))) :
    ∃ r : ℝ, 0 < r ∧ r < complexRadius Q A c ∧
      ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ) (t : Unit → ℂ), ‖t ()‖ < r →
      let α := ψ.comp Q.ground.F.val.toRingHom
      let slots := Reserved.select tor (lie.trans (Function.Embedding.inr (α := σ)))
      let δ := displacement α (Y.arc n)
      let point := arcPoint α (Y.arc n) + value δ t
      let g := shiftedLog δ slots (fun j => MvPowerSeries.map ψ (log j)) t
      (∀ i, constantCoeff (shift δ t i) = 0) ∧
        (∀ j, point (slots (.inr j)) - 1 = value δ t (slots (.inr j))) ∧
        (∀ j, constantCoeff (g j) = 0) ∧
        ∀ j, subst (fun i => shift δ t (slots (.inl i))) (g j) = shift δ t (slots (.inr j)) := by
  obtain ⟨r, hr, hr', hu⟩ := small_image Q A c hε
  refine ⟨r, hr, hr', ?_⟩
  intro s d Y ψ n t ht α slots δ point g
  have ht' : t ∈ w∞.disc (fun _ => r) := by
    intro i
    change ‖t i‖ < r
    exact ht
  have hδ (i) : w∞.Converges (fun _ : Unit => r) (δ i) :=
    (Y.displacement_coeffBound α n i).converges.restrict (fun _ => hr'.le)
  have hm : ∀ x ∈ w∞.disc (fun _ => r),
      (fun i => value δ x (slots (.inl i))) ∈ w∞.disc (fun _ => ε) :=
    fun x hx i => (hu Y α n (slots (.inl i)) x hx).2.2
  obtain ⟨hone, he⟩ := hlog hA Y ψ n
  have h := sample δ slots (fun j => MvPowerSeries.map ψ (log j)) t recenter
    (timeDisc_open r) hδ (displacement_zero _ _) (hconv ψ) hm he ht'
  refine ⟨h.1, ?_, h.2⟩
  intro j
  change arcPoint α (Y.arc n) (.inl (.inr (lie j))) + _ - 1 = _
  rw [show arcPoint α (Y.arc n) (.inl (.inr (lie j))) = 1 from hone j, add_sub_cancel_left]

end
end SectionConjecture.LogBound.TorusExpansion
