import SectionConjecture.LogBound.TorusExpansion.MarkedLegs
import SectionConjecture.LogBound.TorusExpansion.ClockedSamples

/-!
# One marked sample for the path and the two powered clocks

Choose the sample before the shutter extension. Its time and all points
already satisfy the installed bounds, with the original phases at every
compatible root level.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.RankCircuits.EC MvPowerSeries ComplexGraph

open OAI.NumberTheory.Transcendence
attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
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

set_option maxHeartbeats 400000 in
theorem ArcSource.LogOn.clocked_legs (hlog : S.LogOn V z tor lie log)
    (hA : S.Matches A) (norm : ∀ i, l.T.origin (u i) = 1)
    (gen : Algebra.adjoin k (Set.range u) = ⊤) (U₀ : V.Presentation u)
    (c : ℕ) (recenter : Recenters) {ε : ℝ} (hε : 0 < ε)
    (hconv : ∀ (ψ : k →+* ℂ) j, (World.inf (RingEquiv.refl ℂ)).Converges (fun _ => ε)
      (MvPowerSeries.map ψ (log j)))
    (Z : Finset (Localization.Away V.den)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (D : Scales.Band) {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ κ : ℝ in atTop, ∀ {a s : ℝ}, D.admits a s →
      ∀ {J : Type} (e : J → ℕ+) (W₀ : J → ℝ) (ξ : J → Circle) (t : J),
      W₀ t = c₀ * κ ^ a →
      ∀ {v : l.Multiple} {d : LocalData W z I v} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ),
      let τ₀ : Unit → ℂ := fun _ => tint e W₀ ξ t ^ (e t : ℕ)
      let α := ψ.comp Q.ground.F.val.toRingHom
      let slots := Reserved.select tor (lie.trans (Function.Embedding.inr (α := σ)))
      let δ := displacement α (Y.arc n)
      α Q.rule.t ≠ 0 ∧ ∃ b : Reserved.Sample slots,
        b.time = τ₀ () ∧ ‖b.time‖ < complexRadius Q A c ∧
        (∀ i, b.point i = (World.inf (RingEquiv.refl ℂ)).sum (PowerSeries.map α (Y.arc n i)) τ₀) ∧
        b.delta = shift δ τ₀ ∧
        b.log = shiftedLog δ slots (fun j => MvPowerSeries.map ψ (log j)) τ₀ ∧
        (∀ j, b.point (slots (.inr j)) - 1 = value δ τ₀ (slots (.inr j))) ∧
        (∀ (r : J) {N j m₀ : ℕ}, N * j = (e r : ℕ) → N * m₀ = (e t : ℕ) → W₀ r = κ ^ s →
          b.Clocked κ s (meshRoot e W₀ ξ r j ^ N) (meshRoot e W₀ ξ t m₀ ^ N).val) ∧
        (∀ i, ‖b.point i‖ ≤ Real.exp (κ ^ (D.α + 10 * D.upper)) ∧
          ‖(b.point i)⁻¹‖ ≤ Real.exp κ) ∧
        let χ := (Fractions.lift V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular)).toRingHom
        ∀ (N : Set (Sol (algebraMap ℤ ℂ) (Localization.Away V.den))),
          (∀ q : Sol (algebraMap ℤ ℂ) (Localization.Away V.den),
            (∀ a ∈ Z, dist (q a) (ψ (χ a)) < δ₀) → q ∈ N) →
          ∃ f : C(unitInterval, N), (f 0).val.toRingHom = ψ.comp χ ∧
            (∀ i, (f 1).val (algebraMap l.T.R (Localization.Away V.den) (u i)) =
              b.point (.inl (.inl i))) ∧
            (∀ v, (fun j => (f v).val (V.coord (tor j)).val - ψ (V.atOrigin (tor j))) ∈
              (World.inf (RingEquiv.refl ℂ)).disc (fun _ => ε)) ∧
            (∀ j, (f 1).val (V.coord (tor j)).val = b.point (slots (.inl j))) ∧
            ∀ j, b.point (slots (.inl j)) = ψ (V.atOrigin (tor j)) +
              value δ τ₀ (slots (.inl j)) := by
  filter_upwards [hlog.marked_legs hA gen U₀ c recenter hε hconv Z hδ₀ D hc,
    hA.eventually_installed_sample norm c D hc] with κ marked estimate
  intro a s had J e W₀ ξ t depth v d Y ψ n τ₀ α slots δ
  obtain ⟨nonzero, b, time, small, point, delta, series, liePoint, path⟩ :=
    marked had e W₀ ξ t depth.ge Y ψ n
  obtain ⟨clock, bounds, sharp⟩ := estimate had e W₀ ξ t depth Y ψ n b time point
  refine ⟨nonzero, b, time, small, point, delta, series, liePoint, ?_, sharp, path⟩
  intro r N j m₀ hr ht ramp
  refine ⟨time.trans (meshRoot_power e W₀ ξ t ht).symm, ?_, clock, bounds⟩
  rw [meshRoot_power e W₀ ξ r hr, norm_tint_time, ramp]

end
end SectionConjecture.LogBound.TorusExpansion
