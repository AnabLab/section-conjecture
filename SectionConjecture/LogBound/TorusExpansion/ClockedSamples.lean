import SectionConjecture.LogBound.TorusExpansion.InstalledAnnulus
import SectionConjecture.LogBound.TorusSamples.InstalledShutter

/-!
# The two powered clocks on a marked graph sample

The graph uses its given embedding. The marking uses the extension of
the ordinary embedding. Neither the point nor the phase is reselected.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSamples.Reserved.Sample

/-- Exactly the estimates to specialize the prescribed retained reading,
together with the time appearing on the actual arc. -/
def Clocked {h : ℕ} {V : Type} {slots : (Fin h ⊕ Fin h) ↪ V} (b : Sample slots)
    (κ s : ℝ) (ramp : ℂˣ) (time : ℂ) : Prop :=
  b.time = time ∧ ‖ramp.val‖ = Real.exp (-(κ ^ s)) ∧
    (‖b.time‖ ≤ Real.exp (κ ^ s) ∧ ‖b.time⁻¹‖ ≤ Real.exp (κ ^ s)) ∧
    ∀ j, b.point j ≠ 0 ∧ ‖b.point j‖ ≤ Real.exp (κ ^ s) ∧ ‖(b.point j)⁻¹‖ ≤ Real.exp (κ ^ s)

end SectionConjecture.LogBound.TorusSamples.Reserved.Sample

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.RankCircuits.EC MvPowerSeries ComplexGraph
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
open OAI.NumberTheory.Transcendence PadicSchanuel Encoding EncodingParameters

attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k}

variable [Finite σ] [Finite ρ] [Finite τ] {R : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {S : ArcSource l u}
  {A : OnTower Q.ground hv hw z S.b (S.a ^ 2)}

set_option maxHeartbeats 400000 in
theorem ArcSource.Matches.eventually_clocked_sample (hA : S.Matches A)
    (norm : ∀ i, l.T.origin (u i) = 1) (c : ℕ) (D : Scales.Band) {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ κ : ℝ in atTop, ∀ {a s : ℝ}, D.admits a s →
      ∀ {J : Type} (e : J → ℕ+) (W₀ : J → ℝ) (ξ : J → Circle) (t : J),
      W₀ t = c₀ * κ ^ a →
      ∀ {v : l.Multiple} {d : LocalData W z I v} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ) {h : ℕ} {slots : (Fin h ⊕ Fin h) ↪ (Slots σ ρ P.a ⊕ τ)}
        (b : Reserved.Sample slots),
      let τ₀ : Unit → ℂ := fun _ => tint e W₀ ξ t ^ (e t : ℕ)
      let α := ψ.comp Q.ground.F.val.toRingHom
      b.time = τ₀ () →
      (∀ j, b.point j = (World.inf (RingEquiv.refl ℂ)).sum (PowerSeries.map α (Y.arc n j)) τ₀) →
      ∀ {F : Type} [Field F] [CharZero F] {N D₀ : ℕ} [NeZero N] {g : EncodingParameters}
        (ν : k →+* ℂ) (ι : Q.ground.F →+* F)
        (U₀ : ShutterRoots.Marking N D₀ g (ι Q.pair.β) (ι Q.rule.t)) (φ : F →+* ℂ),
        φ.comp ι = ν.comp Q.ground.F.val.toRingHom →
        ∀ (r : J) {j m₀ : ℕ}, N * j = (e r : ℕ) → N * m₀ = (e t : ℕ) → W₀ r = κ ^ s →
        let τb := (ν.comp Q.ground.F.val.toRingHom).toRatAlgHom
        let ur := meshRoot e W₀ ξ r j
        let ta := meshRoot e W₀ ξ t m₀
        b.Clocked κ s (ur ^ N) (ta ^ N).val ∧
        (∀ i, ‖b.point i‖ ≤ Real.exp (κ ^ (D.α + 10 * D.upper)) ∧
          ‖(b.point i)⁻¹‖ ≤ Real.exp κ) ∧
        ∃ tb : ℂˣ, φ U₀.time = tb.val ∧ (tb ^ N).val = τb Q.rule.t ∧
          ∀ (X : (Reserved.points (Slots σ ρ P.a) τ).α → ℂˣ) (w : ℂˣ),
          let y := U₀.values (V := Reserved.points (Slots σ ρ P.a) τ)
            ((map_ne_zero ι).mpr Q.basis_nonzero) φ X ur w
          (y (.inl (.inr ()))).val = τb Q.pair.β ∧ y (.inr 2) = ur ^ N ∧
            (y (.inr 0)).val = (w ^ N).val ∧ (y (.inr 5)).val = (g.H : ℂ) := by
  filter_upwards [eventually_ge_atTop 0, hA.eventually_installed_sample norm c D hc]
    with κ hk bound
  intro a s had J e W₀ ξ t depth v d Y ψ n h slots b τ₀ α time point
    F _ _ N D₀ _ g ν ι U₀ φ agree r j m₀ hr ht ramp τb ur ta
  obtain ⟨clock, coords, sharp⟩ := bound had e W₀ ξ t depth Y ψ n b time point
  obtain ⟨hu, _, ha, ordinary⟩ := Q.installed_roots e W₀ ξ ν ι U₀ φ agree r t hr ht hk ramp time
  exact ⟨⟨ha.symm, hu, clock, coords⟩, sharp, ordinary⟩

end
end SectionConjecture.LogBound.TorusExpansion
