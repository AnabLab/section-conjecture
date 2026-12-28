import SectionConjecture.LogBound.TorusExpansion.ClockedLegs
import SectionConjecture.LogBound.PriceChange.IssuedRoles

/-!
# Read the two endpoint times on the issued mesh

The ramp uses the shared slot. The time slot is private to the arc.
All the levels of the mesh give the same powered values and the same
marked path, even though the roots themselves depend on the level.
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

open PriceChange.RoleSlots (Orders Depths Arc shared ramp time)
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters

set_option maxHeartbeats 400000 in
/-- Read a single analytic sample at all compatible shutter levels of the
actual mesh. The analytic embedding and the coefficient embedding can differ. -/
theorem ArcSource.LogOn.issued_legs (hlog : S.LogOn V z tor lie log)
    (hA : S.Matches A) (norm : ∀ i, l.T.origin (u i) = 1)
    (gen : Algebra.adjoin k (Set.range u) = ⊤) (U₀ : V.Presentation u)
    (c : ℕ) (recenter : Recenters) {ε : ℝ} (hε : 0 < ε)
    (hconv : ∀ (ψ : k →+* ℂ) j, (World.inf (RingEquiv.refl ℂ)).Converges (fun _ => ε)
      (MvPowerSeries.map ψ (log j)))
    (Z : Finset (Localization.Away V.den)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (D : Scales.Band) {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ κ : ℝ in atTop, ∀ {Δ : Type} (orders : Orders) (depths : Depths)
      (ξ : Arc Δ → Circle) (s : ℝ), depths.time.val = c₀ → D.admits depths.a s →
      ∀ {v : l.Multiple} {d : LocalData W z I v} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ),
      let e := orders.arc (Δ := Δ)
      let W₀ := depths.arc (Δ := Δ) κ s
      let τ₀ : Unit → ℂ := fun _ => tint e W₀ ξ time ^ (e time : ℕ)
      let α := ψ.comp Q.ground.F.val.toRingHom
      let slots := Reserved.select tor (lie.trans (Function.Embedding.inr (α := σ)))
      let δ := displacement α (Y.arc n)
      α Q.rule.t ≠ 0 ∧ ∃ b : Reserved.Sample slots,
        b.time = τ₀ () ∧ ‖b.time‖ < complexRadius Q A c ∧
        (∀ i, b.point i = (World.inf (RingEquiv.refl ℂ)).sum (PowerSeries.map α (Y.arc n i)) τ₀) ∧
        b.delta = shift δ τ₀ ∧
        b.log = shiftedLog δ slots (fun j => MvPowerSeries.map ψ (log j)) τ₀ ∧
        (∀ j, b.point (slots (.inr j)) - 1 = value δ τ₀ (slots (.inr j))) ∧
        (∀ j ≤ orders.level,
          let ur := meshRoot e W₀ ξ (shared ramp) (orders.step j)
          let ta := meshRoot e W₀ ξ time (orders.step j)
          b.Clocked κ s (ur ^ (2 ^ j : ℕ)) (ta ^ (2 ^ j : ℕ)).val ∧
          ∀ {F : Type} [Field F] [CharZero F] {D₀ : ℕ} {g : EncodingParameters}
            (ν : k →+* ℂ) (ι : Q.ground.F →+* F)
            (U₁ : ShutterRoots.Marking (2 ^ j) D₀ g (ι Q.pair.β) (ι Q.rule.t)) (φ : F →+* ℂ),
            φ.comp ι = ν.comp Q.ground.F.val.toRingHom →
            let τb := (ν.comp Q.ground.F.val.toRingHom).toRatAlgHom
            ∃ tb : ℂˣ, φ U₁.time = tb.val ∧ (tb ^ (2 ^ j : ℕ)).val = τb Q.rule.t ∧
              ∀ (X : (Reserved.points (Slots σ ρ P.a) τ).α → ℂˣ) (w : ℂˣ),
              let y := U₁.values (V := Reserved.points (Slots σ ρ P.a) τ)
                ((map_ne_zero ι).mpr Q.basis_nonzero) φ X ur w
              (y (.inl (.inr ()))).val = τb Q.pair.β ∧ y (.inr 2) = ur ^ (2 ^ j : ℕ) ∧
                (y (.inr 0)).val = (w ^ (2 ^ j : ℕ)).val ∧ (y (.inr 5)).val = (g.H : ℂ)) ∧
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
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hlog.clocked_legs hA norm gen U₀ c recenter hε hconv Z hδ₀ D hc] with κ hk all
  intro Δ orders depths ξ s ht adm v d Y ψ n e W₀ τ₀ α slots δ
  have cost : W₀ time = c₀ * κ ^ depths.a :=
    congrArg (fun r : ℝ => r * κ ^ depths.a) ht
  obtain ⟨nz, b, read, small, point, shift, series, liePoint, clocks, sharp, path⟩ :=
    all adm e W₀ ξ time cost Y ψ n
  refine ⟨nz, b, read, small, point, shift, series, liePoint, ?_, sharp, path⟩
  intro j hj ur ta
  have hr : (2 : ℕ) ^ j * orders.step j = (e (shared ramp) : ℕ) := orders.step_spec hj
  have hn : (2 : ℕ) ^ j * orders.step j = (e time : ℕ) := orders.step_spec hj
  have depth : W₀ (shared ramp) = κ ^ s := rfl
  refine ⟨clocks (shared ramp) hr hn depth, ?_⟩
  intro F _ _ D₀ g ν ι U₁ φ agree
  exact (Q.installed_roots e W₀ ξ ν ι U₁ φ agree (shared ramp) time hr hn hk depth read).2.2.2

end
end SectionConjecture.LogBound.TorusExpansion
