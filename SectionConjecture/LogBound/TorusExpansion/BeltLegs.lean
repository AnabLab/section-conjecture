import SectionConjecture.LogBound.TorusExpansion.IssuedMeshLegs
import SectionConjecture.LogBound.TorusLevels.BeltIssue
import SectionConjecture.LogBound.Scales.RetainedPair

/-!
# The chosen pair of rational exponents on the issued axes

Use the actual phase of the layout at the selected point. All estimates
hold on one large set, before any axis, phase, interpolation or field
extension is specified. The exponent on the arc is the receiver exponent
and the shared ramp carries the active exponent.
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

open PriceChange.RoleSlots (BeltAxes Arc shared ramp time)
open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters

set_option maxHeartbeats 400000 in
/-- One graph and path supply the two time readings and every shutter
at the level of this belt, on the retained physical indices. -/
theorem ArcSource.LogOn.belt_legs (hlog : S.LogOn V z tor lie log)
    (hA : S.Matches A) (norm : ∀ i, l.T.origin (u i) = 1)
    (gen : Algebra.adjoin k (Set.range u) = ⊤) (U₀ : V.Presentation u)
    (c : ℕ) (recenter : Recenters) {ε : ℝ} (hε : 0 < ε)
    (hconv : ∀ (ψ : k →+* ℂ) j, (World.inf (RingEquiv.refl ℂ)).Converges (fun _ => ε)
      (MvPowerSeries.map ψ (log j)))
    (Z : Finset (Localization.Away V.den)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (D : Scales.Band) {c₀ : ℝ} (hc : 0 < c₀)
    {K₁ : ℕ → ℕ} {x₁ : ℝ} {ok : ℕ → Prop} {u₁ : Scales.Rounded K₁ x₁ ok}
    {L : Filter ℕ} (free : L ≤ atTop) {ready : ℕ → ℚ → ℚ → ℕ → Prop} {a₀ s₀ : ℝ}
    (q : u₁.RetainedPair D L ready a₀ s₀) :
    ∀ᶠ i in L, ∀ {Δ : Type} {o₁ n₁ r₁ : ℕ}
      (belt : BeltAxes Δ o₁ n₁ r₁ (q.α i) c₀) (ω : UnitAddTorus (Fin o₁)),
      let κ := (u₁.k i : ℝ)
      let s := (q.σ i : ℝ)
      let ξ := belt.layout.phase belt.wind belt.shift ω
      ∀ {v : l.Multiple} {d : LocalData W z I v} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ),
      let e := belt.ord.arc (Δ := Δ)
      let W₀ := belt.dep.arc (Δ := Δ) κ s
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
        (let ur := meshRoot e W₀ ξ (shared ramp) (belt.ord.step r₁)
         let ta := meshRoot e W₀ ξ time (belt.ord.step r₁)
         b.Clocked κ s (ur ^ (2 ^ r₁ : ℕ)) (ta ^ (2 ^ r₁ : ℕ)).val ∧
          ∀ {F : Type} [Field F] [CharZero F] {D₀ : ℕ} {g : EncodingParameters}
            (ν : k →+* ℂ) (ι : Q.ground.F →+* F)
            (U₁ : ShutterRoots.Marking (2 ^ r₁) D₀ g (ι Q.pair.β) (ι Q.rule.t)) (φ : F →+* ℂ),
            φ.comp ι = ν.comp Q.ground.F.val.toRingHom →
            let τb := (ν.comp Q.ground.F.val.toRingHom).toRatAlgHom
            ∃ tb : ℂˣ, φ U₁.time = tb.val ∧ (tb ^ (2 ^ r₁ : ℕ)).val = τb Q.rule.t ∧
              ∀ (X : (Reserved.points (Slots σ ρ P.a) τ).α → ℂˣ) (w : ℂˣ),
              let y := U₁.values (V := Reserved.points (Slots σ ρ P.a) τ)
                ((map_ne_zero ι).mpr Q.basis_nonzero) φ X ur w
              (y (.inl (.inr ()))).val = τb Q.pair.β ∧ y (.inr 2) = ur ^ (2 ^ r₁ : ℕ) ∧
                (y (.inr 0)).val = (w ^ (2 ^ r₁ : ℕ)).val ∧ (y (.inr 5)).val = (g.H : ℂ)) ∧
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
  have grow : Tendsto (fun i => (u₁.k i : ℝ)) L atTop :=
    tendsto_natCast_atTop_atTop.comp (u₁.increasing.tendsto_atTop.mono_left free)
  filter_upwards [grow.eventually
    (hlog.issued_legs hA norm gen U₀ c recenter hε hconv Z hδ₀ D hc)] with i issued
  intro Δ o₁ n₁ r₁ belt ω κ s ξ v d Y ψ n e W₀ τ₀ α slots δ
  have adm : D.admits belt.dep.a s := by
    rw [belt.exponent]
    exact q.admits i
  obtain ⟨nz, b, read, small, point, shift, series, liePoint, levels, sharp, path⟩ :=
    issued belt.ord belt.dep ξ s belt.time adm Y ψ n
  exact ⟨nz, b, read, small, point, shift, series, liePoint, levels r₁ belt.level, sharp, path⟩

end
end SectionConjecture.LogBound.TorusExpansion
