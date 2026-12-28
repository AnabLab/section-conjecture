import SectionConjecture.LogBound.TorusSelection.SiteBeltLegs

/-!
# Choose the retained clock and path on the same labelled arc

The single retained set is chosen before the belt, its angles or the
interpolation index. Restrict to any further good indices. The sample
and the roots can then be used simultaneously for the lift tests and
the later point bounds and shutter identities.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV AV.Local Filter Topology TorusCharts GenericData TorusExpansion TorusSamples
open SmallDivision Counterexample.Original.Charts
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Vertical Vertical.Coefficients Division TorusExpansion.ComplexGraph
open OAI.NumberTheory.RankCircuits.EC MvPowerSeries
open OAI.NumberTheory.Transcendence VolumeComparison.Puiseux
open PriceChange.RoleSlots (BeltAxes shared ramp time)
open OAI.Analysis.Harmonic PadicSchanuel Encoding EncodingParameters
open scoped Classical

attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
    {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
    {x : Counterexample G X m y} {c : x.Coordinates} {o : x.Original}
    {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
    {e : Setup l} {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
    {K₀ : IntermediateField ℚ k} {S : ArcSource l (fun y : e.Y => y.val)}
    {Q : ArcInput (Reserved.points (Slots e.Y e.Y f.π.a) (Fin (2 * f.π.a))) K₀ z.J a.R₀}
    {A : OnTower Q.ground z.hv z.hw (fun y : e.Y => y.val) S.b (S.a ^ 2)}
    {ord₀ : ℕ}
    {U : ScalarOpen l.φ.W.family} {N : ℕ} {K L' : Type} [Field K] [Field L']
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L'] {B : Centre U N K L'}
    {J I H : Type} {D : B.Paths J I H} {σ : k →+* ℂ}

private theorem keep_good {L : Filter ℕ} {p : ℕ → Prop} (h : ∀ᶠ i in L, p i) :
    ∃ keep ∈ L, ∀ i ∈ keep, p i :=
  ⟨{i | p i}, h, fun _ hi => hi⟩

set_option maxHeartbeats 400000 in
/-- Choose a single sequence of samples. The last two conclusions are
the clock and radial hypotheses of the sampled lift tests. -/
theorem retained_belt_samples (hm : S.Matches A) (Y : Interpolation A ord₀ z.data)
    (r : D.OnCover l.sectionAtZero (fun y : e.Y => y.val) σ)
    (hv : u.V = actualValues r)
    (lie : Fin (2 * f.π.a) ↪ e.Y ⊕ Fin f.π.a) :
    ∃ (F : Localization.Away B.chart.h →ₐ[k] MvPowerSeries (Fin (2 * f.π.a)) k)
      (w : Fin S.r → MvPowerSeries (Fin (2 * f.π.a)) k),
      FormalExtension.Presents l.sectionAtZero S.order w
        (l.φ.W.family.map F (B.chart.fullPoint - l.φ.W.family.map (Algebra.ofId k _) B.T)) ∧
      (∀ x, constantCoeff (F x) = B.chart.centre x) ∧
      (∀ j, F (B.chart.y (chartIndex j)).val =
        C (B.chart.centre (B.chart.y (chartIndex j)).val) + MvPowerSeries.X j) ∧
      let log := fun j => S.primitive.chartLog (fun y : e.Y => y.val) w (lie j)
      S.LogOn u.V (fun y : e.Y => y.val) (Function.Embedding.refl _) lie log ∧
      ∃ ε : ℝ, 0 < ε ∧
      (∀ ψ : k →+* ℂ,
        (∀ j, (World.inf (RingEquiv.refl ℂ)).Converges (fun _ => ε)
          (MvPowerSeries.map ψ (log j))) ∧
        ∀ x, (World.inf (RingEquiv.refl ℂ)).Converges (fun _ => ε)
          (MvPowerSeries.map ψ (F x))) ∧
      ∀ (Z : Finset (Localization.Away u.V.den)) {δ₀ c₀ : ℝ}, 0 < δ₀ → 0 < c₀ →
      ∀ {K₁ : ℕ → ℕ} {x₁ : ℝ} {ok : ℕ → Prop} {u₁ : Scales.Rounded K₁ x₁ ok}
        {L : Filter ℕ}, L ≤ atTop → ∀ {ready : ℕ → ℚ → ℚ → ℕ → Prop} {a₀ s₀ : ℝ}
        (q : u₁.RetainedPair a.r.window.toBand L ready a₀ s₀),
      ∃ keep ∈ L, ∀ {good : ℕ → Prop}, (∀ i, good i → i ∈ keep) →
      ∀ {Δ : ℕ → Type} {o₁ n₁ r₁ : ℕ → ℕ}
        (issued : ∀ i, good i → BeltAxes (Δ i) (o₁ i) (n₁ i) (r₁ i) (q.α i) c₀)
        (angle : ∀ i, good i → UnitAddTorus (Fin (o₁ i)))
        (place : ℕ → k →+* ℂ) (index : ∀ i, good i → ℕ),
        let slots := Reserved.select (Function.Embedding.refl (Fin (2 * f.π.a)))
          (lie.trans (Function.Embedding.inr (α := e.Y)))
        ∃ (ur₀ ta₀ : ℕ → ℂˣ) (sample : ∀ i, good i → Reserved.Sample slots),
          (∀ i hi,
            let belt := issued i hi
            let ω := angle i hi
            let ψ := place i
            let n := index i hi
            let r₁ := r₁ i
            let b := sample i hi
            let κ := (u₁.k i : ℝ)
            let s := (q.σ i : ℝ)
            let ξ := belt.layout.phase belt.wind belt.shift ω
            let ord := belt.ord.arc (Δ := Δ i)
            let depth := belt.dep.arc (Δ := Δ i) κ s
            let τ₀ : Unit → ℂ := fun _ => tint ord depth ξ time ^ (ord time : ℕ)
            let α := ψ.comp Q.ground.F.val.toRingHom
            let δ := displacement α (Y.arc n)
            let ur := meshRoot ord depth ξ (shared ramp) (belt.ord.step r₁)
            let ta := meshRoot ord depth ξ time (belt.ord.step r₁)
            ur₀ i = ur ∧ ta₀ i = ta ∧ α Q.rule.t ≠ 0 ∧
            b.time = τ₀ () ∧ ‖b.time‖ < complexRadius Q A ord₀ ∧
            (∀ j, b.point j = (World.inf (RingEquiv.refl ℂ)).sum
              (PowerSeries.map α (Y.arc n j)) τ₀) ∧
            b.delta = shift δ τ₀ ∧
            (∀ {M : Type} [Field M] [CharZero M] {D₀ : ℕ} {g : EncodingParameters}
                (ν : k →+* ℂ) (ι : Q.ground.F →+* M)
                (U₁ : ShutterRoots.Marking (2 ^ r₁) D₀ g (ι Q.pair.β) (ι Q.rule.t))
                (φ : M →+* ℂ), φ.comp ι = ν.comp Q.ground.F.val.toRingHom →
                let τb := (ν.comp Q.ground.F.val.toRingHom).toRatAlgHom
                ∃ tb : ℂˣ, φ U₁.time = tb.val ∧ (tb ^ (2 ^ r₁ : ℕ)).val = τb Q.rule.t ∧
                  ∀ (X : e.gatePoints.α → ℂˣ)
                    (v : ℂˣ),
                  let y := U₁.values (V := e.gatePoints)
                    ((map_ne_zero ι).mpr Q.basis_nonzero) φ X ur v
                  (y (.inl (.inr ()))).val = τb Q.pair.β ∧ y (.inr 2) = ur ^ (2 ^ r₁ : ℕ) ∧
                    (y (.inr 0)).val = (v ^ (2 ^ r₁ : ℕ)).val ∧ (y (.inr 5)).val = (g.H : ℂ)) ∧
            (∀ j, ‖b.point j‖ ≤ Real.exp (κ ^ (a.r.window.toBand.α + 10 * a.r.window.toBand.upper)) ∧
              ‖(b.point j)⁻¹‖ ≤ Real.exp κ)) ∧
          (∀ᶠ i in L, ∀ hi, (sample i hi).Clocked (u₁.k i) (q.σ i)
            (ur₀ i ^ (2 ^ r₁ i : ℕ)) (ta₀ i ^ (2 ^ r₁ i : ℕ)).val) ∧
          ∀ᶠ i in L, ∀ hi,
            let b := sample i hi
            let ψ := place i
            ∃ (δ : e.gatePoints.α → PowerSeries ℂ) (τ₀ : Unit → ℂ),
              b.log = shiftedLog δ slots (fun j => MvPowerSeries.map ψ (log j)) τ₀ ∧
              (∀ j, b.point (slots (.inr j)) - 1 = value δ τ₀ (slots (.inr j))) ∧
              let χ := (Fractions.lift u.V.den l.T.origin (isUnit_iff_ne_zero.mpr u.V.regular)).toRingHom
              ∀ (N : Set (Sol (algebraMap ℤ ℂ) (Localization.Away u.V.den))),
                (∀ q : Sol (algebraMap ℤ ℂ) (Localization.Away u.V.den),
                  (∀ x ∈ Z, dist (q x) (ψ (χ x)) < δ₀) → q ∈ N) →
                ∃ g : C(unitInterval, N), (g 0).val.toRingHom = ψ.comp χ ∧
                  (∀ v, (fun j => (g v).val (u.V.coord j).val - ψ (u.V.atOrigin j)) ∈
                    (World.inf (RingEquiv.refl ℂ)).disc (fun _ => ε)) ∧
                  (∀ j, (g 1).val (u.V.coord j).val = b.point (slots (.inl j))) ∧
                  ∀ j, b.point (slots (.inl j)) = ψ (u.V.atOrigin j) +
                    value δ τ₀ (slots (.inl j)) := by
  obtain ⟨F, w, presented, centre, coord, onChart, ε, pos, conv, sample⟩ :=
    belt_samples hm Y r hv lie
  refine ⟨F, w, presented, centre, coord, onChart, ε, pos, conv, ?_⟩
  intro Z δ₀ c₀ hδ₀ hc K₁ x₁ ok u₁ L free ready a₀ s₀ q
  obtain ⟨keep, mem, run⟩ := keep_good (sample Z hδ₀ hc free q)
  refine ⟨keep, mem, ?_⟩
  intro good sub Δ o₁ n₁ r₁ issued angle place index slots
  have pick := fun i (hi : good i) =>
    run i (sub i hi) (issued i hi) (angle i hi) (place i) (index i hi)
  choose b hb using fun i hi => (pick i hi).2
  let root := fun i (hi : good i) =>
    let belt := issued i hi
    let ξ := belt.layout.phase belt.wind belt.shift (angle i hi)
    meshRoot (belt.ord.arc (Δ := Δ i)) (belt.dep.arc (Δ := Δ i) (u₁.k i) (q.σ i)) ξ
  let ur₀ : ℕ → ℂˣ := fun i => if hi : good i then
    root i hi (shared ramp) ((issued i hi).ord.step (r₁ i)) else 1
  let ta₀ : ℕ → ℂˣ := fun i => if hi : good i then
    root i hi time ((issued i hi).ord.step (r₁ i)) else 1
  refine ⟨ur₀, ta₀, b, ?_, Eventually.of_forall ?_, Eventually.of_forall ?_⟩
  · intro i hi
    obtain ⟨when₀, small, point, delta, _, _, clock, bounds, _⟩ := hb i hi
    refine ⟨?_, ?_, (pick i hi).1, when₀, small, point, delta, clock.2, bounds⟩
    · exact dite_eq_left hi
    · exact dite_eq_left hi
  · intro i hi
    obtain ⟨_, _, _, _, _, _, clock, _⟩ := hb i hi
    dsimp only [ur₀, ta₀]
    rw [dite_eq_left hi, dite_eq_left hi]
    exact clock.1
  · intro i hi
    obtain ⟨_, _, _, _, log, pt, _, _, connect⟩ := hb i hi
    refine ⟨_, _, log, pt, ?_⟩
    intro χ N inside
    obtain ⟨g, start, _, disc, last, shift⟩ := connect N inside
    exact ⟨g, start, disc, last, shift⟩

end SectionConjecture.LogBound.TorusSelection.Coverage
