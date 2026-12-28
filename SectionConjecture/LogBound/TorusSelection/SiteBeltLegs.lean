import SectionConjecture.LogBound.TorusExpansion.BeltLegs
import SectionConjecture.LogBound.TorusSelection.ActualPresentedLog
import SectionConjecture.LogBound.TorusSelection.LocalSite
import SectionConjecture.LogBound.JointPlan.Centres.RecenterSeries

/-!
# The arc sample on the actual register

Use only the matching arc and interpolation of the local site, the original normalized
generators and the previously chosen presentation. The power series
on the returned arc use the same primitive and inverse chart as the
transverse derivative. The finite set controlling the path may be
chosen after the radius of convergence.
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

set_option maxHeartbeats 400000 in
/-- For `RegisterAt.onCover` the identification `hv` is reflexive.
Keep the chosen Lie slots, including their ordering in the tape. -/
theorem belt_samples (hm : S.Matches A) (Y : Interpolation A ord₀ z.data)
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
      ∀ᶠ i in L, ∀ {Δ : Type} {o₁ n₁ r₁ : ℕ}
        (belt : BeltAxes Δ o₁ n₁ r₁ (q.α i) c₀) (ω : UnitAddTorus (Fin o₁))
        (ψ : k →+* ℂ) (n : ℕ),
        let κ := (u₁.k i : ℝ)
        let s := (q.σ i : ℝ)
        let ξ := belt.layout.phase belt.wind belt.shift ω
        let ord := belt.ord.arc (Δ := Δ)
        let depth := belt.dep.arc (Δ := Δ) κ s
        let τ₀ : Unit → ℂ := fun _ => tint ord depth ξ time ^ (ord time : ℕ)
        let α := ψ.comp Q.ground.F.val.toRingHom
        let slots := Reserved.select (Function.Embedding.refl (Fin (2 * f.π.a)))
          (lie.trans (Function.Embedding.inr (α := e.Y)))
        let δ := displacement α (Y.arc n)
        let ur := meshRoot ord depth ξ (shared ramp) (belt.ord.step r₁)
        let ta := meshRoot ord depth ξ time (belt.ord.step r₁)
        α Q.rule.t ≠ 0 ∧ ∃ b : Reserved.Sample slots,
          b.time = τ₀ () ∧ ‖b.time‖ < complexRadius Q A ord₀ ∧
          (∀ j, b.point j = (World.inf (RingEquiv.refl ℂ)).sum
            (PowerSeries.map α (Y.arc n j)) τ₀) ∧
          b.delta = shift δ τ₀ ∧
          b.log = shiftedLog δ slots (fun j => MvPowerSeries.map ψ (log j)) τ₀ ∧
          (∀ j, b.point (slots (.inr j)) - 1 = value δ τ₀ (slots (.inr j))) ∧
          (b.Clocked κ s (ur ^ (2 ^ r₁ : ℕ)) (ta ^ (2 ^ r₁ : ℕ)).val ∧
            ∀ {M : Type} [Field M] [CharZero M] {D₀ : ℕ} {g : EncodingParameters}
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
            ‖(b.point j)⁻¹‖ ≤ Real.exp κ) ∧
          let χ := (Fractions.lift u.V.den l.T.origin (isUnit_iff_ne_zero.mpr u.V.regular)).toRingHom
          ∀ (N : Set (Sol (algebraMap ℤ ℂ) (Localization.Away u.V.den))),
            (∀ q : Sol (algebraMap ℤ ℂ) (Localization.Away u.V.den),
              (∀ x ∈ Z, dist (q x) (ψ (χ x)) < δ₀) → q ∈ N) →
            ∃ g : C(unitInterval, N), (g 0).val.toRingHom = ψ.comp χ ∧
              (∀ j : e.Y, (g 1).val (algebraMap l.T.R (Localization.Away u.V.den) j.val) =
                b.point (.inl (.inl j))) ∧
              (∀ v, (fun j => (g v).val (u.V.coord j).val - ψ (u.V.atOrigin j)) ∈
                (World.inf (RingEquiv.refl ℂ)).disc (fun _ => ε)) ∧
              (∀ j, (g 1).val (u.V.coord j).val = b.point (slots (.inl j))) ∧
              ∀ j, b.point (slots (.inl j)) = ψ (u.V.atOrigin j) +
                value δ τ₀ (slots (.inl j)) := by
  obtain ⟨F, w, hp, hχ, hF, hl, ε, hε, conv⟩ := actual_presented_log r S lie
  refine ⟨F, w, hp, hχ, hF, ?_⟩
  intro log
  have hlog : S.LogOn u.V (fun y : e.Y => y.val) (Function.Embedding.refl _) lie log := by
    rw [hv]
    exact hl
  refine ⟨hlog, ε, hε, conv, ?_⟩
  intro Z δ₀ c₀ hδ₀ hc K₁ x₁ ok u₁ L free ready a₀ s₀ q
  have norm : ∀ j : e.Y, l.T.origin j.val = 1 := fun j => e.normalized j.val j.property
  filter_upwards [hlog.belt_legs (Q := Q) hm norm e.gen u.F ord₀
    JointPlan.Centres.recenter_series hε (fun ψ => (conv ψ).1) Z hδ₀ a.r.window.toBand hc free q]
    with i issued
  intro Δ o₁ n₁ r₁ belt ω ψ n
  exact issued belt ω Y ψ n

end SectionConjecture.LogBound.TorusSelection.Coverage
