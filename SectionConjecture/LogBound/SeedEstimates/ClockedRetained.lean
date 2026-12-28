import SectionConjecture.LogBound.SeedEstimates.TranslatedRetained
import SectionConjecture.LogBound.TorusExpansion.ClockedSamples

/-!
# Prescribe the two clocks on the retained sample

At every retained index the same powered ramp, embedded coefficients
and sampled point are used on all representatives. The retained
reference and omitted step are chosen only once.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open AbelianPanel (base)
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open Groups PeriodBounds MarkedSystems FormalFlags DigitWindows GeometricFamilies
open AGp Cell Module Matrix PeriodFlags MvPowerSeries JointPlan.Centres Equations.Jet
open JointPlan.Centres.PeriodMarking TorusSamples Filter

attribute [local instance] Clarity.holds Place.field

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {S : FlagData K h} {t : FrameData S d R}
    {H : Hall} {r : Pass D.1 H} {Y : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}
    {units : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (units j)}
    {G : AGp (Sp H.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))} [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)}

set_option maxHeartbeats 400000 in
/-- The arc origin in the rebased panel uses the zero torsion logarithm.
The sampled point units are supplied by the two-sided estimates. -/
theorem CentralPlan.clocked_retained_readings
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (A : AbelianPanel.Standard E Z m.betti L)
    (left : PolynomialPower A.F.P d V) (right : PolynomialPower Y (R - 1) W)
    (boundary : CommonBoundary hz Y) (e : Even h)
    (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ))
    (adapt : ∀ w j, (extendBasis (base H) A.b).repr w (holomorphic e j) = π (E.p.d (base H) w) j)
    (av : G.AbVar) (hm : m.Integral) (support : A.support = {i : Fin h | i.val < h / 2})
    (hR : 0 < R) :
    ∀ (a : DisplayColumns p)
      {K₀ : Type} [Field K₀] [NumberField K₀] {F : Type} [Field F] [CharZero F]
      [Algebra.IsAlgebraic ℚ F] (V₀ T : FI) (B : Scales.Band) (q : Nat.Primes) (m₀ : ℕ)
      (β θ : K₀) (hβ : β ≠ 0), θ ≠ 0 → ∀ (c₀ : ℕ), 0 < c₀ →
    ∀ (ν : ℕ → F →+* ℂ) (k : ℕ → ℕ) (σ : ℕ → ℝ) (ultra : Ultrafilter ℕ),
    ultra.toFilter ≤ atTop → ∀ {good : ℕ → Prop}, (∀ᶠ i in ultra.toFilter, good i) →
    ∀ {sh : MarkedWires.Shape} (row : ∀ i, good i → Reserved.Row sh h R (LiftPairing.place ν i))
      (b : ∀ i hi, Reserved.Sample (row i hi).chart.torusAndLie),
    (∀ i hi, (row i hi).chart.pointVariables = V₀) →
    (∀ i hi, (row i hi).chart.equationGenerators.α ↪ T.α) →
    (∀ i hi, (row i hi).chart.displacement = (b i hi).delta) →
    (∀ i hi, (row i hi).chart.ReadOrdinary B (k i)) →
    (∀ᶠ i in atTop, ∀ hi j, (row i hi).chart.ordinary j ≠ 0) →
    ∀ (τ : ℕ → K₀ →ₐ[ℚ] ℂ) (ramp : ℕ → ℂˣ) (time : ℕ → ℂ),
    (∀ᶠ i in ultra.toFilter, ∀ hi, (b i hi).Clocked (k i) (σ i) (ramp i) (time i)) →
    ∀ {Γ : ℕ → Type}, (∀ i, good i → Nonempty (Γ i)) →
    ∀ (v : ∀ i, Γ i → Bool → EmbeddingReturn D.1) (z₀ : ∀ i, Γ i → Fin h → ℤ),
    ∀ (Wb Wa : Set D.1.Mark) (offsets : Set (Fin h → ℤ)),
    (∀ᶠ i in ultra.toFilter, ∀ x,
      (v i x false).y ∈ Wb ∧ (v i x true).y ∈ Wa ∧ z₀ i x ∈ offsets) →
    (∀ᶠ i in ultra.toFilter, ∀ hi x,
      let slots := (row i hi).chart.torusAndLie
      D.1.eval (v i x false).y (c.logGate closed) ≠ 0 ∧
      (∀ u, p.evaluate (D.1.eval (v i x u).y) = (c.target (D.1.eval (v i x u).y)).shift (R : ℤ)) ∧
      ArcSheet R A V W r (v i x true) (z₀ i x) (fun j => (b i hi).point (slots (.inr j)) - 1) ∧
      (∀ j, D.1.eval (v i x false).y (c.entry (.inl j)) =
        ν i ((row i hi).chart.ordinary (slots (.inl j)))) ∧
      ∃ η : D.1.A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = D.1.eval (v i x true).y ∧
        (∀ j, η (c.entry (.inl j)) = C ((b i hi).point (slots (.inl j))) + MvPowerSeries.X j) ∧
        ∀ j l, jetPartial j ((b i hi).restored l) = η (c.logEntry j l)) →
    ∃ J : Ranks.Hodge h d R, (J.omitted = 0 ∨ J.omitted = d) ∧
      ∀ᶠ i in ultra.toFilter, ∃ hi : good i, ∀ x,
        (v i x false).y ∈ Wb ∧ (v i x true).y ∈ Wa ∧ z₀ i x ∈ offsets ∧
        a.InstalledLift V₀ T J B q m₀ r z β θ hβ c₀ ν i (k i) (σ i)
          (v i x false) (v i x true) (z₀ i x) (τ i) (ramp i) (time i) (b i hi).point
          (fun j => D.1.eval (v i x false).y (c.entry (.inl j)))
          (fun j => (b i hi).point ((row i hi).chart.torusAndLie (.inl j))) := by
  intro a K₀ _ _ F _ _ _ V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free good hok
    sh row b fixed embed delta ordinary nz τ ramp time clocks Γ full v z₀ Wb Wa offsets inside geom
  let keep (i : ℕ) := good i ∧ ∀ hi, (b i hi).Clocked (k i) (σ i) (ramp i) (time i)
  have large : ∀ᶠ i in ultra.toFilter, keep i := hok.and clocks
  let I := {i : ℕ // keep i}
  let value (j : Fin h) (i : I) :=
    (b i.val i.property.1).point ((row i.val i.property.1).chart.torusAndLie (.inl j))
  have nonzero (j : Fin h) (i : I) : value j i ≠ 0 :=
    ((i.property.2 i.property.1).2.2.2 ((row i.val i.property.1).chart.torusAndLie (.inl j))).1
  let χ (j : Fin h) : (I → ℂ)ˣ := Units.mkOfMulEqOne (value j) (fun i => (value j i)⁻¹)
    (funext fun i => mul_inv_cancel₀ (nonzero j i))
  let finish (i : ℕ) (hi : keep i) := Pi.evalRingHom (fun _ : I => ℂ) ⟨i, hi⟩
  obtain ⟨J, step, read⟩ := p.prescribed_retained_readings c closed A left right boundary e π adapt
    av hm support hR a V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free (good := keep) large
    (fun i hi => row i hi.1) (fun i hi => b i hi.1)
    (fun i hi => fixed i hi.1) (fun i hi => embed i hi.1) (fun i hi => delta i hi.1)
    (fun i hi => ordinary i hi.1) (nz.mono fun i test hi => test hi.1)
    χ finish (fun _ _ _ => rfl) τ (fun i hi => full i hi.1) v z₀
    (fun _ => 1) (fun _ _ _ => 0) (fun _ _ => one_ne_zero)
    (fun _ _ _ => by rw [map_zero, smul_zero]) Wb Wa offsets inside
    (geom.mono fun i test hi => test hi.1)
  refine ⟨J, step, ?_⟩
  filter_upwards [large, read] with i hi all
  obtain ⟨ht, norm, clock, point⟩ := hi.2 hi.1
  refine ⟨hi.1, ?_⟩
  intro x
  obtain ⟨pb, pa, offset, _, install⟩ := all x
  refine ⟨pb, pa, offset, ?_⟩
  have eq := congrArg (fun t₀ : ℂ =>
    a.InstalledLift V₀ T J B q m₀ r z β θ hβ c₀ ν i (k i) (σ i)
      (v i x false) (v i x true) (z₀ i x) (τ i) (ramp i) t₀ (b i hi.1).point
      (fun j => D.1.eval (v i x false).y (c.entry (.inl j)))
      (fun j => (b i hi.1).point ((row i hi.1).chart.torusAndLie (.inl j)))) ht
  exact eq.mp (install hi (ramp i) norm clock point)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
