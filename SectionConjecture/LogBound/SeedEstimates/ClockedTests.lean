import SectionConjecture.LogBound.SeedEstimates.ClockedRetained
import SectionConjecture.LogBound.SeedEstimates.InstalledOutputs

/-!
# A total test for both installed logarithms

The row and sample exist only on the retained set. Quantify over
the proof of membership inside the test so it is defined on the entire
table. The witness names the actual locations and the actual extensions.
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

/-- The sample type may depend on the retained row. -/
def DisplayColumns.clockedTest (V G W : FI) (h d R : ℕ)
    (B : Scales.Band) (q : Nat.Primes) (m k : ℕ) (σ : ℝ) (value u : ℂˣ)
    (c : ℕ) (commonTime arcTime : ℂ) {good : Prop} {U : good → Type}
    (sample : ∀ hi : good, U hi → ℂ) (cb : Fin h → ℂ) (ca : good → Fin h → ℂ)
    (zb za : Fin h → ℂ) : LiftPairing.PairTest h d R :=
  fun A l r F G' => ∃ hi : good,
    DisplayColumns.InstalledOutputs V G W h d R B q m k σ value u c commonTime arcTime
      (sample hi) cb (ca hi) zb za A l r F G' ∧
    (∀ j, Complex.exp (zb j) = cb j) ∧ (∀ j, Complex.exp (za j) = ca hi j)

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

include hz in
theorem JetChart.paired_endpoint_exp (c : JetChart t D.1) (r : Pass D.1 H)
    (coords : ∀ j, D.1.val (r.ψ (units j)) = S.y j)
    (pb pa : D.1.Mark) (ca : Fin h → ℂ)
    (η : D.1.A →+* MvPowerSeries (Fin h) ℂ) (zero : constantCoeff.comp η = D.1.eval pa)
    (chart : ∀ j, η (c.entry (.inl j)) = C (ca j) + MvPowerSeries.X j) :
    (∀ j, Complex.exp (z j (r.lift pb)) = D.1.eval pb (c.entry (.inl j))) ∧
    (∀ j, Complex.exp (z j (r.lift pa)) = ca j) := by
  have read (v : D.1.Mark) (j : Fin h) :
      Complex.exp (z j (r.lift v)) = D.1.eval v (c.entry (.inl j)) := by
    have eq : r.ψ (units j) = c.entry (.inl j) :=
      D.1.inj ((coords j).trans (c.value (.inl j)).symm)
    rw [hz, r.eval_lift, RingHom.comp_apply, eq]
  refine ⟨read pb, ?_⟩
  intro j
  rw [read, ← zero, RingHom.comp_apply, chart, map_add, constantCoeff_C, constantCoeff_X, add_zero]

set_option maxHeartbeats 400000 in
/-- The final argument of PhysicalLayer.factorial_landings, with a total
test on every lift and the same omitted step on the retained set. -/
theorem CentralPlan.clocked_tests
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (A : AbelianPanel.Standard E Z m.betti L)
    (left : PolynomialPower A.F.P d V) (right : PolynomialPower Y (R - 1) W)
    (boundary : CommonBoundary hz Y) (coords : ∀ j, D.1.val (r.ψ (units j)) = S.y j) (e : Even h)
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
    let test : ∀ i, Γ i → LiftPairing.PairTest h d R := fun i x =>
      DisplayColumns.clockedTest V₀ T a.W h d R B q m₀ (k i) (σ i)
        (Units.mk0 (τ i β) ((map_ne_zero (τ i)).mpr hβ)) (ramp i) c₀ (τ i θ) (time i)
        (good := good i) (U := fun hi => (row i hi).chart.pointVariables.α)
        (fun hi => (b i hi).point)
        (fun j => D.1.eval (v i x false).y (c.entry (.inl j)))
        (fun hi j => (b i hi).point ((row i hi).chart.torusAndLie (.inl j)))
        (fun j => z j (r.lift (v i x false).y)) (fun j => z j (r.lift (v i x true).y))
    ∃ J : Ranks.Hodge h d R, (J.omitted = 0 ∨ J.omitted = d) ∧
      ∀ᶠ i in ultra.toFilter, ∀ x,
        (v i x false).y ∈ Wb ∧ (v i x true).y ∈ Wa ∧ z₀ i x ∈ offsets ∧
        a.TestedLift V₀ T J B q m₀ r z β θ hβ c₀ ν i (k i) (σ i)
          (v i x false) (v i x true) (z₀ i x) (test i x) := by
  intro a K₀ _ _ F _ _ _ V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free good hok
    sh row b fixed embed delta ordinary nz τ ramp time clocks Γ full v z₀ Wb Wa offsets inside geom test
  obtain ⟨J, step, read⟩ := p.clocked_retained_readings c closed A left right boundary e π adapt
    av hm support hR a V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free hok row b fixed embed
    delta ordinary nz τ ramp time clocks full v z₀ Wb Wa offsets inside geom
  refine ⟨J, step, ?_⟩
  filter_upwards [read, geom] with i batch geo
  obtain ⟨hi, points⟩ := batch
  intro x
  obtain ⟨pb, pa, off, lift⟩ := points x
  obtain ⟨_, _, _, _, η, zero, chart, _⟩ := geo hi x
  have logs := JetChart.paired_endpoint_exp (D := D) (hz := hz) c r coords
    (v i x false).y (v i x true).y
    (fun j => (b i hi).point ((row i hi).chart.torusAndLie (.inl j))) η zero chart
  obtain ⟨S₀, A₀, g, fixed₀, place, ord, main, arc, hx, τ₀, u, y', L',
    scales, scale, ht, norm, first, second, installed⟩ := DisplayColumns.InstalledLift.tested a lift
  exact ⟨pb, pa, off, S₀, A₀, g, fixed₀, place, ord, main, arc, hx, τ₀, u, y', L',
    scales, scale, ht, norm, first, second, hi, installed, logs⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
