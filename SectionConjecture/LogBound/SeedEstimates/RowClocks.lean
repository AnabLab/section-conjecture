import SectionConjecture.LogBound.SeedEstimates.ClockedTests
import SectionConjecture.LogBound.SeedEstimates.RowOrigin

/-!
# Joint clock, row and logarithm test

The prescribed sample times and the logarithms belong to the same
two installed locations. Retaining the row at the same time makes the
unrestricted displacement available for comparison with the table.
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

/-- Keep the generating row alongside the readings of both clocks. -/
def DisplayColumns.clockedRowTest (V G W : FI) (h d R : ℕ)
    (B : Scales.Band) (q : Nat.Primes) (m k : ℕ) (σ : ℝ) (value u : ℂˣ)
    (c : ℕ) (commonTime arcTime : ℂ) {good : Prop} {U : good → Type}
    (keep : good → ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A₀ : HodgeData S J),
      (A₀.jets.equationGenerators.α ↪ G.α) → Prop)
    (sample : ∀ hi : good, U hi → ℂ) (cb : Fin h → ℂ) (ca : good → Fin h → ℂ)
    (zb za : Fin h → ℂ) : LiftPairing.PairTest h d R :=
  fun A l r F G' => ∃ hi : good,
    DisplayColumns.RowOutputs V G W h d R (keep hi) B q m k σ value u c commonTime arcTime
      (sample hi) cb (ca hi) zb za A l r F G' ∧
    (∀ j, Complex.exp (zb j) = cb j) ∧ (∀ j, Complex.exp (za j) = ca hi j)

/-- The ordinary test, including both endpoint logarithms, is available
without choosing the generating row again. -/
theorem DisplayColumns.clockedRowTest.forget [Tangent.Current] {V G W : FI} {h d R : ℕ}
    {B : Scales.Band} {q : Nat.Primes} {m k : ℕ} {σ : ℝ} {value u : ℂˣ}
    {c : ℕ} {commonTime arcTime : ℂ} {good : Prop} {U : good → Type}
    {keep : good → ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A₀ : HodgeData S J),
      (A₀.jets.equationGenerators.α ↪ G.α) → Prop}
    {sample : ∀ hi : good, U hi → ℂ} {cb : Fin h → ℂ} {ca : good → Fin h → ℂ}
    {zb za : Fin h → ℂ} {S : MarkedWires.Shape} {J : Ranks.Hodge h d R}
    {A : HodgeData S J} {l : Location A false} {r : Location A true}
    {F : Extension l} {E : Extension r}
    (test : DisplayColumns.clockedRowTest V G W h d R B q m k σ value u c commonTime arcTime
      (U := U) keep sample cb ca zb za A l r F E) :
    DisplayColumns.clockedTest V G W h d R B q m k σ value u c commonTime arcTime
      (U := U) sample cb ca zb za A l r F E := by
  obtain ⟨hi, row, logs⟩ := test
  exact ⟨hi, row.installed, logs⟩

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
/-- Install both clocks and the two endpoint logarithms while retaining
the given equation embedding at the very same lift. -/
theorem CentralPlan.clocked_row_tests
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
    ∀ (embed : ∀ i hi, (row i hi).chart.equationGenerators.α ↪ T.α),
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
      DisplayColumns.clockedRowTest V₀ T a.W h d R B q m₀ (k i) (σ i)
        (Units.mk0 (τ i β) ((map_ne_zero (τ i)).mpr hβ)) (ramp i) c₀ (τ i θ) (time i)
        (good := good i) (U := fun hi => (row i hi).chart.pointVariables.α)
        (fun hi => Reserved.RowOrigin (row i hi) (embed i hi) d)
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
  obtain ⟨J, step, read⟩ := p.prescribed_retained_rows c closed A left right boundary e π adapt
    av hm support hR a V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free (good := keep) large
    (fun i hi => row i hi.1) (fun i hi => b i hi.1)
    (fun i hi => fixed i hi.1) (fun i hi => embed i hi.1) (fun i hi => delta i hi.1)
    (fun i hi => ordinary i hi.1) (nz.mono fun i test hi => test hi.1)
    χ finish (fun _ _ _ => rfl) τ (fun i hi => full i hi.1) v z₀
    (fun _ => 1) (fun _ _ _ => 0) (fun _ _ => one_ne_zero)
    (fun _ _ _ => by rw [map_zero, smul_zero]) Wb Wa offsets inside
    (geom.mono fun i test hi => test hi.1)
  refine ⟨J, step, ?_⟩
  filter_upwards [large, read, geom] with i hi all geo
  obtain ⟨htime, hu, clock, point⟩ := hi.2 hi.1
  intro x
  obtain ⟨pb, pa, off, _, install⟩ := all x
  obtain ⟨_, _, _, _, η, zero, chart, _⟩ := geo hi.1 x
  have logs := JetChart.paired_endpoint_exp (D := D) (hz := hz) c r coords
    (v i x false).y (v i x true).y
    (fun j => (b i hi.1).point ((row i hi.1).chart.torusAndLie (.inl j))) η zero chart
  obtain ⟨S₀, A₀, g, fixed₀, place, ord, main, arc, hx, τ₀, u, y', L',
    scales, scale, ht, norm, first, second, installed⟩ := (install hi (ramp i) hu clock point).2
  rw [htime] at installed
  exact ⟨pb, pa, off, S₀, A₀, g, fixed₀, place, ord, main, arc, hx, τ₀, u, y', L',
    scales, scale, ht, norm, first, second, hi.1, installed, logs⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
