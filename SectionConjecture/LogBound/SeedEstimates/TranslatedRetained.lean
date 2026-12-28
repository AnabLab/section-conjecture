import SectionConjecture.LogBound.SeedEstimates.RowOrigin
import SectionConjecture.LogBound.SeedEstimates.TranslatedFactorial
import SectionConjecture.LogBound.SeedEstimates.BranchCoordinates

/-!
# One reference for all the sampled factorial readings

The sampled Lie values do not depend on the lift. They decide the omitted
step for the translated marking. Use the actual reference selected by the
ultrafilter and keep all representatives over every retained row.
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
/-- Keep the reference and omitted step fixed across all admissible ramps.
The embedding may be prescribed separately on each arithmetic row. -/
theorem CentralPlan.prescribed_retained_rows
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
    ∀ (embed : ∀ i hi, (row i hi).chart.equationGenerators.α ↪ T.α),
    (∀ i hi, (row i hi).chart.displacement = (b i hi).delta) →
    (∀ i hi, (row i hi).chart.ReadOrdinary B (k i)) →
    (∀ᶠ i in atTop, ∀ hi j, (row i hi).chart.ordinary j ≠ 0) →
    ∀ {C₀ : Type} [CommRing C₀] (χ : Fin h → C₀ˣ) (finish : ∀ i, good i → C₀ →+* ℂ),
    (∀ i hi j, finish i hi (χ j).val = (b i hi).point ((row i hi).chart.torusAndLie (.inl j))) →
    ∀ (τ : ℕ → K₀ →ₐ[ℚ] ℂ) {Γ : ℕ → Type}, (∀ i, good i → Nonempty (Γ i)) →
    ∀ (v : ∀ i, Γ i → Bool → EmbeddingReturn D.1) (z₀ : ∀ i, Γ i → Fin h → ℤ) (n : ℕ → ℕ)
      (y : ∀ i, good i → Γ i → G.Lie (base H)), (∀ i, good i → n i ≠ 0) →
    (∀ i hi x, n i • G.exp (base H) (y i hi x) = 0) →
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
      ∀ᶠ i in ultra.toFilter, ∀ x,
        (v i x false).y ∈ Wb ∧ (v i x true).y ∈ Wa ∧ z₀ i x ∈ offsets ∧
        a.TranslatedLift V₀ T J B q m₀ r z β θ hβ c₀ ν i (k i) (σ i)
          (v i x false) (v i x true) (z₀ i x) ∧
        ∀ (hi : good i) (u : ℂˣ), ‖u.val‖ = Real.exp (-((k i : ℝ) ^ σ i)) →
          (‖(b i hi).time‖ ≤ Real.exp ((k i : ℝ) ^ σ i) ∧
            ‖(b i hi).time⁻¹‖ ≤ Real.exp ((k i : ℝ) ^ σ i)) →
          (∀ j, (b i hi).point j ≠ 0 ∧ ‖(b i hi).point j‖ ≤ Real.exp ((k i : ℝ) ^ σ i) ∧
            ‖((b i hi).point j)⁻¹‖ ≤ Real.exp ((k i : ℝ) ^ σ i)) →
          a.InstalledLift V₀ T J B q m₀ r z β θ hβ c₀ ν i (k i) (σ i)
            (v i x false) (v i x true) (z₀ i x) (τ i) u (b i hi).time (b i hi).point
            (fun j => D.1.eval (v i x false).y (c.entry (.inl j)))
            (fun j => (b i hi).point ((row i hi).chart.torusAndLie (.inl j))) ∧
          a.TestedLift V₀ T J B q m₀ r z β θ hβ c₀ ν i (k i) (σ i)
            (v i x false) (v i x true) (z₀ i x)
            (DisplayColumns.RowOutputs V₀ T a.W h d R
              (Reserved.RowOrigin (row i hi) (embed i hi) d)
              B q m₀ (k i) (σ i) (Units.mk0 (τ i β) ((map_ne_zero (τ i)).mpr hβ))
              u c₀ (τ i θ) (b i hi).time (b i hi).point
              (fun j => D.1.eval (v i x false).y (c.entry (.inl j)))
              (fun j => (b i hi).point ((row i hi).chart.torusAndLie (.inl j)))
              (fun j => z j (r.lift (v i x false).y))
              (fun j => z j (r.lift (v i x true).y))) := by
  have read := p.prescribed_factorial_at c closed A left right boundary
  intro a K₀ _ _ F _ _ _ V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free good hok
    sh row b fixed embed delta ordinary nz C₀ _ χ finish last τ Γ full v z₀ n y hn torsion Wb Wa offsets inside geom
  let mark := fun i (x : Γ i) (u : Bool) => r.lift (v i x u).y
  let path := fun i (hi : good i) (x : Γ i) => AbelianPanel.integralPaths m hm π
    (E.p.d (base H) (L (mark i x false))) (y i hi x) 0 (n i) (hn i hi) (torsion i hi x)
  let arc := fun i (hi : good i) (x : Γ i) => ((path i hi x).marking e true).translate
    ((A.Ω⁻¹).valᵀ *ᵥ (fun j => (b i hi).point ((row i hi).chart.torusAndLie (.inr j)) - 1))
  have agree : ∀ᶠ i in ultra.toFilter, ∀ hi x x',
      Reserved.atOrigin (arc i hi x) ↔ Reserved.atOrigin (arc i hi x') := by
    filter_upwards [geom] with i hi
    intro hgood x x'
    have test (u : Γ i) : Reserved.atOrigin (arc i hgood u) ↔
        ∀ j : Fin h, j.val < h / 2 →
          (b i hgood).point ((row i hgood).chart.torusAndLie (.inr j)) - 1 = 0 := by
      obtain ⟨L', A', V', eb, eΩ, es, left', eq, _⟩ := (hi hgood u).2.2.1
      exact (ArcSheet.arc_flags A A' eb eΩ es left' (mark i u true) _ eq e π adapt av hm support
        (E.p.d (base H) (L (mark i u false))) (y i hgood u) 0 (n i) (hn i hgood)
        (torsion i hgood u)).2.2
    exact (test x).trans (test x').symm
  obtain ⟨i, hi, x, step, ref⟩ := Reserved.Row.sampled_reference
    (B := B) (u := fun j => (k j : ℝ)) d ultra hok row (Nat.card V₀.α)
    (fun i hi => by rw [fixed i hi]) full path arc hR agree (Eventually.of_forall ordinary)
  let source := (row i hi).sampled (path i hi x) (arc i hi x)
  refine ⟨source.hodge d 0 0 0 0 0, step, ?_⟩
  filter_upwards [hok, nz.filter_mono free, geom, ref, inside] with j hj nonzero point compare mem
  intro u
  refine ⟨(mem u).1, (mem u).2.1, (mem u).2.2, ?_⟩
  obtain ⟨reg, eq, sheet, common, η, zero, chart, deriv⟩ := point hj u
  obtain ⟨ranks, omitted, place, test⟩ := compare hj u
  let target := (row j hj).sampled (path j hj u) (arc j hj u)
  let A₀ := source.data target d 0 0 0 0 0 ranks omitted hR
  have out := read a (v j u) reg eq (b j hj) (z₀ j u) sheet e π adapt av hm support
    (y j hj u) 0 (n j) (hn j hj)
    (torsion j hj u) A₀ (fun _ => rfl) (b j hj).point (fun _ => rfl)
    (fun l => congrFun (delta j hj) ((row j hj).chart.torusAndLie l)) common (nonzero hj)
    ((b j hj).endpoint_ne_zero (finish j hj) χ (last j hj)) η zero chart deriv
    T (embed j hj) B q m₀ β θ hβ hθ c₀ hc₀ ν j (k j) (σ j) place test (τ j)
  have hv : A₀.jets.pointVariables = V₀ := fixed j hj
  rw [← hv]
  refine ⟨out.1, ?_⟩
  intro _ power norm clock bounds
  have installed := out.2 power norm clock bounds
  have kept : Reserved.RowOrigin (row j hj) (embed j hj) d A₀ (embed j hj) :=
    .sampled source (path j hj u) (arc j hj u) ranks omitted hR
  exact ⟨⟨sh, A₀, embed j hj, rfl, installed⟩,
    DisplayColumns.InstalledAt.row_tested a (Reserved.RowOrigin (row j hj) (embed j hj) d)
      rfl kept installed⟩

set_option maxHeartbeats 400000 in
/-- Keep the reference and omitted step fixed across all admissible ramps.
The embedding may be prescribed separately on each arithmetic row. -/
theorem CentralPlan.prescribed_retained_readings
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
    ∀ {C₀ : Type} [CommRing C₀] (χ : Fin h → C₀ˣ) (finish : ∀ i, good i → C₀ →+* ℂ),
    (∀ i hi j, finish i hi (χ j).val = (b i hi).point ((row i hi).chart.torusAndLie (.inl j))) →
    ∀ (τ : ℕ → K₀ →ₐ[ℚ] ℂ) {Γ : ℕ → Type}, (∀ i, good i → Nonempty (Γ i)) →
    ∀ (v : ∀ i, Γ i → Bool → EmbeddingReturn D.1) (z₀ : ∀ i, Γ i → Fin h → ℤ) (n : ℕ → ℕ)
      (y : ∀ i, good i → Γ i → G.Lie (base H)), (∀ i, good i → n i ≠ 0) →
    (∀ i hi x, n i • G.exp (base H) (y i hi x) = 0) →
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
      ∀ᶠ i in ultra.toFilter, ∀ x,
        (v i x false).y ∈ Wb ∧ (v i x true).y ∈ Wa ∧ z₀ i x ∈ offsets ∧
        a.TranslatedLift V₀ T J B q m₀ r z β θ hβ c₀ ν i (k i) (σ i)
          (v i x false) (v i x true) (z₀ i x) ∧
        ∀ (hi : good i) (u : ℂˣ), ‖u.val‖ = Real.exp (-((k i : ℝ) ^ σ i)) →
          (‖(b i hi).time‖ ≤ Real.exp ((k i : ℝ) ^ σ i) ∧
            ‖(b i hi).time⁻¹‖ ≤ Real.exp ((k i : ℝ) ^ σ i)) →
          (∀ j, (b i hi).point j ≠ 0 ∧ ‖(b i hi).point j‖ ≤ Real.exp ((k i : ℝ) ^ σ i) ∧
            ‖((b i hi).point j)⁻¹‖ ≤ Real.exp ((k i : ℝ) ^ σ i)) →
          a.InstalledLift V₀ T J B q m₀ r z β θ hβ c₀ ν i (k i) (σ i)
            (v i x false) (v i x true) (z₀ i x) (τ i) u (b i hi).time (b i hi).point
            (fun j => D.1.eval (v i x false).y (c.entry (.inl j)))
            (fun j => (b i hi).point ((row i hi).chart.torusAndLie (.inl j))) := by
  intro a K₀ _ _ F _ _ _ V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free good hok
    sh row b fixed embed delta ordinary nz C₀ _ χ finish last τ Γ full v z₀ n y hn torsion Wb Wa offsets inside geom
  obtain ⟨J, step, all⟩ := p.prescribed_retained_rows c closed A left right boundary e π adapt
    av hm support hR a V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free hok row b fixed embed
    delta ordinary nz χ finish last τ full v z₀ n y hn torsion Wb Wa offsets inside geom
  refine ⟨J, step, ?_⟩
  filter_upwards [all] with i batch
  intro x
  obtain ⟨main, arc, off, translated, tested⟩ := batch x
  exact ⟨main, arc, off, translated,
    fun hi u norm clock bounds => (tested hi u norm clock bounds).1⟩

set_option maxHeartbeats 400000 in
/-- The ordinary hypotheses are supplied by `retainedRow_read` and
`retainedRow_nonzero`. The path evaluates units only at its last point.
No comparison between the omitted steps of different lifts is assumed. -/
theorem CentralPlan.translated_retained_readings
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (A : AbelianPanel.Standard E Z m.betti L)
    (left : PolynomialPower A.F.P d V) (right : PolynomialPower Y (R - 1) W)
    (boundary : CommonBoundary hz Y) (e : Even h)
    (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ))
    (adapt : ∀ w j, (extendBasis (base H) A.b).repr w (holomorphic e j) = π (E.p.d (base H) w) j)
    (av : G.AbVar) (hm : m.Integral) (support : A.support = {i : Fin h | i.val < h / 2})
    (hR : 0 < R) :
    ∃ g : D.1.A, g ≠ 0 ∧ ∀ (a : DisplayColumns p)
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
    ∀ {C₀ : Type} [CommRing C₀] (χ : Fin h → C₀ˣ) (finish : ∀ i, good i → C₀ →+* ℂ),
    (∀ i hi j, finish i hi (χ j).val = (b i hi).point ((row i hi).chart.torusAndLie (.inl j))) →
    ∀ {Γ : ℕ → Type}, (∀ i, good i → Nonempty (Γ i)) →
    ∀ (v : ∀ i, Γ i → Bool → EmbeddingReturn D.1) (z₀ : ∀ i, Γ i → Fin h → ℤ) (n : ℕ → ℕ)
      (y : ∀ i, good i → Γ i → G.Lie (base H)), (∀ i, good i → n i ≠ 0) →
    (∀ i hi x, n i • G.exp (base H) (y i hi x) = 0) →
    ∀ (Wb Wa : Set D.1.Mark) (offsets : Set (Fin h → ℤ)),
    (∀ᶠ i in ultra.toFilter, ∀ x,
      (v i x false).y ∈ Wb ∧ (v i x true).y ∈ Wa ∧ z₀ i x ∈ offsets) →
    (∀ᶠ i in ultra.toFilter, ∀ hi x,
      let slots := (row i hi).chart.torusAndLie
      D.1.eval (v i x false).y g ≠ 0 ∧
      (∀ u, p.evaluate (D.1.eval (v i x u).y) = (c.target (D.1.eval (v i x u).y)).shift (R : ℤ)) ∧
      ArcSheet R A V W r (v i x true) (z₀ i x) (fun j => (b i hi).point (slots (.inr j)) - 1) ∧
      (∀ j, D.1.eval (v i x false).y (c.entry (.inl j)) =
        ν i ((row i hi).chart.ordinary (slots (.inl j)))) ∧
      ∃ η : D.1.A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = D.1.eval (v i x true).y ∧
        (∀ j, η (c.entry (.inl j)) = C ((b i hi).point (slots (.inl j))) + MvPowerSeries.X j) ∧
        ∀ j l, jetPartial j ((b i hi).restored l) = η (c.logEntry j l)) →
    ∃ J : Ranks.Hodge h d R, (J.omitted = 0 ∨ J.omitted = d) ∧
      ∀ᶠ i in ultra.toFilter, ∀ x,
        (v i x false).y ∈ Wb ∧ (v i x true).y ∈ Wa ∧ z₀ i x ∈ offsets ∧
        a.TranslatedLift V₀ T J B q m₀ r z β θ hβ c₀ ν i (k i) (σ i)
        (v i x false) (v i x true) (z₀ i x) := by
  refine ⟨c.logGate closed, c.logGate_ne closed, ?_⟩
  intro a K₀ _ _ F _ _ _ V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free good hok
    sh row b fixed embed delta ordinary nz C₀ _ χ finish last Γ full v z₀ n y hn torsion Wb Wa offsets inside geom
  obtain ⟨J, step, read⟩ := p.prescribed_retained_readings c closed A left right boundary e π adapt
    av hm support hR a V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free hok row b fixed embed delta
    ordinary nz χ finish last (fun _ => IsAlgClosed.lift (R := ℚ) (S := K₀) (M := ℂ))
    full v z₀ n y hn torsion Wb Wa offsets inside geom
  refine ⟨J, step, ?_⟩
  filter_upwards [read] with i hi
  intro x
  exact ⟨(hi x).1, (hi x).2.1, (hi x).2.2.1, (hi x).2.2.2.1⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
