import SectionConjecture.LogBound.SeedEstimates.InstalledAt
import SectionConjecture.LogBound.SeedEstimates.ArcSheet
import SectionConjecture.LogBound.MarkedPivots.PaddedRead

/-!
# Factorial readings with one local determination per lift

The open and absolute periods are fixed before the lifted arc is chosen.
Padding the equation list preserves the ordinary test.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open AbelianPanel (base)
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open Groups PeriodBounds MarkedSystems FormalFlags DigitWindows GeometricFamilies
open AGp Cell Module Matrix PeriodFlags MvPowerSeries JointPlan.Centres Equations.Jet
open JointPlan.Centres.PeriodMarking TorusSamples
open FactorialColumns (onColumns chosenValues)
open scoped Alphabet

attribute [local instance] Clarity.holds

variable {h d R : ℕ}

section

variable {sh : MarkedWires.Shape} {J : Ranks.Hodge h d R}

private theorem factorial_ordinary (T W : FI) (a : HodgeData sh J)
    (ι : a.jets.equationGenerators.α ↪ T.α) {B : Scales.Band} {k : ℕ}
    (read : OrdinaryAt B k R a.jets.ordinary a.jets.ordinaryEquationColumn a.jets.embedding) :
    let A := onColumns T W a ι
    OrdinaryAt B k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding := by
  intro A
  have pos : 0 < (k : ℝ) ^ (B.α + 10 * B.upper) := (abs_nonneg _).trans_lt
    (read.logs ⟨⟨0, a.order_pos⟩, .inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0, Fin.elim0⟩⟩)
  refine MarkedPivots.paddedRead a.jets.ordinary a.jets.ordinaryEquationColumn
    A.jets.ordinaryEquationColumn a.jets.embedding R _ pos ?_ read
  intro j
  by_cases hj : j ∈ Set.range (includeRows a.jets.pointVariables.α ι R)
  · obtain ⟨l, rfl⟩ := hj
    refine Or.inr ⟨a.jets.equationColumns.symm l, ?_⟩
    change A.jets.ordinaryEquationColumn _ =
      Equations.Jet.equations R a.jets.generators (a.jets.equationColumns (a.jets.equationColumns.symm l))
    rw [Equiv.apply_symm_apply]
    exact equations_pad ι a.jets.generators l
  · exact Or.inl (equations_pad_zero ι a.jets.generators hj)

private theorem arc_units (A : HodgeData sh J) (x : Fin h → ℂ) (hx : ∀ i, x i ≠ 0) :
    ∃ y : A.outputVariables.α → ℂˣ, ∀ i, x i = (y (A.endpointSlot i)).val := by
  have inj : Function.Injective A.endpointSlot := by
    intro i j he
    exact Sum.inl.inj (A.jets.torusAndLie.injective (Sum.inl.inj (A.outputCoordinates.injective he)))
  let f := fun j => Units.mk0 (x j) (hx j)
  refine ⟨Function.extend A.endpointSlot f 1, fun i => ?_⟩
  rw [inj.extend_apply]
  rfl

end

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {S : FlagData K h} {t : FrameData S d R}
    {H : Hall} {r : Pass D.1 H} {Y : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}
    {units : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (units j)}
    {G : AGp (Sp H.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))} [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)}

set_option maxHeartbeats 400000 in
/-- Install the two locations without forgetting the input Hodge datum
or the given injection of its equation generators. -/
theorem CentralPlan.prescribed_factorial_at
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (A : AbelianPanel.Standard E Z m.betti L)
    (left : PolynomialPower A.F.P d V) (right : PolynomialPower Y (R - 1) W)
    (boundary : CommonBoundary hz Y) :
    ∀ (a : DisplayColumns p) (v : Bool → EmbeddingReturn D.1),
    D.1.eval (v false).y (c.logGate closed) ≠ 0 →
    (∀ u, p.evaluate (D.1.eval (v u).y) = (c.target (D.1.eval (v u).y)).shift (R : ℤ)) →
    ∀ {U : Type} {slots : (Fin h ⊕ Fin h) ↪ U} (b : Reserved.Sample slots) (z₀ : Fin h → ℤ),
    ArcSheet R A V W r (v true) z₀ (fun j => b.point (slots (.inr j)) - 1) →
    ∀ (e : Even h) (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ)),
    (∀ w j, (extendBasis (base H) A.b).repr w (holomorphic e j) = π (E.p.d (base H) w) j) →
    G.AbVar → ∀ (hm : m.Integral), A.support = {i : Fin h | i.val < h / 2} →
    ∀ (y : G.Lie (base H)) (lower : Bool → Fin h → ℂ) (n : ℕ) (hn : n ≠ 0)
      (torsion : n • G.exp (base H) y = 0),
    let mark := fun u => r.lift (v u).y
    let ℓ := fun j => b.point (slots (.inr j)) - 1
    let paths := AbelianPanel.integralPaths m hm π (E.p.d (base H) (L (mark false))) y lower n hn torsion
    let sampled := (paths.marking e true).translate ((A.Ω⁻¹).valᵀ *ᵥ ℓ)
    ∀ {sh : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A₀ : HodgeData sh J),
    (∀ u, A₀.coefficient u = ((if u then sampled else paths.marking e false).coefficients d).mhs) →
    ∀ (x : A₀.jets.pointVariables.α → ℂ),
    (∀ i, x (A₀.jets.torusAndLie i) = b.point (slots i)) →
    (∀ i, A₀.jets.displacement (A₀.jets.torusAndLie i) = b.delta (slots i)) →
    (∀ j, D.1.eval (v false).y (c.entry (.inl j)) = A₀.jets.common (A₀.jets.torusAndLie (.inl j))) →
    (∀ i, A₀.jets.ordinary i ≠ 0) → (∀ j, b.point (slots (.inl j)) ≠ 0) →
    ∀ (η : D.1.A →+* MvPowerSeries (Fin h) ℂ), constantCoeff.comp η = D.1.eval (v true).y →
    (∀ j, η (c.entry (.inl j)) = C (b.point (slots (.inl j))) + MvPowerSeries.X j) →
    (∀ j l, jetPartial j (b.restored l) = η (c.logEntry j l)) →
    ∀ {K₀ : Type} [Field K₀] [NumberField K₀] {F : Type} [Field F] [CharZero F]
      [Algebra.IsAlgebraic ℚ F] (T : FI) (ι : A₀.jets.equationGenerators.α ↪ T.α)
      (B : Scales.Band) (q : Nat.Primes) (m₀ : ℕ) (β θ : K₀) (hβ : β ≠ 0),
    θ ≠ 0 → ∀ (c₀ : ℕ), 0 < c₀ → ∀ (ν : ℕ → F →+* ℂ)
      (i k : ℕ) (σ : ℝ), A₀.jets.atPlace (LiftPairing.place ν i) →
    OrdinaryAt B k R A₀.jets.ordinary A₀.jets.ordinaryEquationColumn A₀.jets.embedding →
    ∀ τ : K₀ →ₐ[ℚ] ℂ,
    a.TranslatedLift A₀.jets.pointVariables T J B q m₀ r z β θ hβ c₀ ν i k σ (v false) (v true) z₀ ∧
    ∀ u : ℂˣ, ‖u.val‖ = Real.exp (-((k : ℝ) ^ σ)) →
      (‖b.time‖ ≤ Real.exp ((k : ℝ) ^ σ) ∧ ‖b.time⁻¹‖ ≤ Real.exp ((k : ℝ) ^ σ)) →
      (∀ j, x j ≠ 0 ∧ ‖x j‖ ≤ Real.exp ((k : ℝ) ^ σ) ∧ ‖(x j)⁻¹‖ ≤ Real.exp ((k : ℝ) ^ σ)) →
      a.InstalledAt (G := T) A₀ ι B q m₀ r z β θ hβ c₀ ν i k σ
        (v false) (v true) z₀ τ u b.time x
        (fun j => D.1.eval (v false).y (c.entry (.inl j))) (fun j => b.point (slots (.inl j))) := by
  have pair := p.translated_torus_pair_at c closed left right boundary
  intro a v reg eq U slots b z₀ sheet e π adapt av hm support y lower n hn torsion mark ℓ paths sampled
    sh J A₀ coeff x points delta common nz endpoints η zero coord deriv
    K₀ _ _ F _ _ _ T ι B q m₀ β θ hβ hθ c₀ hc₀ ν i k σ place ordinary τ
  let A₁ := onColumns T a.W A₀ ι
  let M := (A.Ω⁻¹).valᵀ
  obtain ⟨L', A', V', eb', eΩ, es, left', row, compare⟩ := sheet
  obtain ⟨inv, mainF, _⟩ := A.integral_flags e π adapt av hm support left
    (mark false) y lower n hn torsion
  obtain ⟨sampleRow, arcF, _⟩ := ArcSheet.arc_flags A A' eb' eΩ es left' (mark true) ℓ row
    e π adapt av hm support (E.p.d (base H) (L (mark false))) y lower n hn torsion
  have flag : (V.fiber (mark false)).F = (A₀.coefficient false).F := by
    rw [coeff false]
    exact mainF
  have flag' : (V'.fiber (mark true)).F = (A₀.coefficient true).F := by
    rw [coeff true]
    exact arcF
  obtain ⟨main, arc, scales, scale, time, timeArc, mainPoint, arcPoint, _, _, _, get⟩ :=
    pair v reg eq z₀ left' compare A₁ b x (fun j => points (.inr j)) delta hc₀ ((map_ne_zero τ).mpr hθ)
      η zero coord deriv ((extendBasis (base H) A.b).equivFun (L (mark false)))
      (fun _ => A.Ω.val) (fun _ => M)
      (A.row (mark false)) sampleRow (fun _ => inv) flag flag'
  have hx : ∀ j, main.point j ≠ 0 := fun j => (map_ne_zero A₀.jets.embedding).mpr (nz j)
  constructor
  · let u := Units.mk0 (Complex.exp ((-((k : ℝ) ^ σ) : ℝ) : ℂ)) (Complex.exp_ne_zero _)
    have norm : ‖u.val‖ = Real.exp (-((k : ℝ) ^ σ)) := by
      change ‖Complex.exp ((-((k : ℝ) ^ σ) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_exp, Complex.ofReal_re]
    let out := chosenValues B q m₀ k main hx (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)) u
    obtain ⟨out', ea⟩ := arc_units A₁ (fun j => b.point (slots (.inl j))) endpoints
    have eb (j : Fin h) : D.1.eval (v false).y (c.entry (.inl j)) = (out (A₁.endpointSlot j)).val :=
      common j
    unfold DisplayColumns.TranslatedLift
    exact ⟨sh, A₀, ι, rfl, place, factorial_ordinary T a.W A₀ ι ordinary,
      main, arc, hx, τ, u, out', A₁.chosenOutputLog out' (fun j => z j (mark true)),
      scales, scale, time, norm, get out out' (.inr 2) (.inr 5) eb ea⟩
  · intro u norm htime bounds
    have ha : ∀ j, arc.point j ≠ 0 := by
      rw [arcPoint]
      exact fun j => (bounds j).1
    let value := Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)
    let out := chosenValues B q m₀ k main hx value u
    let out' := FactorialColumns.terminalValues true
      (FactorialColumns.sampledValues B q m₀ k arc ha value u)
    have eb (j : Fin h) : D.1.eval (v false).y (c.entry (.inl j)) =
        (out (A₁.endpointSlot j)).val := common j
    have ea (j : Fin h) : b.point (slots (.inl j)) = (out' (A₁.endpointSlot j)).val := by
      change b.point (slots (.inl j)) = arc.point (A₁.jets.torusAndLie (.inl j))
      rw [arcPoint]
      exact (points _).symm
    have read := get out out' (.inr 2) (.inr 5) eb ea
    refine ⟨place, factorial_ordinary T a.W A₀ ι ordinary, main, arc, hx, ha,
      scales, scale, time, timeArc, mainPoint, heq_of_eq arcPoint, norm,
      read.1, read.2, eb, ea, htime, ?_⟩
    rw [arcPoint]
    exact fun j => (bounds j).2

set_option maxHeartbeats 400000 in
/-- Read the prescribed coefficient embedding on the fixed regular locus.
For any admissible phased power the second reading uses the full arc tuple. -/
theorem CentralPlan.prescribed_factorial_readings
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (A : AbelianPanel.Standard E Z m.betti L)
    (left : PolynomialPower A.F.P d V) (right : PolynomialPower Y (R - 1) W)
    (boundary : CommonBoundary hz Y) :
    ∀ (a : DisplayColumns p) (v : Bool → EmbeddingReturn D.1),
    D.1.eval (v false).y (c.logGate closed) ≠ 0 →
    (∀ u, p.evaluate (D.1.eval (v u).y) = (c.target (D.1.eval (v u).y)).shift (R : ℤ)) →
    ∀ {U : Type} {slots : (Fin h ⊕ Fin h) ↪ U} (b : Reserved.Sample slots) (z₀ : Fin h → ℤ),
    ArcSheet R A V W r (v true) z₀ (fun j => b.point (slots (.inr j)) - 1) →
    ∀ (e : Even h) (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ)),
    (∀ w j, (extendBasis (base H) A.b).repr w (holomorphic e j) = π (E.p.d (base H) w) j) →
    G.AbVar → ∀ (hm : m.Integral), A.support = {i : Fin h | i.val < h / 2} →
    ∀ (y : G.Lie (base H)) (lower : Bool → Fin h → ℂ) (n : ℕ) (hn : n ≠ 0)
      (torsion : n • G.exp (base H) y = 0),
    let mark := fun u => r.lift (v u).y
    let ℓ := fun j => b.point (slots (.inr j)) - 1
    let paths := AbelianPanel.integralPaths m hm π (E.p.d (base H) (L (mark false))) y lower n hn torsion
    let sampled := (paths.marking e true).translate ((A.Ω⁻¹).valᵀ *ᵥ ℓ)
    ∀ {sh : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A₀ : HodgeData sh J),
    (∀ u, A₀.coefficient u = ((if u then sampled else paths.marking e false).coefficients d).mhs) →
    ∀ (x : A₀.jets.pointVariables.α → ℂ),
    (∀ i, x (A₀.jets.torusAndLie i) = b.point (slots i)) →
    (∀ i, A₀.jets.displacement (A₀.jets.torusAndLie i) = b.delta (slots i)) →
    (∀ j, D.1.eval (v false).y (c.entry (.inl j)) = A₀.jets.common (A₀.jets.torusAndLie (.inl j))) →
    (∀ i, A₀.jets.ordinary i ≠ 0) → (∀ j, b.point (slots (.inl j)) ≠ 0) →
    ∀ (η : D.1.A →+* MvPowerSeries (Fin h) ℂ), constantCoeff.comp η = D.1.eval (v true).y →
    (∀ j, η (c.entry (.inl j)) = C (b.point (slots (.inl j))) + MvPowerSeries.X j) →
    (∀ j l, jetPartial j (b.restored l) = η (c.logEntry j l)) →
    ∀ {K₀ : Type} [Field K₀] [NumberField K₀] {F : Type} [Field F] [CharZero F]
      [Algebra.IsAlgebraic ℚ F] (T : FI) (_ : A₀.jets.equationGenerators.α ↪ T.α)
      (B : Scales.Band) (q : Nat.Primes) (m₀ : ℕ) (β θ : K₀) (hβ : β ≠ 0),
    θ ≠ 0 → ∀ (c₀ : ℕ), 0 < c₀ → ∀ (ν : ℕ → F →+* ℂ)
      (i k : ℕ) (σ : ℝ), A₀.jets.atPlace (LiftPairing.place ν i) →
    OrdinaryAt B k R A₀.jets.ordinary A₀.jets.ordinaryEquationColumn A₀.jets.embedding →
    ∀ τ : K₀ →ₐ[ℚ] ℂ,
    a.TranslatedLift A₀.jets.pointVariables T J B q m₀ r z β θ hβ c₀ ν i k σ (v false) (v true) z₀ ∧
    ∀ u : ℂˣ, ‖u.val‖ = Real.exp (-((k : ℝ) ^ σ)) →
      (‖b.time‖ ≤ Real.exp ((k : ℝ) ^ σ) ∧ ‖b.time⁻¹‖ ≤ Real.exp ((k : ℝ) ^ σ)) →
      (∀ j, x j ≠ 0 ∧ ‖x j‖ ≤ Real.exp ((k : ℝ) ^ σ) ∧ ‖(x j)⁻¹‖ ≤ Real.exp ((k : ℝ) ^ σ)) →
      a.InstalledLift A₀.jets.pointVariables T J B q m₀ r z β θ hβ c₀ ν i k σ
        (v false) (v true) z₀ τ u b.time x
        (fun j => D.1.eval (v false).y (c.entry (.inl j))) (fun j => b.point (slots (.inl j))) := by
  intro a v reg eq U slots b z₀ sheet e π adapt av hm support y lower n hn torsion mark ℓ paths sampled
    sh J A₀ coeff x points delta common nz endpoints η zero coord deriv
    K₀ _ _ F _ _ _ T ι B q m₀ β θ hβ hθ c₀ hc₀ ν i k σ place ordinary τ
  obtain ⟨translated, installed⟩ := p.prescribed_factorial_at c closed A left right boundary
    a v reg eq b z₀ sheet e π adapt av hm support y lower n hn torsion A₀ coeff x points delta
    common nz endpoints η zero coord deriv T ι B q m₀ β θ hβ hθ c₀ hc₀ ν i k σ place ordinary τ
  exact ⟨translated, fun u norm htime bounds =>
    ⟨sh, A₀, ι, rfl, installed u norm htime bounds⟩⟩

set_option maxHeartbeats 400000 in
/-- The chart and the two powers determine the open. The marked return,
arithmetic place, ordinary list and translated arc may all vary afterwards. -/
theorem CentralPlan.translated_factorial_readings
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (A : AbelianPanel.Standard E Z m.betti L)
    (left : PolynomialPower A.F.P d V) (right : PolynomialPower Y (R - 1) W)
    (boundary : CommonBoundary hz Y) :
    ∃ g : D.1.A, g ≠ 0 ∧ ∀ (a : DisplayColumns p) (v : Bool → EmbeddingReturn D.1),
    D.1.eval (v false).y g ≠ 0 →
    (∀ u, p.evaluate (D.1.eval (v u).y) = (c.target (D.1.eval (v u).y)).shift (R : ℤ)) →
    ∀ {U : Type} {slots : (Fin h ⊕ Fin h) ↪ U} (b : Reserved.Sample slots) (z₀ : Fin h → ℤ),
    ArcSheet R A V W r (v true) z₀ (fun j => b.point (slots (.inr j)) - 1) →
    ∀ (e : Even h) (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ)),
    (∀ w j, (extendBasis (base H) A.b).repr w (holomorphic e j) = π (E.p.d (base H) w) j) →
    G.AbVar → ∀ (hm : m.Integral), A.support = {i : Fin h | i.val < h / 2} →
    ∀ (y : G.Lie (base H)) (lower : Bool → Fin h → ℂ) (n : ℕ) (hn : n ≠ 0)
      (torsion : n • G.exp (base H) y = 0),
    let mark := fun u => r.lift (v u).y
    let ℓ := fun j => b.point (slots (.inr j)) - 1
    let paths := AbelianPanel.integralPaths m hm π (E.p.d (base H) (L (mark false))) y lower n hn torsion
    let sampled := (paths.marking e true).translate ((A.Ω⁻¹).valᵀ *ᵥ ℓ)
    ∀ {sh : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A₀ : HodgeData sh J),
    (∀ u, A₀.coefficient u = ((if u then sampled else paths.marking e false).coefficients d).mhs) →
    ∀ (x : A₀.jets.pointVariables.α → ℂ),
    (∀ i, x (A₀.jets.torusAndLie i) = b.point (slots i)) →
    (∀ i, A₀.jets.displacement (A₀.jets.torusAndLie i) = b.delta (slots i)) →
    (∀ j, D.1.eval (v false).y (c.entry (.inl j)) = A₀.jets.common (A₀.jets.torusAndLie (.inl j))) →
    (∀ i, A₀.jets.ordinary i ≠ 0) → (∀ j, b.point (slots (.inl j)) ≠ 0) →
    ∀ (η : D.1.A →+* MvPowerSeries (Fin h) ℂ), constantCoeff.comp η = D.1.eval (v true).y →
    (∀ j, η (c.entry (.inl j)) = C (b.point (slots (.inl j))) + MvPowerSeries.X j) →
    (∀ j l, jetPartial j (b.restored l) = η (c.logEntry j l)) →
    ∀ {K₀ : Type} [Field K₀] [NumberField K₀] {F : Type} [Field F] [CharZero F]
      [Algebra.IsAlgebraic ℚ F] (T : FI) (_ : A₀.jets.equationGenerators.α ↪ T.α)
      (B : Scales.Band) (q : Nat.Primes) (m₀ : ℕ) (β θ : K₀) (hβ : β ≠ 0),
    θ ≠ 0 → ∀ (c₀ : ℕ), 0 < c₀ → ∀ (ν : ℕ → F →+* ℂ)
      (i k : ℕ) (σ : ℝ), A₀.jets.atPlace (LiftPairing.place ν i) →
    OrdinaryAt B k R A₀.jets.ordinary A₀.jets.ordinaryEquationColumn A₀.jets.embedding →
    a.TranslatedLift A₀.jets.pointVariables T J B q m₀ r z β θ hβ c₀ ν i k σ (v false) (v true) z₀ := by
  refine ⟨c.logGate closed, c.logGate_ne closed, ?_⟩
  intro a v reg eq U slots b z₀ sheet e π adapt av hm support y lower n hn torsion mark ℓ paths sampled
    sh J A₀ coeff x points delta common nz endpoints η zero coord deriv
    K₀ _ _ F _ _ _ T ι B q m₀ β θ hβ hθ c₀ hc₀ ν i k σ place ordinary
  exact (p.prescribed_factorial_readings c closed A left right boundary a v reg eq b z₀ sheet
    e π adapt av hm support y lower n hn torsion A₀ coeff x points delta common nz endpoints η
    zero coord deriv T ι B q m₀ β θ hβ hθ c₀ hc₀ ν i k σ place ordinary
    (IsAlgClosed.lift (R := ℚ) (S := K₀) (M := ℂ))).1

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
