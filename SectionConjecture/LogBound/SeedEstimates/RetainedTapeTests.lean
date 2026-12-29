import SectionConjecture.LogBound.SeedEstimates.ClockedTests
import SectionConjecture.LogBound.SeedEstimates.TapeRows

/-!
# Both display tests from one pair of lifts on the translated cover

Choose the finite set of offsets before receiving the rows. The two
paths supply the original logarithm difference and the formal arc
expansion. Both scalar readings then use those actual paths, including
the prescribed time, sample, and cost predicate on the chosen lifts.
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
open AbelianPanel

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

variable {F : Type} [Field F] {G₀ : SAV.AbVar F} {n : ℕ}
    {L₀ : E.total.Lie (base H)}

variable [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {U₀ : Vertical.Family G₀ n} {O : AV.OriginChart G₀} {T₀ : U₀.B F} {ι₁ : Type}
    {U : TorusCharts.ScalarChart (V := U₀) T₀ ι₁} {sec : U₀.Normalized O}
    (pull : U.Pullback sec)
    {C₀ : Type} [CommRing C₀] [Algebra (Localization.Away U.h) C₀]
    [Module.Free (Localization.Away pull.d) (pull.Cover C₀)]
    [Module.Finite (Localization.Away pull.d) (pull.Cover C₀)]
    [Algebra.Etale (Localization.Away pull.d) (pull.Cover C₀)]
    [Nontrivial (pull.Cover C₀)]

set_option maxHeartbeats 400000 in
/-- The cost and the witness for the common and arc tests come from the
same pair of paths. The retained readings use one omitted step. -/
theorem CentralPlan.tape_tests
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    [StronglyLocallyContractibleSpace D.1.Pt] [ConnectedSpace D.1.Pt]
    [Finite (Sol U.centre.toRingHom C₀)] (ι : D.1.A →+* C₀) {W₀ : Set D.1.Mark}
    (comp : IsCompact W₀)
    (reg : ∀ y ∈ W₀, D.1.eval y (c.logGate closed) ≠ 0 ∧
      p.evaluate (D.1.eval y) = (c.target (D.1.eval y)).shift (R : ℤ))
    (A : Standard E Z m.betti (subtractOrigin E L L₀)) (raw : Standard E Z m.betti L)
    (hL : ∀ u, E.total.exp (base H) (L u) = atMark E.total Z u)
    (h₀ : L₀ ∈ E.total.latticeQ (base H))
    (hb : raw.support = A.support) (basis : A.b = raw.b) (period : A.Ω = raw.Ω)
    (entry : Fin h ≃ ι₁)
    (chart : ∀ j, ι (c.entry (.inl j)) = algebraMap (Localization.Away U.h) C₀ (U.y (entry j)).val)
    (left : PolynomialPower A.F.P d V) (right : PolynomialPower Y (R - 1) W)
    (boundary : CommonBoundary hz Y) (coords : ∀ j, D.1.val (r.ψ (units j)) = S.y j) (e : Even h)
    (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ))
    (adapt : ∀ w j, (extendBasis (base H) A.b).repr w (holomorphic e j) = π (E.p.d (base H) w) j)
    (av : G.AbVar) (hm : m.Integral) (support : A.support = {i : Fin h | i.val < h / 2})
    (hR : 0 < R) :
    ∃ offsets : Set (Fin h → ℤ), offsets.Finite ∧
    ∀ (Q : LiftPairing (S := Localization.Away pull.d) (pull.Cover C₀) F)
      (a : DisplayColumns p) {K₀ : Type} [Field K₀] [NumberField K₀]
      (V₀ T : FI) (B : Scales.Band) (q : Nat.Primes) (m₀ : ℕ)
      (β θ : K₀) (hβ : β ≠ 0), θ ≠ 0 → ∀ (c₀ : ℕ), 0 < c₀ →
    ∀ (ν : ℕ → F →+* ℂ) (k : ℕ → ℕ) (σ : ℕ → ℝ) (ultra : Ultrafilter ℕ),
    ultra.toFilter ≤ atTop → ∀ {good : ℕ → Prop}, (∀ᶠ i in ultra.toFilter, good i) →
      (∀ i, Q.arc i = pull.zeroPoint) →
      (∀ᶠ i in ultra.toFilter, ∀ (u : Sol U.centre.toRingHom C₀) (o : D.1.Mark),
        D.1.eval o = (ν i).comp (u.toRingHom.comp ι) →
        E.total.exp (base H) L₀ = atMark E.total Z (r.lift o)) →
    ∀ {sh : MarkedWires.Shape} (row : ∀ i, good i → Reserved.Row sh h R (LiftPairing.place ν i))
      (b : ∀ i hi, Reserved.Sample (row i hi).chart.torusAndLie),
    (∀ i hi, (row i hi).chart.pointVariables = V₀) →
    (∀ i hi, (row i hi).chart.equationGenerators.α ↪ T.α) →
    (∀ i hi, (row i hi).chart.displacement = (b i hi).delta) →
    (∀ i hi, (row i hi).chart.ReadOrdinary B (k i)) →
    (∀ᶠ i in atTop, ∀ hi j, (row i hi).chart.ordinary j ≠ 0) →
    ∀ (τ : ℕ → K₀ →ₐ[ℚ] ℂ) (ramp : ℕ → ℂˣ) (time : ℕ → ℂ),
    (∀ᶠ i in ultra.toFilter, ∀ hi, (b i hi).Clocked (k i) (σ i) (ramp i) (time i)) →
      (∀ i hi (x : Q.Γ i) j,
        Q.commonAt i (ν i) x (algebraMap (Localization.Away pull.d) (pull.Cover C₀)
          (pull.values.coord (entry j)).val) = ν i ((row i hi).chart.ordinary
            ((row i hi).chart.torusAndLie (.inl j)))) →
    ∀ (paid : ∀ i, Q.Γ i → (Bool → EmbeddingReturn D.1) → (Bool → C(unitInterval, D.1.Mark)) → Prop),
      (∀ᶠ i in ultra.toFilter, ∀ hi x,
        let slots := (row i hi).chart.torusAndLie
        let pt := b i hi
        ∃ (v : Bool → EmbeddingReturn D.1) (leg : Bool → C(unitInterval, D.1.Mark))
          (q : Bool → unitInterval → pull.Cover C₀ →+* ℂ),
          paid i x v leg ∧ (∀ u, (v u).y ∈ W₀) ∧
          q true 0 = (Q.arcAt i (ν i) x).toRingHom ∧
          (∀ u t, D.1.eval (leg u t) = (q u t).comp ((pull.fromSpread C₀).comp ι)) ∧
          (∀ u, (v u).y = leg u 1) ∧ leg true 0 ∈ W₀ ∧
          (q false 1).comp (algebraMap (Localization.Away pull.d) (pull.Cover C₀)) = (ν i).comp (Q.common i) ∧
          ((∀ j, (extendBasis (base H) raw.b).equivFun
            (L (r.lift (leg true 1)) - L (r.lift (leg true 0))) j = pt.point (slots (.inr j)) - 1) ∧
            ∃ η : D.1.A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = D.1.eval (leg true 1) ∧
              (∀ j, η (c.entry (.inl j)) = C (pt.point (slots (.inl j))) + MvPowerSeries.X j) ∧
              ∀ j l, jetPartial j (pt.restored l) = η (c.logEntry j l))) →
    ∃ (v : ∀ i, Q.Γ i → Bool → EmbeddingReturn D.1)
      (leg : ∀ i, Q.Γ i → Bool → C(unitInterval, D.1.Mark)),
      let δ := fun i x => offsetAt m hm hL L₀ (r.lift (leg i x true 0))
      (∀ᶠ i in ultra.toFilter, ∀ x, paid i x (v i x) (leg i x)) ∧
    let test : ∀ i, Q.Γ i → LiftPairing.PairTest h d R := fun i x =>
      DisplayColumns.clockedTest V₀ T a.W h d R B q m₀ (k i) (σ i)
        (Units.mk0 (τ i β) ((map_ne_zero (τ i)).mpr hβ)) (ramp i) c₀ (τ i θ) (time i)
        (good := good i) (U := fun hi => (row i hi).chart.pointVariables.α)
        (fun hi => (b i hi).point)
        (fun j => D.1.eval (v i x false).y (c.entry (.inl j)))
        (fun hi j => (b i hi).point ((row i hi).chart.torusAndLie (.inl j)))
        (fun j => z j (r.lift (v i x false).y)) (fun j => z j (r.lift (v i x true).y))
    ∃ J : Ranks.Hodge h d R, (J.omitted = 0 ∨ J.omitted = d) ∧
      ∀ᶠ i in ultra.toFilter, ∀ x,
        (v i x false).y ∈ W₀ ∧ (v i x true).y ∈ W₀ ∧ δ i x ∈ offsets ∧
        a.TestedLift V₀ T J B q m₀ r z β θ hβ c₀ ν i (k i) (σ i)
          (v i x false) (v i x true) (δ i x) (test i x) := by
  obtain ⟨offsets, finite, read⟩ := JetChart.tape_rows pull ι comp A raw av hm hL h₀ support hb
    basis period left W r c entry chart
  refine ⟨offsets, finite, ?_⟩
  intro Q a K₀ _ _ V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free good hok origin fixed
    sh row b shape embed displacement ordinary nz τ ramp time clocks common paid paths
  obtain ⟨v, leg, cost, inside, geom⟩ := read Q ν ultra hok origin fixed row b common
    (c.logGate closed)
    (fun u => p.evaluate (D.1.eval u.y) = (c.target (D.1.eval u.y)).shift (R : ℤ))
    (fun y hy => (reg y hy).1) (fun u hu => (reg _ hu).2) paid paths
  refine ⟨v, leg, cost, ?_⟩
  exact p.clocked_tests c closed A left right boundary coords e π adapt av hm support hR
    a V₀ T B q m₀ β θ hβ hθ c₀ hc₀ ν k σ ultra free hok row b shape embed displacement
    ordinary nz τ ramp time clocks (Γ := Q.Γ) (fun i _ => LiftPairing.fibreNonempty (Q.common i))
    v (fun i x => offsetAt m hm hL L₀ (r.lift (leg i x true 0))) W₀ W₀ offsets inside geom

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
