import SectionConjecture.LogBound.SeedEstimates.UniformTorusPair
import SectionConjecture.LogBound.SeedEstimates.TranslatedExpansion

/-!
# The common reading and the locally split arc

The principal open is chosen before the arc determination. Only the
Betti coordinates on that side are translated, with the very same
substitution for the entire family of output units.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix PeriodFlags MvPowerSeries JointPlan.Centres Equations.Jet
open FlagInterpolation (push)

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {h d R : ℕ} {S : FlagData K h} {t : FrameData S d R}

variable {H : Hall} {r : Pass D.1 H} {X Y : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}
    {units : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (units j)}

open TorusSamples JointPlan.Centres.Restriction.Basis

open FactorialColumns (torusAt rampAt)

/-- This desk test is fixed before choosing any of the periods, the lifted
marks or the change of origin. -/
def JetChart.logGate {D₀ : Desk K} (c : JetChart t D₀)
    (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l)) : D₀.A :=
  (c.logs_on_open closed).choose

theorem JetChart.logGate_ne {D₀ : Desk K} (c : JetChart t D₀)
    (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l)) :
    c.logGate closed ≠ 0 :=
  (c.logs_on_open closed).choose_spec.1

set_option maxHeartbeats 400000 in
/-- Prescribe both normalized logarithms from the marked panel and
retain the inverse periods and log jets of the sampled arc. -/
theorem CentralPlan.translated_torus_pair_at
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (left : PolynomialPower X d V) (right : PolynomialPower Y (R - 1) W)
    (boundary : CommonBoundary hz Y) :
    ∀ (v : Bool → EmbeddingReturn D.1),
    D.1.eval (v false).y (c.logGate closed) ≠ 0 →
    (∀ u, p.evaluate (D.1.eval (v u).y) = (c.target (D.1.eval (v u).y)).shift (R : ℤ)) →
    ∀ {X' : Panel 2 H (Unit ⊕ Fin h)} {V' : Panel 2 H (Request h d)}
      (z₀ : Fin h → ℤ) (_ : PolynomialPower X' d V'),
    (let B := quotientGL R (translateGL d z₀)
     let U := (tilt (jetSum (R := R) V W) R).pull r
     let U' := (tilt (jetSum (R := R) V' W) R).pull r
     (∀ F : ModuleFlag ℂ (Ix h d R),
       push B.val (push (U.P (v true).y).val F) = push (U'.P (v true).y).val F) ∧
     push B.val (quiescent ((v true).shot U).H) = quiescent ((v true).shot U').H) →
    ∀ {sh : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A : HodgeData sh J),
    ∀ {T : Type} {slots : (Fin h ⊕ Fin h) ↪ T} (b : Reserved.Sample slots)
      (x : A.jets.pointVariables.α → ℂ),
    (∀ l, x (A.jets.torusAndLie (.inr l)) = b.point (slots (.inr l))) →
    (∀ i, A.jets.displacement (A.jets.torusAndLie i) = b.delta (slots i)) →
    ∀ {a : ℕ}, 0 < a → ∀ {θ : ℂ}, θ ≠ 0 →
    ∀ (η : D.1.A →+* MvPowerSeries (Fin h) ℂ), constantCoeff.comp η = D.1.eval (v true).y →
    (∀ j, η (c.entry (.inl j)) = C (b.point (slots (.inl j))) + MvPowerSeries.X j) →
    (∀ j l, jetPartial j (b.restored l) = η (c.logEntry j l)) →
    ∀ (ℓ : Fin h → ℂ) (Ω inv : Bool → Matrix (Fin h) (Fin h) ℂ),
    ((X.P (r.lift (v false).y)).val = Matrix.fromBlocks 1 (Matrix.of fun _ j => ℓ j) 0 (Ω false)) →
    ((X'.P (r.lift (v true).y)).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => b.point (slots (.inr j)) - 1) 0 (Ω true)) →
    (∀ u, (Ω u)ᵀ * inv u = 1) →
    (V.fiber (r.lift (v false).y)).F = (A.coefficient false).F →
    (V'.fiber (r.lift (v true).y)).F = (A.coefficient true).F →
    ∃ (main : Location A false) (arc : Location A true),
      main.inputScale = arc.inputScale ∧ main.inputScale = A.scales a ∧
      main.theta = θ ∧ arc.theta = b.time ∧ main.point = A.jets.common ∧ arc.point = x ∧
      main.inversePeriods = inv false ∧ arc.inversePeriods = inv true ∧
      (∀ i j, logJet i (b.restored j) = arc.log i j) ∧
      ∀ (y y' : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α),
        (∀ j, D.1.eval (v false).y (c.entry (.inl j)) = (y (A.endpointSlot j)).val) →
        (∀ j, b.point (slots (.inl j)) = (y' (A.endpointSlot j)).val) →
        p.ReadsAt (v false) (torusAt main tatePeriodUnit y
          (A.chosenOutputLog y (fun j => z j (r.lift (v false).y))) u f) ∧
        p.TranslatedAt (translateGL d z₀) (v true) (torusAt arc tatePeriodUnit y'
          (A.chosenOutputLog y' (fun j => z j (r.lift (v true).y))) u f) := by
  have all := (c.logs_on_open closed).choose_spec.2
  intro v reg eq X' V' z₀ left' compare sh J A T slots b x hx hd a ha θ hθ η atZero chart deriv ℓ Ω inv hb ha' hi hV hV'
  obtain ⟨ρ, _, zero, coord, get⟩ := all (D.1.eval (v false).y) reg
  obtain ⟨Z, hz₀, dz⟩ := (get ℓ).exists
  let series : Bool → Fin h → MvPowerSeries (Fin h) ℂ := fun w => if w then b.restored else Z
  obtain ⟨main, arc, scales, scale, tm, ta, pm, pa, im, ia, jm, ja⟩ :=
    exists_primitive_locations A ha hθ b.ne_zero x series inv
      (fun j l => jetPartial j (b.log l)) b.restored_partial
      (fun l => by rw [hx]; exact b.restored_zero l)
      (fun l => by simpa only [hd] using b.arcVelocity l)
  refine ⟨main, arc, scales, scale, tm, ta, pm, pa, im, ia, ja, ?_⟩
  intro y y' u f eb ea
  constructor
  · exact p.readsAt_expansion c _ (eq false) left right boundary main y
      (A.chosenOutputLog y (fun j => z j (r.lift (v false).y)))
      (fun i => rampAt y u f R (i.val + 1)) ρ zero (fun j => by rw [coord, eb])
      (A.chosenOutputLog_endpoint y _) Z dz jm (Ω false)
      (by simpa only [hz₀] using hb) (by rw [im, hi]) hV
  · exact p.translated_expansion c _ (eq true) z₀ compare left' right boundary arc y'
      (A.chosenOutputLog y' (fun j => z j (r.lift (v true).y)))
      (fun i => rampAt y' u f R (i.val + 1)) η atZero (fun j => by rw [chart, ea])
      (A.chosenOutputLog_endpoint y' _) b.restored deriv ja (Ω true)
      (by simpa only [b.restored_zero] using ha') (by rw [ia, hi]) hV'

set_option maxHeartbeats 400000 in
/-- Prescribe both normalized logarithms from the marked panel and
retain the inverse periods and log jets of the sampled arc. -/
theorem CentralPlan.translated_torus_pair
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (left : PolynomialPower X d V) (right : PolynomialPower Y (R - 1) W)
    (boundary : CommonBoundary hz Y) :
    ∃ g : D.1.A, g ≠ 0 ∧ ∀ (v : Bool → EmbeddingReturn D.1),
    D.1.eval (v false).y g ≠ 0 →
    (∀ u, p.evaluate (D.1.eval (v u).y) = (c.target (D.1.eval (v u).y)).shift (R : ℤ)) →
    ∀ {X' : Panel 2 H (Unit ⊕ Fin h)} {V' : Panel 2 H (Request h d)}
      (z₀ : Fin h → ℤ) (_ : PolynomialPower X' d V'),
    (let B := quotientGL R (translateGL d z₀)
     let U := (tilt (jetSum (R := R) V W) R).pull r
     let U' := (tilt (jetSum (R := R) V' W) R).pull r
     (∀ F : ModuleFlag ℂ (Ix h d R),
       push B.val (push (U.P (v true).y).val F) = push (U'.P (v true).y).val F) ∧
     push B.val (quiescent ((v true).shot U).H) = quiescent ((v true).shot U').H) →
    ∀ {sh : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A : HodgeData sh J),
    ∀ {T : Type} {slots : (Fin h ⊕ Fin h) ↪ T} (b : Reserved.Sample slots)
      (x : A.jets.pointVariables.α → ℂ),
    (∀ l, x (A.jets.torusAndLie (.inr l)) = b.point (slots (.inr l))) →
    (∀ i, A.jets.displacement (A.jets.torusAndLie i) = b.delta (slots i)) →
    ∀ {a : ℕ}, 0 < a → ∀ {θ : ℂ}, θ ≠ 0 →
    ∀ (η : D.1.A →+* MvPowerSeries (Fin h) ℂ), constantCoeff.comp η = D.1.eval (v true).y →
    (∀ j, η (c.entry (.inl j)) = C (b.point (slots (.inl j))) + MvPowerSeries.X j) →
    (∀ j l, jetPartial j (b.restored l) = η (c.logEntry j l)) →
    ∀ (ℓ : Fin h → ℂ) (Ω inv : Bool → Matrix (Fin h) (Fin h) ℂ),
    ((X.P (r.lift (v false).y)).val = Matrix.fromBlocks 1 (Matrix.of fun _ j => ℓ j) 0 (Ω false)) →
    ((X'.P (r.lift (v true).y)).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => b.point (slots (.inr j)) - 1) 0 (Ω true)) →
    (∀ u, (Ω u)ᵀ * inv u = 1) →
    (V.fiber (r.lift (v false).y)).F = (A.coefficient false).F →
    (V'.fiber (r.lift (v true).y)).F = (A.coefficient true).F →
    ∃ (main : Location A false) (arc : Location A true),
      main.inputScale = arc.inputScale ∧ main.inputScale = A.scales a ∧
      main.theta = θ ∧ arc.theta = b.time ∧ main.point = A.jets.common ∧ arc.point = x ∧
      main.inversePeriods = inv false ∧ arc.inversePeriods = inv true ∧
      (∀ i j, logJet i (b.restored j) = arc.log i j) ∧
      ∀ (y y' : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α),
        (∀ j, D.1.eval (v false).y (c.entry (.inl j)) = (y (A.endpointSlot j)).val) →
        (∀ j, b.point (slots (.inl j)) = (y' (A.endpointSlot j)).val) →
        p.ReadsAt (v false) (torusAt main tatePeriodUnit y
          (A.chosenOutputLog y (fun j => z j (r.lift (v false).y))) u f) ∧
        p.TranslatedAt (translateGL d z₀) (v true) (torusAt arc tatePeriodUnit y'
          (A.chosenOutputLog y' (fun j => z j (r.lift (v true).y))) u f) := by
  exact ⟨c.logGate closed, c.logGate_ne closed,
    p.translated_torus_pair_at c closed left right boundary⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
