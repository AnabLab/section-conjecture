import SectionConjecture.LogBound.SeedEstimates.ExpansionReadings
import SectionConjecture.LogBound.SeedEstimates.ReturnedLocations

/-!
# The two locations and the moving tests at the chosen return

Take a primitive only at the common point. The arc is the sampled
series with its actual constant terms put back. Its time and point
are kept in the result for the physical comparisons.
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
    {J : Ranks.Hodge h d R} {sh : MarkedWires.Shape}
    {A : HodgeData sh J}

variable {H : Hall} {r : Pass D.1 H} {X Y : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}
    {units : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (units j)}

open TorusSamples

set_option maxHeartbeats 400000 in
theorem CentralPlan.returned_pair
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (left : PolynomialPower X d V) (right : PolynomialPower Y (R - 1) W)
    (boundary : CommonBoundary hz Y) :
    ∃ g : D.1.A, g ≠ 0 ∧ ∀ (v : Bool → EmbeddingReturn D.1),
    D.1.eval (v false).y g ≠ 0 →
    (∀ u, p.evaluate (D.1.eval (v u).y) = (c.target (D.1.eval (v u).y)).shift (R : ℤ)) →
    ∀ {T : Type} {slots : (Fin h ⊕ Fin h) ↪ T} (b : Reserved.Sample slots)
      (x : A.jets.pointVariables.α → ℂ),
    (∀ l, x (A.jets.torusAndLie (.inr l)) = b.point (slots (.inr l))) →
    (∀ i, A.jets.displacement (A.jets.torusAndLie i) = b.delta (slots i)) →
    ∀ {a : ℕ}, 0 < a → ∀ {θ : ℂ}, θ ≠ 0 →
    ∀ (y : Bool → A.outputVariables.α → ℂˣ) (L : Bool → A.outputVariables.α → ℂ)
      (U : Bool → ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ),
    (∀ j, D.1.eval (v false).y (c.entry (.inl j)) = (y false (A.endpointSlot j)).val) →
    (∀ j, b.point (slots (.inl j)) = (y true (A.endpointSlot j)).val) →
    (∀ u j, tatePeriod * L u (A.endpointSlot j) = z j (r.lift (v u).y)) →
    ∀ (η : D.1.A →+* MvPowerSeries (Fin h) ℂ), constantCoeff.comp η = D.1.eval (v true).y →
    (∀ j, η (c.entry (.inl j)) = C (b.point (slots (.inl j))) + MvPowerSeries.X j) →
    (∀ j l, jetPartial j (b.restored l) = η (c.logEntry j l)) →
    ∀ (ℓ : Fin h → ℂ) (Ω inv : Bool → Matrix (Fin h) (Fin h) ℂ),
    ((X.P (r.lift (v false).y)).val = Matrix.fromBlocks 1 (Matrix.of fun _ j => ℓ j) 0 (Ω false)) →
    ((X.P (r.lift (v true).y)).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => b.point (slots (.inr j)) - 1) 0 (Ω true)) →
    (∀ u, (Ω u)ᵀ * inv u = 1) →
    (∀ u, (V.fiber (r.lift (v u).y)).F = (A.coefficient u).F) →
    ∃ (main : Location A false) (arc : Location A true),
      main.inputScale = arc.inputScale ∧ main.inputScale = A.scales a ∧
      main.theta = θ ∧ arc.theta = b.time ∧ main.point = A.jets.common ∧ arc.point = x ∧
      p.ReadsAt (v false) (Extension.ofTorus main tatePeriodUnit (y false) (L false) (U false)) ∧
      p.ReadsAt (v true) (Extension.ofTorus arc tatePeriodUnit (y true) (L true) (U true)) := by
  obtain ⟨g, hg, get⟩ := c.returned_locations (sh := sh) (J := J) closed
  refine ⟨g, hg, ?_⟩
  intro v reg eq T slots b x hx hd a ha θ hθ y L U eb ea logs η atZero chart deriv ℓ Ω inv hb ha' hi hV
  obtain ⟨ρ, zero, coord, chooseLoc⟩ := get (D.1.eval (v false).y) reg
  obtain ⟨Z, main, arc, hz₀, dz, scales, scale, tm, ta, pm, pa, im, ia, jm, ja⟩ :=
    chooseLoc A b x hx hd ha hθ ℓ inv
  refine ⟨main, arc, scales, scale, tm, ta, pm, pa, ?_, ?_⟩
  · exact p.readsAt_expansion c _ (eq false) left right boundary _ _ _ _ ρ zero
      (fun j => by rw [coord, eb]) (logs false) Z dz jm (Ω false)
      (by simpa only [hz₀] using hb) (by rw [im, hi]) (hV false)
  · exact p.readsAt_expansion c _ (eq true) left right boundary _ _ _ _ η atZero
      (fun j => by rw [chart, ea]) (logs true) b.restored deriv ja (Ω true)
      (by simpa only [b.restored_zero] using ha') (by rw [ia, hi]) (hV true)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
