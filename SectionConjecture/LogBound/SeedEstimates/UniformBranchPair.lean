import SectionConjecture.LogBound.SeedEstimates.BranchVelocity
import SectionConjecture.LogBound.SeedEstimates.UniformTorusPair

/-!
# Uniform moving readings along a selected branch

The open precedes the Hodge data and the chosen sample. The endpoint
and the logarithmic derivatives are read on the same branch of the
live table. The base coordinates specialize to `actualValues r` when
the pullback is `r.P` and the dimension equality is `chart_arity`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix PeriodFlags MvPowerSeries JointPlan.Centres Equations.Jet
open SAV AV Vertical InverseChart FormalExtension
open TorusCharts TorusExpansion TorusExpansion.ComplexGraph TorusSamples
open OAI.NumberTheory.RankCircuits.EC
open FactorialColumns (torusAt)

attribute [local instance] JetChart.atCentreAlgebra

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {W₀ : Vertical.Universal G n}
    {U : ScalarOpen W₀.family}
    {K : IntermediateField ℚ ℂ} [Algebra k K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}
    [Tangent.Current] {P : Desk K → Prop} {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {h d R m : ℕ} {D₀ : Module.Basis (Fin m) k W₀.E.total.ratLie}
    (dim : h = n + (Vertical.model G).dim) (E : Fin m ≃ Fin h)
    {t : FrameData ((U.flagData hh hinj (D₀.reindex (E.trans (finCongr dim)))).inArity dim) d R}

variable {H : Hall} {r : Pass D.1 H} {X Y : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}
    {units : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (units j)}

set_option maxHeartbeats 400000 in
theorem CentralPlan.uniform_branch_pair
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r)
      (shiftedFlag ((U.flagData hh hinj (D₀.reindex (E.trans (finCongr dim)))).inArity dim) d R) s)
    (c : JetChart t D.1)
    (closed : let S := (U.flagData hh hinj (D₀.reindex (E.trans (finCongr dim)))).inArity dim
              ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (left : PolynomialPower X d V) (right : PolynomialPower Y (R - 1) W)
    (boundary : CommonBoundary hz Y) :
    ∃ g : D.1.A, g ≠ 0 ∧ ∀ (v : Bool → EmbeddingReturn D.1),
    D.1.eval (v false).y g ≠ 0 →
    (∀ u, p.evaluate (D.1.eval (v u).y) = (c.target (D.1.eval (v u).y)).shift (R : ℤ)) →
    ∀ {sh : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A : HodgeData sh J),
    ∀ {T : Type} {slots : (Fin h ⊕ Fin h) ↪ T} (b : Reserved.Sample slots)
      (x : A.jets.pointVariables.α → ℂ),
    (∀ l, x (A.jets.torusAndLie (.inr l)) = b.point (slots (.inr l))) →
    (∀ i, A.jets.displacement (A.jets.torusAndLie i) = b.delta (slots i)) →
    ∀ {a : ℕ}, 0 < a → ∀ {θ : ℂ}, θ ≠ 0 →
    ∀ {O : OriginChart G} {sec : W₀.family.Normalized O} {σ : Type} {u : σ → O.R}
      {par : Parameters O.origin u} {e : par.J ⊕ Fin n ≃ Fin m} {lie : Fin m ↪ σ ⊕ Fin n}
      {T₀ : W₀.family.B k} (a₀ : U.At T₀) (P₀ : Primitive sec e)
      (F : Localization.Away U.h →ₐ[k] MvPowerSeries (Fin h) k)
      {w : Fin m → MvPowerSeries (Fin h) k}
      {B : Type} [CommRing B] [Algebra (Localization.Away U.h) B]
      [Algebra.Etale (Localization.Away U.h) B] (ι : D.1.A →+* B)
      (M : (U.atCentre a₀).Pullback sec)
      [Module.Free (Localization.Away M.d) (M.Cover B)]
      [Module.Finite (Localization.Away M.d) (M.Cover B)]
      [Algebra.Etale (Localization.Away M.d) (M.Cover B)]
      {N : Type} [Finite N] (π : MvPolynomial N ℚ →+* D.1.A) (onto : Function.Surjective π)
      (L : LiftPairing (S := Localization.Away M.d) (M.Cover B) k) (i : ℕ) (x₀ : L.Γ i)
      (ψ : k →+* ℂ) (δ : T → PowerSeries ℂ) (t₀ : Unit → ℂ)
      {β : unitInterval → Localization.Away M.d →+* ℂ} {rad : Fin h → ℝ},
    (∀ j, lie j = Sum.map par.index id (e.symm j)) → CompatibleFrame sec e D₀ →
    (∀ j, F ((U.atCentre a₀).y (finCongr dim j)).val =
      C ((U.atCentre a₀).centre ((U.atCentre a₀).y (finCongr dim j)).val) + MvPowerSeries.X j) →
    (∀ q, constantCoeff (F q) = (U.atCentre a₀).centre q) →
    Presents sec e w (W₀.family.map F
      ((U.atCentre a₀).fullPoint - W₀.family.map (Algebra.ofId k _) T₀)) →
    (∀ q y, U.toField hh hinj q = D.1.val y → algebraMap (Localization.Away U.h) B q = ι y) →
    (∀ l, (World.inf (RingEquiv.refl ℂ)).Converges rad
      (MvPowerSeries.map ψ (P₀.chartLog u w (lie (E.symm l))))) →
    (∀ q, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (F q))) →
    L.arc i = M.zeroPoint →
    (s.table π onto).Branch (RingHom.id (M.Cover B)) ((M.fromSpread B).comp ι)
      (L.arcAt i ψ x₀).toRingHom β (v true) →
    b.log = shiftedLog δ slots
      (fun l => MvPowerSeries.map ψ (P₀.chartLog u w (lie (E.symm l)))) t₀ →
    (∀ t, (fun j => β t ((M.values.reindex (finCongr dim)).coord j).val -
      ψ ((M.values.reindex (finCongr dim)).atOrigin j)) ∈ (World.inf (RingEquiv.refl ℂ)).disc rad) →
    (∀ j, β 1 ((M.values.reindex (finCongr dim)).coord j).val = b.point (slots (.inl j))) →
    (∀ j, b.point (slots (.inl j)) = ψ ((M.values.reindex (finCongr dim)).atOrigin j) +
      TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl j))) →
    ∀ (ℓ : Fin h → ℂ) (Ω inv : Bool → Matrix (Fin h) (Fin h) ℂ),
    ((X.P (r.lift (v false).y)).val = Matrix.fromBlocks 1 (Matrix.of fun _ j => ℓ j) 0 (Ω false)) →
    ((X.P (r.lift (v true).y)).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => b.point (slots (.inr j)) - 1) 0 (Ω true)) →
    (∀ u, (Ω u)ᵀ * inv u = 1) →
    (∀ u, (V.fiber (r.lift (v u).y)).F = (A.coefficient u).F) →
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
        p.ReadsAt (v true) (torusAt arc tatePeriodUnit y'
          (A.chosenOutputLog y' (fun j => z j (r.lift (v true).y))) u f) := by
  obtain ⟨g, hg, read⟩ := p.uniform_torus_pair c closed left right boundary
  refine ⟨g, hg, ?_⟩
  intro v reg eq sh J A T slots b x hx hd a ha θ hθ
  intro O sec σ u par e lie T₀ a₀ P₀ F w B _ _ _ ι M _ _ _ N _ π onto L i x₀ ψ δ t₀ β rad
  intro hlie hD hF hzero hp overlap hc hu origin br sample small last point
  obtain ⟨η, atZero, chart, deriv, _⟩ :=
    JetChart.branch_velocity a₀ dim E c P₀ hlie hD F hF hp ι overlap ψ δ hc hu M hzero
      s π onto L i x₀ origin (v true) br b t₀ sample small last point
  exact read v reg eq A b x hx hd ha hθ η atZero chart deriv

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
