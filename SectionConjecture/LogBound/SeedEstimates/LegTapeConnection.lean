import SectionConjecture.LogBound.SeedEstimates.RegisteredLegs
import SectionConjecture.LogBound.SeedEstimates.TapeLevel

/-!
# From the two registered paths to the ordinary and displaced tape

Use a connecting path on the common side and the sampled radial path
on the arc side. On each side the other base path is constant. The
estimate and the reading use the same lift of the sampled radial path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound
namespace SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV Vertical InverseChart FormalExtension MvPowerSeries
open TorusCharts PeriodFlags TorusExpansion TorusExpansion.ComplexGraph
open TorusSamples JointPlan.Centres
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.RankCircuits.EC
open AlgebraicGeometry GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open Groups FormalFlags Transport Period OrdinaryTree WireSide
open AGp (extendBasis)
open Cell (single)

variable {k σ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {O : OriginChart G} {n : ℕ} {W : Vertical.Universal G n}
    {s : W.family.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
    {U : ScalarOpen W.family} {T : W.family.B k} (a : U.At T)
    {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [Algebra k K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}

variable {h d R : ℕ} {K₁ : IntermediateField ℚ ℂ} {Pd : Desk K₁ → Prop} {B B₀ : Subtype Pd}
    [Tangent.Current] {gen : Generators B₀} {tests : Tests gen} {r : ℕ} {e : b.J ⊕ Fin n ≃ Fin r}
    {D : Module.Basis (Fin r) k W.E.total.ratLie} {lie : Fin r ↪ σ ⊕ Fin n}
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    (dim : h = n + (Vertical.model G).dim) (E : Fin r ≃ Fin h)
    {S : FlagData K₁ h} {t : FrameData S d R}
    (level_y : ∀ i, (S.y i).val = algebraMap K ℂ
      (((U.flagData hh hinj (D.reindex (E.trans (finCongr dim)))).inArity dim).y i))
    (level_log : ∀ i j, (S.dlog (S.δ i) j).val = algebraMap K ℂ
      (((U.flagData hh hinj (D.reindex (E.trans (finCongr dim)))).inArity dim).dlog
        (((U.flagData hh hinj (D.reindex (E.trans (finCongr dim)))).inArity dim).δ i) j))
    (c : JetChart t B.1) (P : Primitive s e)
    (hlie : ∀ i, lie i = Sum.map b.index id (e.symm i)) (hD : CompatibleFrame s e D)
    (F : (Localization.Away U.h) →ₐ[k] MvPowerSeries (Fin h) k)
    (hF : ∀ i, F ((U.atCentre a).y (finCongr dim i)).val =
      C ((U.atCentre a).centre ((U.atCentre a).y (finCongr dim i)).val) + MvPowerSeries.X i)
    {p : Fin r → MvPowerSeries (Fin h) k}
    (hp : Presents s e p (W.family.map F
      ((U.atCentre a).fullPoint - W.family.map (Algebra.ofId k _) T)))
    (ι : B.1.A →+* A)
    (overlap : ∀ x y, algebraMap K ℂ (U.toField hh hinj x) = (B.1.val y).val →
      algebraMap (Localization.Away U.h) A x = ι y)

attribute [local instance] atCentreAlgebra

variable (M : (U.atCentre a).Pullback s)
    [Module.Free (Localization.Away M.d) (M.Cover A)]
    [Module.Finite (Localization.Away M.d) (M.Cover A)]
    [Algebra.Etale (Localization.Away M.d) (M.Cover A)]
    {N : Type} [Finite N] {π : MvPolynomial N ℚ →+* B.1.A}
    {onto : Function.Surjective π} {live : LivePlan (admissible B₀ tests.selection) B}
    {w w' : live.root.n.α → ℤ} {W₀ : Set B.1.Mark}

local notation "Pt" => Sol (algebraMap ℤ ℂ)

include level_y level_log hlie hD hF hp overlap

set_option maxHeartbeats 400000 in
/-- The final conjunction in `JetChart.tape_rows`, with both frame costs
retained. The neighbourhood tests are chosen before the sample. -/
theorem LegsOn.tape_paths
    (legs : LegsOn (P := M) (B := tests) c live π onto ι w w' W₀)
    (hz : ∀ x, constantCoeff (F x) = (U.atCentre a).centre x)
    {H : Hall} {Y : AGp (Sp H.E)} {E₀ : Y.VecExt}
    {Z : E₀.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E₀.total.Lie (AbelianPanel.base H))}
    {basis : Module.Basis (Fin h) ℚ ((single Y.alg).HB (AbelianPanel.base H) ℚ 1)}
    (std : AbelianPanel.Standard E₀ Z basis L)
    (hL : ∀ m, E₀.total.exp (AbelianPanel.base H) (L m) = AbelianPanel.atMark E₀.total Z m)
    (r₀ : Pass B.1 H)
    (row : ∀ Δ, (std.F.P.pull r₀).matrix B.1.val Δ = boundaryConnection (S.dlog Δ)) :
    ∃ (Z₀ : Finset (Localization.Away M.d)) (ε cost : ℝ)
      (N₀ N₁ : EmbeddingReturn B.1 → BlockFrame live.root.n.α),
      0 < ε ∧ 1 ≤ cost ∧
      (∀ v, (N₀ v).degree = w ∧ (N₁ v).degree = w') ∧
      (∀ v : EmbeddingReturn B.1, v.y ∈ W₀ →
        (N₀ v).tape = live.activeAtMark v ∧ (N₁ v).tape = quiescent (live.root.shot v).H) ∧
      (∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ v : EmbeddingReturn B.1, v.y ∈ W₀ →
        (N₀ v).Bounded K₀ ∧ (N₁ v).Bounded K₀) ∧
    ∀ ψ : k →+* ℂ,
      (∀ x : Sol (U.atCentre a).centre.toRingHom A, OverGround B.1 (ψ.comp (x.toRingHom.comp ι))) →
      ∃ V₀ : Set (Pt (Localization.Away M.d)), IsOpen V₀ ∧
      (∀ z : Pt (Localization.Away M.d), (∀ x ∈ Z₀, dist (z x) (ψ (M.zeroPoint x)) < ε) → z ∈ V₀) ∧
    ∀ (Q : LiftPairing (S := Localization.Away M.d) (M.Cover A) k) (i : ℕ) (x : Q.Γ i),
      Q.arc i = M.zeroPoint →
    ∀ (common arc : C(unitInterval, V₀)),
      (common 0).val.toRingHom = ψ.comp M.zeroPoint →
      (common 1).val.toRingHom = ψ.comp (Q.common i) →
      (arc 0).val.toRingHom = ψ.comp M.zeroPoint →
    ∀ {V : Type} {slots : (Fin h ⊕ Fin h) ↪ V} (b₀ : Reserved.Sample slots)
      (δ : V → PowerSeries ℂ) (t₀ : Unit → ℂ) {rad : Fin h → ℝ},
      (∀ l, (World.inf (RingEquiv.refl ℂ)).Converges rad
        (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l))))) →
      (∀ x, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (F x))) →
      b₀.log = shiftedLog δ slots (fun l => MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l)))) t₀ →
      (∀ v, (fun j => (arc v).val ((M.values.reindex (finCongr dim)).coord j).val -
        ψ ((M.values.reindex (finCongr dim)).atOrigin j)) ∈
        (World.inf (RingEquiv.refl ℂ)).disc rad) →
      (∀ j, (arc 1).val ((M.values.reindex (finCongr dim)).coord j).val = b₀.point (slots (.inl j))) →
      (∀ j, b₀.point (slots (.inl j)) = ψ ((M.values.reindex (finCongr dim)).atOrigin j) +
        TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl j))) →
      (∀ j, b₀.point (slots (.inr j)) - 1 = TorusExpansion.ComplexGraph.value δ t₀ (slots (.inr j))) →
    ∃ (v : Bool → EmbeddingReturn B.1) (leg : Bool → C(unitInterval, B.1.Mark))
      (q : Bool → unitInterval → M.Cover A →+* ℂ),
      (∀ e, c.LegCost (D := B) N₀ cost (leg e) (v e) ∧
        c.LegCost (D := B) N₁ cost (leg e) (v e)) ∧
      (∀ e, (v e).y ∈ W₀) ∧
      q true 0 = (Q.arcAt i ψ x).toRingHom ∧
      (∀ e v, B.1.eval (leg e v) = (q e v).comp ((M.fromSpread A).comp ι)) ∧
      (∀ e, (v e).y = leg e 1) ∧ leg true 0 ∈ W₀ ∧
      (q false 1).comp (algebraMap (Localization.Away M.d) (M.Cover A)) = ψ.comp (Q.common i) ∧
      ((∀ j, (extendBasis (AbelianPanel.base H) std.b).equivFun
        (L (r₀.lift (leg true 1)) - L (r₀.lift (leg true 0))) j = b₀.point (slots (.inr j)) - 1) ∧
        ∃ η : B.1.A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = B.1.eval (leg true 1) ∧
          (∀ j, η (c.entry (.inl j)) = C (b₀.point (slots (.inl j))) + MvPowerSeries.X j) ∧
          ∀ j l, jetPartial j (b₀.restored l) = η (c.logEntry j l)) := by
  obtain ⟨_, _, _, Z₀, ε, cost, N₀, N₁, pos, one, deg, tapes, bound, lift⟩ := legs
  refine ⟨Z₀, ε, cost, N₀, N₁, pos, one, deg, tapes, bound, ?_⟩
  intro ψ ground
  obtain ⟨V₀, op, near, paths⟩ := lift ψ ground
  refine ⟨V₀, op, near, ?_⟩
  intro Q i x origin common arc start last arc₀ V slots b₀ δ t₀ rad hc hu sample small final point hpnt
  let f (e : Bool) : C(unitInterval, V₀) := if e then ContinuousMap.const _ (arc 0) else common
  let g (e : Bool) : C(unitInterval, V₀) := if e then arc else ContinuousMap.const _ (common 1)
  have hf (e : Bool) : (f e 0).val.toRingHom = ψ.comp M.zeroPoint := by
    cases e
    · exact start
    · exact arc₀
  have hj (e : Bool) : (f e 1).val.toRingHom = ψ.comp (if e then Q.arc i else Q.common i) := by
    cases e
    · exact last
    · rw [origin]
      exact arc₀
  have hg (e : Bool) : (g e 0).val = (f e 1).val := by cases e <;> rfl
  obtain ⟨v, _, leg, q, cq, _, first, ends, marks, inside, paid, _, _⟩ :=
    paths Q i x f g hf hj hg
  refine ⟨v, leg, q, paid, inside, first, fun e v => (marks e v).1,
    fun e => (ends e).2.2, (marks true 0).2.2.2, (marks false 1).2.1.trans last, ?_⟩
  exact marked_tape_level a dim E level_y level_log c P hlie hD F hF hp ι overlap ψ δ hc hu M hz
    std hL r₀ row (leg true) (q true) (cq true) ((Q.pair i x).ofEq origin) first
    (fun t => (marks true t).1) (fun t => (arc t).val.toRingHom) (fun t => (marks true t).2.1)
    b₀ t₀ sample small final point hpnt

end SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
end SectionConjecture.LogBound
