import SectionConjecture.LogBound.SeedEstimates.LegTapeConnection

/-!
# Lift both prescribed paths on the retained schedule

The common connector may be chosen as soon as the chart tests are
known. The radial lift uses the actual labelled sample and the same
finite tests. In particular there is no second choice of a path after
computing the tape or the two frame prices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound
namespace SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open Filter Topology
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
/-- Consume the finite-neighbourhood conclusions of the common
connector and the sampled arc. The conclusion is the paid path
premise in the retained tape test. -/
theorem LegsOn.sampled_paths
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
    ∀ (Q : LiftPairing (S := Localization.Away M.d) (M.Cover A) k)
      (ν : ℕ → k →+* ℂ) (ultra : Ultrafilter ℕ), ultra.toFilter ≤ atTop →
      (∀ i, Q.arc i = M.zeroPoint) →
      (∀ᶠ i in ultra.toFilter, ∀ x : Sol (U.atCentre a).centre.toRingHom A,
        OverGround B.1 ((ν i).comp (x.toRingHom.comp ι))) →
      (∀ᶠ i in atTop, ∀ W : Set (Pt (Localization.Away M.d)),
        (∀ z : Pt (Localization.Away M.d), (∀ x ∈ Z₀, dist (z x) (ν i (M.zeroPoint x)) < ε) → z ∈ W) →
        ∃ f : C(unitInterval, W), (f 0).val.toRingHom = (ν i).comp M.zeroPoint ∧
          (f 1).val.toRingHom = (ν i).comp (Q.common i)) →
    ∀ {rad : Fin h → ℝ},
      (∀ ψ : k →+* ℂ, (∀ l, (World.inf (RingEquiv.refl ℂ)).Converges rad
          (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l))))) ∧
        ∀ x, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (F x))) →
    ∀ {good : ℕ → Prop} {V : ∀ i, good i → Type}
      {slot : ∀ i hi, (Fin h ⊕ Fin h) ↪ V i hi}
      (b₁ : ∀ i hi, Reserved.Sample (slot i hi)),
      (∀ᶠ i in ultra.toFilter, ∀ hi,
        let slots := slot i hi
        let b₀ := b₁ i hi
        let ψ := ν i
        ∃ (δ : V i hi → PowerSeries ℂ) (t₀ : Unit → ℂ),
          b₀.log = shiftedLog δ slots (fun l => MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l)))) t₀ ∧
          (∀ j, b₀.point (slots (.inr j)) - 1 = TorusExpansion.ComplexGraph.value δ t₀ (slots (.inr j))) ∧
          ∀ W : Set (Pt (Localization.Away M.d)),
            (∀ z : Pt (Localization.Away M.d),
              (∀ x ∈ Z₀, dist (z x) (ψ (M.zeroPoint x)) < ε) → z ∈ W) →
            ∃ arc : C(unitInterval, W), (arc 0).val.toRingHom = ψ.comp M.zeroPoint ∧
              (∀ v, (fun j => (arc v).val ((M.values.reindex (finCongr dim)).coord j).val -
                ψ ((M.values.reindex (finCongr dim)).atOrigin j)) ∈
                (World.inf (RingEquiv.refl ℂ)).disc rad) ∧
              (∀ j, (arc 1).val ((M.values.reindex (finCongr dim)).coord j).val = b₀.point (slots (.inl j))) ∧
              ∀ j, b₀.point (slots (.inl j)) = ψ ((M.values.reindex (finCongr dim)).atOrigin j) +
                TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl j))) →
    ∀ᶠ i in ultra.toFilter, ∀ hi (x : Q.Γ i),
      let slots := slot i hi
      let b₀ := b₁ i hi
      let ψ := ν i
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
  obtain ⟨Z₀, ε, cost, N₀, N₁, pos, one, deg, tapes, bound, paths⟩ :=
    LegsOn.tape_paths a dim E level_y level_log c P hlie hD F hF hp ι overlap M legs hz std hL r₀ row
  refine ⟨Z₀, ε, cost, N₀, N₁, pos, one, deg, tapes, bound, ?_⟩
  intro Q ν ultra free origin ground common rad conv good V slot b₁ arc
  filter_upwards [ground, common.filter_mono free, arc] with i agree connect radial hi x
  obtain ⟨W₁, _, inside, lift⟩ := paths (ν i) agree
  obtain ⟨f, start, finish⟩ := connect W₁ inside
  obtain ⟨δ, t₀, log, point, path⟩ := radial hi
  obtain ⟨g, start', small, final, displaced⟩ := path W₁ inside
  exact lift Q i x (origin i) f g start finish start' (b₁ i hi) δ t₀
    (conv (ν i)).1 (conv (ν i)).2 log small final displaced point

end SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
end SectionConjecture.LogBound
