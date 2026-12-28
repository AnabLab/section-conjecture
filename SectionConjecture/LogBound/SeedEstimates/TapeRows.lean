import SectionConjecture.LogBound.SeedEstimates.TapePair
import SectionConjecture.LogBound.SeedEstimates.TranslatedRetained

/-!
# Retained representatives with their actual outgoing paths

The marked legs can be chosen simultaneously at every lift on a large set.
Their extra estimates travel with the choices. The shift for the arc is
computed at the starting mark of precisely the leg used for the sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open PeriodBounds MarkedSystems FormalFlags GeometricFamilies
open Groups PeriodFlags JointPlan.Centres TorusSamples MvPowerSeries

variable {F : IntermediateField ℚ ℂ} {D : Desk F} {h d R : ℕ}
    {S : FlagData F h} {t : FrameData S d R} {k : Type} [Field k]
    {G₀ : SAV.AbVar k} {n : ℕ}

variable [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {V₀ : Vertical.Family G₀ n} {O : AV.OriginChart G₀} {T : V₀.B k} {τ : Type}
    {U : TorusCharts.ScalarChart (V := V₀) T τ} {sec : V₀.Normalized O}
    (P : U.Pullback sec)
    {C₀ : Type} [CommRing C₀] [Algebra (Localization.Away U.h) C₀]
    [Module.Free (Localization.Away P.d) (P.Cover C₀)]
    [Module.Finite (Localization.Away P.d) (P.Cover C₀)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover C₀)]

open AGp Module AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))} {L₀ : E.total.Lie (base H)}
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)} {V : Panel 2 H (Request h d)}

open Filter

set_option maxHeartbeats 600000 in
/-- Apply the tape comparison once, before selecting a Hodge reference.
The predicate paid retains the two displacement estimates and any
additional restrictions on the initial and final marks. -/
theorem JetChart.tape_rows
    [StronglyLocallyContractibleSpace D.Pt] [ConnectedSpace D.Pt]
    [Finite (Sol U.centre.toRingHom C₀)] (ι : D.A →+* C₀) {W₀ : Set D.Mark} (comp : IsCompact W₀)
    (A : Standard E Z m.betti (subtractOrigin E L L₀)) (B : Standard E Z m.betti L)
    (hg : G.AbVar) (hm : m.Integral)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (h₀ : L₀ ∈ E.total.latticeQ (base H))
    (ha : A.support = {i : Fin h | i.val < h / 2}) (hb : B.support = A.support)
    (basis : A.b = B.b) (period : A.Ω = B.Ω)
    (pow : PolynomialPower A.F.P d V)
    (W : Panel 2 H (Request h (R - 1))) (r : Pass D H)
    (c : JetChart t D) (e : Fin h ≃ τ)
    (coords : ∀ j, ι (c.entry (.inl j)) = algebraMap (Localization.Away U.h) C₀ (U.y (e j)).val) :
    ∃ offsets : Set (Fin h → ℤ), offsets.Finite ∧
    ∀ (Q : LiftPairing (S := Localization.Away P.d) (P.Cover C₀) k)
      (ν : ℕ → k →+* ℂ) (ultra : Ultrafilter ℕ) {good : ℕ → Prop},
      (∀ᶠ i in ultra.toFilter, good i) →
      (∀ i, Q.arc i = P.zeroPoint) →
      (∀ᶠ i in ultra.toFilter, ∀ (u : Sol U.centre.toRingHom C₀) (o : D.Mark),
        D.eval o = (ν i).comp (u.toRingHom.comp ι) →
        E.total.exp (base H) L₀ = atMark E.total Z (r.lift o)) →
    ∀ {sh : MarkedWires.Shape} (row : ∀ i, good i → Reserved.Row sh h R (LiftPairing.place ν i))
      (sample : ∀ i hi, Reserved.Sample (row i hi).chart.torusAndLie),
      (∀ i hi (x : Q.Γ i) j,
        Q.commonAt i (ν i) x (algebraMap (Localization.Away P.d) (P.Cover C₀)
          (P.values.coord (e j)).val) = ν i ((row i hi).chart.ordinary
            ((row i hi).chart.torusAndLie (.inl j)))) →
    ∀ (g : D.A) (flag : EmbeddingReturn D → Prop),
      (∀ u ∈ W₀, D.eval u g ≠ 0) → (∀ v : EmbeddingReturn D, v.y ∈ W₀ → flag v) →
    ∀ (paid : ∀ i, Q.Γ i → (Bool → EmbeddingReturn D) → (Bool → C(unitInterval, D.Mark)) → Prop),
      (∀ᶠ i in ultra.toFilter, ∀ hi x,
        let slots := (row i hi).chart.torusAndLie
        let b := sample i hi
        ∃ (v : Bool → EmbeddingReturn D) (leg : Bool → C(unitInterval, D.Mark))
          (q : Bool → unitInterval → P.Cover C₀ →+* ℂ),
          paid i x v leg ∧ (∀ u, (v u).y ∈ W₀) ∧
          q true 0 = (Q.arcAt i (ν i) x).toRingHom ∧
          (∀ u t, D.eval (leg u t) = (q u t).comp ((P.fromSpread C₀).comp ι)) ∧
          (∀ u, (v u).y = leg u 1) ∧ leg true 0 ∈ W₀ ∧
          (q false 1).comp (algebraMap (Localization.Away P.d) (P.Cover C₀)) = (ν i).comp (Q.common i) ∧
          ((∀ j, (extendBasis (base H) B.b).equivFun
            (L (r.lift (leg true 1)) - L (r.lift (leg true 0))) j = b.point (slots (.inr j)) - 1) ∧
            ∃ η : D.A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = D.eval (leg true 1) ∧
              (∀ j, η (c.entry (.inl j)) = C (b.point (slots (.inl j))) + MvPowerSeries.X j) ∧
              ∀ j l, jetPartial j (b.restored l) = η (c.logEntry j l))) →
    ∃ (v : ∀ i, Q.Γ i → Bool → EmbeddingReturn D)
      (leg : ∀ i, Q.Γ i → Bool → C(unitInterval, D.Mark)),
      let δ := fun i x => offsetAt m hm hL L₀ (r.lift (leg i x true 0))
      (∀ᶠ i in ultra.toFilter, ∀ x, paid i x (v i x) (leg i x)) ∧
      (∀ᶠ i in ultra.toFilter, ∀ x,
        (v i x false).y ∈ W₀ ∧ (v i x true).y ∈ W₀ ∧ δ i x ∈ offsets) ∧
      (∀ᶠ i in ultra.toFilter, ∀ hi x,
        let slots := (row i hi).chart.torusAndLie
        let b := sample i hi
        D.eval (v i x false).y g ≠ 0 ∧ (∀ u, flag (v i x u)) ∧
        ArcSheet R A V W r (v i x true) (δ i x) (fun j => b.point (slots (.inr j)) - 1) ∧
        (∀ j, D.eval (v i x false).y (c.entry (.inl j)) =
          ν i ((row i hi).chart.ordinary (slots (.inl j)))) ∧
        ∃ η : D.A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = D.eval (v i x true).y ∧
          (∀ j, η (c.entry (.inl j)) = C (b.point (slots (.inl j))) + MvPowerSeries.X j) ∧
          ∀ j l, jetPartial j (b.restored l) = η (c.logEntry j l)) := by
  classical
  obtain ⟨offsets, finite, read⟩ := JetChart.retained_tape_pair P ι comp A B hg hm hL h₀ ha hb
    basis period pow W r c e coords
  refine ⟨offsets, finite, ?_⟩
  intro Q ν ultra good hok origin fixed sh row sample common g flag reg flags paid paths
  haveI : Nonempty C(unitInterval, D.Mark) := ⟨ContinuousMap.const _ D.zero⟩
  obtain ⟨S₀, large, get⟩ := eventually_iff_exists_mem.mp paths
  choose! v leg witness using fun i (mem : i ∈ S₀) (hi : good i) (x : Q.Γ i) => get i mem hi x
  refine ⟨v, leg, ?_⟩
  intro δ
  have cost : ∀ᶠ i in ultra.toFilter, ∀ x, paid i x (v i x) (leg i x) := by
    filter_upwards [large, hok] with i mem hi x
    obtain ⟨_, paid', _⟩ := witness i mem hi x
    exact paid'
  refine ⟨cost, ?_, ?_⟩
  · filter_upwards [large, hok, fixed] with i mem hi base₀ x
    obtain ⟨q, _, inside, start, marks, ends, first, above, tape⟩ := witness i mem hi x
    exact ⟨inside false, inside true, (read Q i (ν i) x (origin i) base₀ _ _ q start
      marks ends first above (sample i hi) tape).1⟩
  · filter_upwards [large, fixed] with i mem base₀ hi x
    obtain ⟨q, _, inside, start, marks, ends, first, above, tape⟩ := witness i mem hi x
    obtain ⟨_, sheet, value, restored⟩ := read Q i (ν i) x (origin i) base₀ _ _ q start
      marks ends first above (sample i hi) tape
    exact ⟨reg _ (inside false), fun u => flags _ (inside u), sheet,
      fun j => (value j).trans (common i hi x j), restored⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
