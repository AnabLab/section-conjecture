import SectionConjecture.LogBound.SeedEstimates.SampledTapePaths
import SectionConjecture.LogBound.SeedEstimates.TapeRows
import SectionConjecture.LogBound.SeedEstimates.RowClocks

/-!
# Both registered lift tests on the sampled paths

The registered compact set gives the two path costs and the two
evaluation identities. Take the finite coordinate tests and offsets
before fixing the retained pairing or any of the samples. Both legs,
the original row, its equation embedding and the clock readings
refer to the same lifted pair.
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

open FlagRealization DigitWindows JointPlan.Centres.PeriodMarking Equations.Jet
open AbelianPanel AGp

attribute [local instance] Clarity.holds Place.field

omit [Tangent.Current] [Module.Finite (Localization.Away U.h) A]
    [Algebra.Etale (Localization.Away U.h) A] in
include level_y overlap in
private theorem spread_entry (i : Fin h) :
    ι (c.entry (.inl i)) =
      algebraMap (Localization.Away U.h) A ((U.atCentre a).y (finCongr dim i)).val := by
  subst h
  symm
  apply overlap
  change algebraMap K ℂ (U.toField hh hinj ((U.atCentre a).y i).val) = _
  rw [U.atCentre_unit, U.toField_algebraMap, c.value]
  exact (level_y i).symm

variable [Nontrivial (M.Cover A)] [Finite (Sol (U.atCentre a).centre.toRingHom A)]
    [StronglyLocallyContractibleSpace B.1.Pt] [ConnectedSpace B.1.Pt]
    {H : Hall} {pass : Pass B.1 H} {Y : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)} {V' : Panel 2 H (Request h (R - 1))}
    {units : Fin h → H.Aˣ} {logs : Fin h → C(H.Mark, ℂ)}
    {hu : ∀ j v, Complex.exp (logs j v) = H.eval v (units j)}
    {G₁ : AGp (Sp H.E)} {E₀ : G₁.VecExt} {Z : E₀.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E₀.total.Lie (AbelianPanel.base H))}
    [ExpTheory] [PreconnectedSpace (G₁.pt (AbelianPanel.base H))]
    {m : G₁.Mark (AbelianPanel.base H) (Fin h)}
    {orig : B.1.Mark} {L₀ : E₀.total.Lie (AbelianPanel.base H)}
    {active : LivePlan (admissible B₀ tests.selection) B}

include level_y level_log hlie hD hF hp overlap

set_option maxHeartbeats 400000 in
/-- Apply on the compact set in the registered window. The conclusion
after the two leg costs is the lift premise for the factorial landings. -/
theorem LegsOn.sampled_lift_tests
    (legs : LegsOn (P := M) (B := tests) c live π onto ι w w' W₀)
    (hz : ∀ x, constantCoeff (F x) = (U.atCentre a).centre x)
    (plan : CentralPlan (admissible B₀ tests.selection) B
      ((tilt (jetSum (R := R) V V') R).pull pass) (shiftedFlag S d R) active)
    (cols : DisplayColumns plan)
    (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (comp : IsCompact W₀)
    (gate : ∀ y ∈ insert orig W₀, B.1.eval y (c.logGate closed) ≠ 0)
    (eval : ∀ v : EmbeddingReturn B.1, v.y ∈ insert orig W₀ →
      plan.evaluate (B.1.eval v.y) = (c.target (B.1.eval v.y)).shift (R : ℤ))
    (std : Standard E₀ Z m.betti (subtractOrigin E₀ L L₀)) (raw : Standard E₀ Z m.betti L)
    (hL : ∀ u, E₀.total.exp (AbelianPanel.base H) (L u) = atMark E₀.total Z u)
    (h₀ : L₀ ∈ E₀.total.latticeQ (AbelianPanel.base H))
    (hb : raw.support = std.support) (basis : std.b = raw.b) (period : std.Ω = raw.Ω)
    (connection : ∀ Δ, (raw.F.P.pull pass).matrix B.1.val Δ = boundaryConnection (S.dlog Δ))
    (left : PolynomialPower std.F.P d V) (right : PolynomialPower Y (R - 1) V')
    (boundary : CommonBoundary hu Y) (coords : ∀ j, B.1.val (pass.ψ (units j)) = S.y j)
    (even : Even h)
    (proj : G₁.Lie (AbelianPanel.base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ))
    (adapt : ∀ v j, (extendBasis (AbelianPanel.base H) std.b).repr v (holomorphic even j) =
      proj (E₀.p.d (AbelianPanel.base H) v) j)
    (av : G₁.AbVar) (hm : m.Integral) (support : std.support = {i : Fin h | i.val < h / 2})
    (hR : 0 < R) :
    ∃ (Z₀ : Finset (Localization.Away M.d)) (ε cost : ℝ)
      (N₀ N₁ : EmbeddingReturn B.1 → BlockFrame live.root.n.α),
      0 < ε ∧ 1 ≤ cost ∧
      (∀ v, (N₀ v).degree = w ∧ (N₁ v).degree = w') ∧
      (∀ v : EmbeddingReturn B.1, v.y ∈ W₀ →
        (N₀ v).tape = live.activeAtMark v ∧ (N₁ v).tape = quiescent (live.root.shot v).H) ∧
      (∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ v : EmbeddingReturn B.1, v.y ∈ W₀ →
        (N₀ v).Bounded K₀ ∧ (N₁ v).Bounded K₀) ∧
    ∃ offsets : Set (Fin h → ℤ), offsets.Finite ∧
    ∀ (Q : LiftPairing (S := Localization.Away M.d) (M.Cover A) k)
      (ν : ℕ → k →+* ℂ) (ultra : Ultrafilter ℕ), ultra.toFilter ≤ atTop →
      (∀ i, Q.arc i = M.zeroPoint) →
      (∀ᶠ i in ultra.toFilter, ∀ x : Sol (U.atCentre a).centre.toRingHom A,
        OverGround B.1 ((ν i).comp (x.toRingHom.comp ι))) →
      (∀ᶠ i in ultra.toFilter, ∀ (u : Sol (U.atCentre a).centre.toRingHom A) (y : B.1.Mark),
        B.1.eval y = (ν i).comp (u.toRingHom.comp ι) →
        E₀.total.exp (AbelianPanel.base H) L₀ = atMark E₀.total Z (pass.lift y)) →
      (∀ᶠ i in atTop, ∀ W : Set (Pt (Localization.Away M.d)),
        (∀ z : Pt (Localization.Away M.d), (∀ x ∈ Z₀, dist (z x) (ν i (M.zeroPoint x)) < ε) → z ∈ W) →
        ∃ f : C(unitInterval, W), (f 0).val.toRingHom = (ν i).comp M.zeroPoint ∧
          (f 1).val.toRingHom = (ν i).comp (Q.common i)) →
    ∀ {rad : Fin h → ℝ},
      (∀ ψ : k →+* ℂ, (∀ l, (World.inf (RingEquiv.refl ℂ)).Converges rad
          (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l))))) ∧
        ∀ x, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (F x))) →
    ∀ {K₀ : Type} [Field K₀] [NumberField K₀]
      (V₀ T₁ : FI) (band : Scales.Band) (q : Nat.Primes) (m₀ : ℕ)
      (β θ : K₀) (hβ : β ≠ 0), θ ≠ 0 → ∀ (c₀ : ℕ), 0 < c₀ →
    ∀ (κ : ℕ → ℕ) (scale : ℕ → ℝ) {good : ℕ → Prop}, (∀ᶠ i in ultra.toFilter, good i) →
    ∀ {sh : MarkedWires.Shape} (row : ∀ i, good i → Reserved.Row sh h R (LiftPairing.place ν i))
      (b₁ : ∀ i hi, Reserved.Sample (row i hi).chart.torusAndLie),
    (∀ i hi, (row i hi).chart.pointVariables = V₀) →
    ∀ (generators : ∀ i hi, (row i hi).chart.equationGenerators = T₁),
    (∀ i hi, (row i hi).chart.displacement = (b₁ i hi).delta) →
    (∀ i hi, (row i hi).chart.ReadOrdinary band (κ i)) →
    (∀ᶠ i in atTop, ∀ hi j, (row i hi).chart.ordinary j ≠ 0) →
    (∀ i hi (x : Q.Γ i) j,
      Q.commonAt i (ν i) x (algebraMap (Localization.Away M.d) (M.Cover A)
        (M.values.coord (finCongr dim j)).val) = ν i ((row i hi).chart.ordinary
          ((row i hi).chart.torusAndLie (.inl j)))) →
    ∀ (τ : ℕ → K₀ →ₐ[ℚ] ℂ) (ramp : ℕ → ℂˣ) (time : ℕ → ℂ),
    (∀ᶠ i in ultra.toFilter, ∀ hi, (b₁ i hi).Clocked (κ i) (scale i) (ramp i) (time i)) →
      (∀ᶠ i in ultra.toFilter, ∀ hi,
        let slots := (row i hi).chart.torusAndLie
        let b₀ := b₁ i hi
        let ψ := ν i
        ∃ (δ : (row i hi).chart.pointVariables.α → PowerSeries ℂ) (t₀ : Unit → ℂ),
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
    ∃ (v : ∀ i, Q.Γ i → Bool → EmbeddingReturn B.1)
      (leg : ∀ i, Q.Γ i → Bool → C(unitInterval, B.1.Mark)),
      let δ := fun i x => offsetAt m hm hL L₀ (pass.lift (leg i x true 0))
      (∀ᶠ i in ultra.toFilter, ∀ x e,
        c.LegCost (D := B) N₀ cost (leg i x e) (v i x e) ∧
        c.LegCost (D := B) N₁ cost (leg i x e) (v i x e)) ∧
      let test : ∀ i, Q.Γ i → LiftPairing.PairTest h d R := fun i x =>
        DisplayColumns.clockedRowTest V₀ T₁ cols.W h d R band q m₀ (κ i) (scale i)
          (Units.mk0 (τ i β) ((map_ne_zero (τ i)).mpr hβ)) (ramp i) c₀ (τ i θ) (time i)
          (good := good i) (U := fun hi => (row i hi).chart.pointVariables.α)
          (fun hi => Reserved.RowOrigin (row i hi)
            (Equiv.cast (congrArg FI.α (generators i hi))).toEmbedding d)
          (fun hi => (b₁ i hi).point)
          (fun j => B.1.eval (v i x false).y (c.entry (.inl j)))
          (fun hi j => (b₁ i hi).point ((row i hi).chart.torusAndLie (.inl j)))
          (fun j => logs j (pass.lift (v i x false).y)) (fun j => logs j (pass.lift (v i x true).y))
      ∃ J : Ranks.Hodge h d R, (J.omitted = 0 ∨ J.omitted = d) ∧
        ∀ᶠ i in ultra.toFilter, ∀ x,
          (v i x false).y ∈ insert orig W₀ ∧ (v i x true).y ∈ insert orig W₀ ∧ δ i x ∈ offsets ∧
          cols.TestedLift V₀ T₁ J band q m₀ pass logs β θ hβ c₀ ν i (κ i) (scale i)
            (v i x false) (v i x true) (δ i x) (test i x) := by
  obtain ⟨offsets, finite, read⟩ :=
    JetChart.tape_rows M ι comp std raw av hm hL h₀ support hb basis period left V' pass c
      (finCongr dim) (spread_entry a dim E level_y c ι overlap)
  obtain ⟨Z₀, ε, cost, N₀, N₁, pos, one, deg, tapes, bound, lift⟩ :=
    LegsOn.sampled_paths a dim E level_y level_log c P hlie hD F hF hp ι overlap M
      legs hz raw hL pass connection
  refine ⟨Z₀, ε, cost, N₀, N₁, pos, one, deg, tapes, bound, offsets, finite, ?_⟩
  intro Q ν ultra free origin ground fixed connect rad conv
    K₀ _ _ V₀ T₁ band q m₀ β θ hβ hθ c₀ hc₀ κ scale good hok sh row b₁
    shape generators disp ordinary nz common τ ramp time clocks arc
  have paths := lift Q ν ultra free origin ground connect conv
    (good := good) (V := fun i hi => (row i hi).chart.pointVariables.α)
    (slot := fun i hi => (row i hi).chart.torusAndLie) b₁ arc
  let paid := fun (_ : ℕ) (v : Bool → EmbeddingReturn B.1) (leg : Bool → C(unitInterval, B.1.Mark)) =>
    ∀ e, c.LegCost (D := B) N₀ cost (leg e) (v e) ∧ c.LegCost (D := B) N₁ cost (leg e) (v e)
  obtain ⟨v, leg, paid', inside, geom⟩ :=
    read Q ν ultra hok origin fixed row b₁ common (c.logGate closed)
      (fun u => plan.evaluate (B.1.eval u.y) = (c.target (B.1.eval u.y)).shift (R : ℤ))
      (fun y hy => gate y (Set.mem_insert_of_mem orig hy))
      (fun u hu => eval u (Set.mem_insert_of_mem orig hu)) (fun i _ => paid i) paths
  obtain ⟨J, omitJ, tested⟩ :=
    plan.clocked_row_tests c closed std left right boundary coords even proj adapt av hm support hR
      cols V₀ T₁ band q m₀ β θ hβ hθ c₀ hc₀ ν κ scale ultra free hok row b₁
      shape (fun i hi => (Equiv.cast (congrArg FI.α (generators i hi))).toEmbedding)
      disp ordinary nz τ ramp time clocks (Γ := Q.Γ) (fun i _ => LiftPairing.fibreNonempty (Q.common i))
      v (fun i x => offsetAt m hm hL L₀ (pass.lift (leg i x true 0))) W₀ W₀ offsets inside geom
  refine ⟨v, leg, paid', J, omitJ, ?_⟩
  filter_upwards [tested] with i test x
  obtain ⟨hb', ha', rest⟩ := test x
  exact ⟨Set.mem_insert_of_mem orig hb', Set.mem_insert_of_mem orig ha', rest⟩

end SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
end SectionConjecture.LogBound
