import SectionConjecture.LogBound.SeedEstimates.UniformOriginSheet
import SectionConjecture.LogBound.SeedEstimates.BranchCoordinates

/-!
# The two endpoint readings in the level field

Use the regular function equality on the spread for the common leg.
On the arc leg keep the offset computed at its actual starting mark.
The same offset goes into the translated lift and the physical window.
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

section Scalar

open TorusCharts

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] {V₀ : Vertical.Universal G₀ n}
    {U : ScalarOpen V₀.family} {T : V₀.family.B k} (a : U.At T)
    {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [Algebra k K]
    [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}

set_option maxHeartbeats 400000 in
/-- The coordinate part of the tape comparison is independent of the
choice of a primitive and of the sampling radius. -/
theorem JetChart.tape_values (dim : h = n + (Vertical.model G₀).dim)
    (J : Module.Basis (Fin (n + (Vertical.model G₀).dim)) k V₀.E.total.ratLie)
    (level_y : ∀ i, (S.y i).val = algebraMap K ℂ (((U.flagData hh hinj J).inArity dim).y i))
    (c : JetChart t D)
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A] (ι : D.A →+* A)
    (overlap : ∀ x y, algebraMap K ℂ (U.toField hh hinj x) = (D.val y).val →
      algebraMap (Localization.Away U.h) A x = ι y) (j : Fin h) :
    ι (c.entry (.inl j)) = algebraMap (Localization.Away U.h) A
      ((U.atCentre a).y (finCongr dim j)).val := by
  refine (overlap _ _ ?_).symm
  rw [U.atCentre_unit, U.toField_algebraMap, c.value]
  have eq := level_y j
  rw [FlagData.inArity_y] at eq
  exact eq.symm

end Scalar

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

set_option maxHeartbeats 400000 in
/-- Use the outputs of lifted_frame_legs, the fixed-origin evaluation
and marked_tape_level. At the common point the final evaluation of
the base must equal the initial one. No equality of lifts is required. -/
theorem JetChart.retained_tape_pair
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
      (i : ℕ) (ψ : k →+* ℂ) (x : Q.Γ i), Q.arc i = P.zeroPoint →
      (∀ (u : Sol U.centre.toRingHom C₀) (o : D.Mark),
        D.eval o = ψ.comp (u.toRingHom.comp ι) →
        E.total.exp (base H) L₀ = atMark E.total Z (r.lift o)) →
    ∀ (v : Bool → EmbeddingReturn D) (leg : Bool → C(unitInterval, D.Mark))
      (q : Bool → unitInterval → P.Cover C₀ →+* ℂ),
      q true 0 = (Q.arcAt i ψ x).toRingHom →
      (∀ u t, D.eval (leg u t) = (q u t).comp ((P.fromSpread C₀).comp ι)) →
      (∀ u, (v u).y = leg u 1) → leg true 0 ∈ W₀ →
      (q false 1).comp (algebraMap (Localization.Away P.d) (P.Cover C₀)) = ψ.comp (Q.common i) →
    ∀ {I : Type} {slots : (Fin h ⊕ Fin h) ↪ I} (b : Reserved.Sample slots),
      ((∀ j, (extendBasis (base H) B.b).equivFun
        (L (r.lift (leg true 1)) - L (r.lift (leg true 0))) j = b.point (slots (.inr j)) - 1) ∧
        ∃ η : D.A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = D.eval (leg true 1) ∧
          (∀ j, η (c.entry (.inl j)) = C (b.point (slots (.inl j))) + MvPowerSeries.X j) ∧
          ∀ j l, jetPartial j (b.restored l) = η (c.logEntry j l)) →
      let z₀ := offsetAt m hm hL L₀ (r.lift (leg true 0))
      z₀ ∈ offsets ∧
      ArcSheet R A V W r (v true) z₀ (fun j => b.point (slots (.inr j)) - 1) ∧
      (∀ j, D.eval (v false).y (c.entry (.inl j)) = Q.commonAt i ψ x
        (algebraMap (Localization.Away P.d) (P.Cover C₀) (P.values.coord (e j)).val)) ∧
      ∃ η : D.A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = D.eval (v true).y ∧
        (∀ j, η (c.entry (.inl j)) = C (b.point (slots (.inl j))) + MvPowerSeries.X j) ∧
        ∀ j l, jetPartial j (b.restored l) = η (c.logEntry j l) := by
  obtain ⟨offsets, finite, sheets⟩ := JetChart.uniform_origin_sheets P ι comp A B hg hm hL h₀
    ha hb basis period pow W r
  refine ⟨offsets, finite, ?_⟩
  intro Q i ψ x origin fixed v leg q start marks ends inside above I slots b tape z₀
  have read := (JetChart.paired_arc_origin P ι Q i ψ x origin (leg true) (q true)
    start (marks true 0) inside).2.1
  have ho := fixed (P.fibreEquiv C₀ ((Q.pair i x).ofEq origin)) (leg true 0) read
  obtain ⟨mem, sheet⟩ := sheets Q i ψ x origin (leg true) (q true) start (marks true 0) inside
  refine ⟨mem, (sheet ho).2 (v true) (ends true) _ tape.1, ?_, ?_⟩
  · intro j
    rw [ends, marks]
    change q false 1 (P.fromSpread C₀ (ι (c.entry (.inl j)))) = _
    rw [coords, P.fromSpread_apply]
    exact (RingHom.congr_fun above (P.values.coord (e j)).val).trans
      ((Q.commonAt i ψ x).commutes (P.values.coord (e j)).val).symm
  · obtain ⟨η, zero, rest⟩ := tape.2
    exact ⟨η, zero.trans (congrArg D.eval (ends true).symm), rest⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
