import SectionConjecture.LogBound.SeedEstimates.RegisteredGate
import SectionConjecture.LogBound.SeedEstimates.RegularOriginMarks
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Specialize the registered gate at all possible ground embeddings

The exponential of each chosen logarithm is common on its fibre.
Only finitely many regular marks and thus finitely many translated
integral panels are needed on this desk.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags Function
open SeedCategory SAV AV Vertical TorusCharts Filter
open AlgebraicGeometry AGp AbelianPanel

universe z v

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D₀ : Desk K}
    {src D : Subtype (principal D₀)} {N : Generators src} {B : Tests N}
    {s : LivePlan (admissible src B.selection) D} {ι : Type} [Finite ι]
    {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Surjective π}
    {h d R : ℕ} {S : FlagData K h} {t : FrameData S d R}
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G₀ : SAV.AbVar k} {n₀ : ℕ} {V : Vertical.Family G₀ n₀} {O : OriginChart G₀}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {sec : V.Normalized O} {P : U.Pullback sec}
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    [Module.Free (Localization.Away P.d) (P.Cover A)]
    [Module.Finite (Localization.Away P.d) (P.Cover A)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover A)]

variable {c : JetChart t D.1} {ι₀ : D.1.A →+* A} {x : D.1.A}
    {closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l)}

variable {H : Hall} {G : AGp (Sp H.E)} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))} {n : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} [ExpTheory]

set_option maxHeartbeats 400000 in
omit [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A] in
/-- Apply to `torsion` and `select` from `spread_reference_origins`.
Each candidate is a valid input of `GateAt.reference_display`. -/
theorem LivePlan.GateAt.regular_origins
    [StronglyLocallyContractibleSpace D.1.Pt] [ConnectedSpace D.1.Pt]
    (gate : LivePlan.GateAt.{z,v} (P := P) (B := B) s Y c closed π onto ι₀ x)
    (L : C(H.Mark, E.total.Lie (AbelianPanel.base H)))
    (hL : ∀ y, E.total.exp (AbelianPanel.base H) (L y) = atMark E.total Z y)
    (r : Pass D.1 H) (ground : D.1.E →+* k) (σ : k →+* ℂ)
    (val : ∀ a, σ (ground a) = a.val)
    {roots : Set (E.total.Lie (AbelianPanel.base H))}
    (torsion : ∀ z ∈ roots, z ∈ E.total.latticeQ (AbelianPanel.base H) ∧
      n • E.total.exp (AbelianPanel.base H) z = 0)
    (select : ∀ ψ : k →+* ℂ, ψ.comp ground = algebraMap D.1.E ℂ →
      ∃ z ∈ roots, (∀ u : Sol U.centre.toRingHom A,
        JetChart.OverGround D.1 (ψ.comp (u.toRingHom.comp ι₀))) ∧
        ∀ (u : Sol U.centre.toRingHom A) (y : D.1.Mark),
          D.1.eval y = ψ.comp (u.toRingHom.comp ι₀) →
          E.total.exp (AbelianPanel.base H) z = atMark E.total Z (r.lift y)) :
    ∃ (u₀ : Sol U.centre.toRingHom A) (J : Type) (_ : Finite J) (_ : Nonempty J)
      (o : J → D.1.Mark),
      (∀ a, D.1.eval (o a) x ≠ 0 ∧ n • E.total.exp (AbelianPanel.base H) (L (r.lift (o a))) = 0) ∧
      ∀ (ν : ℕ → k →+* ℂ) (ultra : Ultrafilter ℕ),
        (∀ᶠ i in ultra.toFilter, (ν i).comp ground = algebraMap D.1.E ℂ) →
        ∃ a : J, ∀ᶠ i in ultra.toFilter,
          D.1.eval (o a) = (ν i).comp (u₀.toRingHom.comp ι₀) ∧
          (∀ u : Sol U.centre.toRingHom A,
            JetChart.OverGround D.1 ((ν i).comp (u.toRingHom.comp ι₀))) ∧
          ∀ (u : Sol U.centre.toRingHom A) (y : D.1.Mark),
            D.1.eval y = (ν i).comp (u.toRingHom.comp ι₀) →
            E.total.exp (AbelianPanel.base H) (L (r.lift (o a))) = atMark E.total Z (r.lift y) := by
  obtain ⟨u₀, _, _⟩ := gate.place
  obtain ⟨J, fin, ne, o, regular, cover⟩ := JetChart.regular_origin_marks (D := D.1)
    L hL r x (fun u : Sol U.centre.toRingHom A => u.toRingHom.comp ι₀)
    u₀ (gate.unit.map u₀.toRingHom).ne_zero
    (fun ψ => ψ.comp ground = algebraMap D.1.E ℂ) ⟨σ, RingHom.ext val⟩ n (by
      intro ψ hψ
      obtain ⟨z, hz, lift, same⟩ := select ψ hψ
      exact ⟨z, (torsion z hz).2, lift, same⟩)
  refine ⟨u₀, J, fin, ne, o, fun a => ⟨(regular a).1, (regular a).2.1⟩, ?_⟩
  intro ν ultra agree
  let : Finite J := fin
  exact Ultrafilter.eventually_exists_iff.mp (agree.mono fun i hi => cover (ν i) hi)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
