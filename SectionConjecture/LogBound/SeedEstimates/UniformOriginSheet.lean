import SectionConjecture.LogBound.SeedEstimates.FiniteOriginOffsets
import SectionConjecture.LogBound.SeedEstimates.LiftedFrameLegs
import SectionConjecture.LogBound.SeedEstimates.OriginSheet

/-!
# The actual marked origin of each outgoing arc

The second leg starts at the paired lift of the zero point. Its starting
mark can depend on the path and the representative. The compact window
contains only finitely many such marks, even allowing all places.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink Availability
open PeriodBounds MarkedSystems FormalFlags GeometricFamilies
open Groups PeriodFlags JointPlan.Centres

variable {K : IntermediateField ℚ ℂ} {D : Desk K}
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G₀ : SAV.AbVar k} {n : ℕ} {U₀ : Vertical.Family G₀ n}
    {O : AV.OriginChart G₀} {T : U₀.B k} {τ : Type}
    {U : TorusCharts.ScalarChart (V := U₀) T τ} {sec : U₀.Normalized O}
    (P : U.Pullback sec)
    {C₀ : Type} [CommRing C₀] [Algebra (Localization.Away U.h) C₀]
    [Module.Free (Localization.Away P.d) (P.Cover C₀)]
    [Module.Finite (Localization.Away P.d) (P.Cover C₀)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover C₀)]

set_option maxHeartbeats 400000 in
/-- The point and evaluation needed at time zero by marked_level_increment.
The input equalities are the true components of lifted_frame_legs. -/
theorem JetChart.paired_arc_origin (ι : D.A →+* C₀) {W : Set D.Mark}
    (Q : LiftPairing (S := Localization.Away P.d) (P.Cover C₀) k) (i : ℕ)
    (ψ : k →+* ℂ) (x : Q.Γ i) (origin : Q.arc i = P.zeroPoint)
    (leg : C(unitInterval, D.Mark)) (q : unitInterval → P.Cover C₀ →+* ℂ)
    (start : q 0 = (Q.arcAt i ψ x).toRingHom)
    (mark : D.eval (leg 0) = (q 0).comp ((P.fromSpread C₀).comp ι))
    (inside : leg 0 ∈ W) :
    let x₀ := (Q.pair i x).ofEq origin
    q 0 = ψ.comp x₀.toRingHom ∧
    D.eval (leg 0) = ψ.comp ((P.fibreEquiv C₀ x₀).toRingHom.comp ι) ∧
    leg 0 ∈ JetChart.originMarks D W (fun a : Sol U.centre.toRingHom C₀ => a.toRingHom.comp ι) := by
  intro x₀
  have first : q 0 = ψ.comp x₀.toRingHom := start
  have point : D.eval (leg 0) = ψ.comp ((P.fibreEquiv C₀ x₀).toRingHom.comp ι) := by
    rw [mark, first] <;> rfl
  exact ⟨first, point, inside, P.fibreEquiv C₀ x₀, ψ, point⟩

open AGp Module Matrix AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {h d R : ℕ} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))} {L₀ : E.total.Lie (base H)}
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)} {V : Panel 2 H (Request h d)}

set_option maxHeartbeats 400000 in
/-- Choose the finite set before the pairing. The displayed integer
vector is computed at the projected starting mark of the very same leg
whose terminal mark supplies the translated reading. -/
theorem JetChart.uniform_origin_sheets
    [StronglyLocallyContractibleSpace D.Pt] [ConnectedSpace D.Pt]
    [Finite (Sol U.centre.toRingHom C₀)] (ι : D.A →+* C₀) {W₀ : Set D.Mark} (comp : IsCompact W₀)
    (A : Standard E Z m.betti (subtractOrigin E L L₀)) (B : Standard E Z m.betti L)
    (hg : G.AbVar) (hm : m.Integral)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (h₀ : L₀ ∈ E.total.latticeQ (base H))
    (ha : A.support = {i : Fin h | i.val < h / 2}) (hb : B.support = A.support)
    (basis : A.b = B.b) (period : A.Ω = B.Ω)
    (pow : PolynomialPower A.F.P d V)
    (W : Panel 2 H (Request h (R - 1))) (r : Pass D H) :
    ∃ offsets : Set (Fin h → ℤ), offsets.Finite ∧
    ∀ (Q : LiftPairing (S := Localization.Away P.d) (P.Cover C₀) k) (i : ℕ)
      (ψ : k →+* ℂ) (x : Q.Γ i) (_ : Q.arc i = P.zeroPoint)
      (leg : C(unitInterval, D.Mark)) (q : unitInterval → P.Cover C₀ →+* ℂ),
      q 0 = (Q.arcAt i ψ x).toRingHom →
      D.eval (leg 0) = (q 0).comp ((P.fromSpread C₀).comp ι) → leg 0 ∈ W₀ →
      let o := r.lift (leg 0)
      let z₀ := offsetAt m hm hL L₀ o
      z₀ ∈ offsets ∧ ∀ (ho : E.total.exp (base H) L₀ = atMark E.total Z o),
        z₀ = originOffset m hm hL o L₀ ho ∧
        ∀ (v : EmbeddingReturn D), v.y = leg 1 →
        ∀ (ℓ : Fin h → ℂ), (∀ j, (extendBasis (base H) B.b).equivFun
          (L (r.lift (leg 1)) - L o) j = ℓ j) → ArcSheet R A V W r v z₀ ℓ := by
  let u := fun a : Sol U.centre.toRingHom C₀ => a.toRingHom.comp ι
  have finite := JetChart.finite_originMarks (D := D) comp u
  refine ⟨originOffsets m hm hL L₀ r (JetChart.originMarks D W₀ u),
    finite_originOffsets m hm hL L₀ r finite, ?_⟩
  intro Q i ψ x origin leg q start mark inside o z₀
  have mem := (JetChart.paired_arc_origin P ι Q i ψ x origin leg q start mark inside).2.2
  refine ⟨⟨leg 0, mem, rfl⟩, fun ho => ⟨offsetAt_eq m hm hL L₀ o ho, ?_⟩⟩
  intro v last ℓ increment
  have changeOrigin : z₀ = originOffset m hm hL o L₀ ho := offsetAt_eq m hm hL L₀ o ho
  rw [changeOrigin]
  exact ArcSheet.of_origin (R := R) A B hg hm hL h₀ ha hb basis period pow W r v o ho ℓ
    (by rw [last]; exact increment)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
