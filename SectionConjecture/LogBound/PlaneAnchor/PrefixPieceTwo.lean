import SectionConjecture.LogBound.PlaneAnchor.AdaptedPencil
import SectionConjecture.LogBound.PlaneAnchor.CentralContinuation

/-!
# Prefix II on the actual marked incidence spread

Trperiod, Lemma `lem:gen`, and C2 of #2721. Choose the denominator of the central
frame over the generic chart. Choose the smooth marking and its adjoints only
on the common restriction. Use the same paths for the collapse and the periods.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open Analytic Betti IncidenceSpread PlaneEquation PlaneTest LinkFrame Cell
open PeriodBounds.FlagInterpolation
open GradedPolarizationLaws Filter CurveAnchor Smoothing.CollapseTower
open scoped Topology unitInterval

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d} (r : W.Restriction J)
  {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
  (hq : q.hom = r.z.hom ≫ W.m.hom.hom)
  (hb : ∀ i, IsUnit (eval (r.p.ψ ∘ W.ν i) (form b)))
  (M : r.I.Marked)

local instance : IsNoetherianRing L.P.star.U.H.A :=
  Algebra.FiniteType.isNoetherianRing L.P.star.U.H.E L.P.star.U.H.A

variable [BettiMarkingLaws] [TracePurity] [Purity] [BettiExcision]
  [ArtinKit] [ConnectingMapLaws] [Geo.Comparison] [TopSite.LocalSlice.{0,0}]

include hq hb in
/-- C2.5–6 of #2721 for trperiod, Lemma `lem:gen`.
Cut exteriors at the labelled nodes on the central section
and identify the two normalization branches with the axes of the same node charts.
Use the tree edge at P, `Smoothing.projective_marking` and the basis of the component
to mark the smooth fibre. Only the row type and the integral marking are fixed here.
This needs further decomposition. -/
theorem pencil_lattice [DecidableEq S.o] [DecidableEq S.a] :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
      (m : Marking L.P.star.U.H (Rows S B) (single (model L.coeffsAt).sft) 1), m.Lattice := by
  sorry

/-- C2.16 of #2721 for trperiod, Lemma `lem:gen`.
Use the normalization square and the joining-line contraction
on the same labels. Apply `compare_marking` to their two maps out of the cone.
Keep the pullback identities for every column, including the joining column. -/
theorem central_marking :
    ∃ m₀ : Marking J M.c (single r.I.Z) 1,
      m₀.DefinesArithmeticTransport M.C₀.toArithmeticSystem ∧
      ∀ s k, r.I.SameClass s (M.m.b s k) (m₀.b s k) := by
  sorry

private theorem shifts_constant {U : Hall} {n : Type} [Fintype n] [DecidableEq n]
    (V : Panel 2 U n) : MarkedStrip.ConstantChanges V := by
  intro T _ _ s t e hs ht
  obtain ⟨x⟩ := (inferInstance : Nonempty T)
  refine ⟨V.shift (s x) (t x) (e x), fun y => ?_⟩
  have hc : Continuous fun z => (V.shift (s z) (t z) (e z)).val.map (algebraMap ℚ ℂ) := by
    have hi := Transport.FaceResidue.continuous_inv hs (fun i => (V.P (s i)).isUnit)
    refine (ht.mul hi).congr ?_
    intro i
    change (V.P (t i)).val * (V.P (s i)).val⁻¹ = _
    rw [V.P_eq (s i) (t i) (e i), ← Matrix.coe_units_inv, ← Units.val_mul,
      mul_inv_cancel_right]
    rfl
  ext i j
  exact Transport.FaceResidue.eq_of_continuous_ratCast
    (f := fun z => (V.shift (s z) (t z) (e z)).val i j) (hc.matrix_elem i j) y x

variable [Geo.Extraction] [CohomologyFiberLaws] [MarkedGeneratorLaws]
  [GeometricPeriods.Tin] [GriffithsVariation] [Cell.Frames.PeriodBC]

set_option maxHeartbeats 400000 in
/-- Prefix II of #2920. The excluded divisor precedes the restriction, the
marking and every choice of periods. The curve of the output section is
the same projective model used in the Fermat comparison of piece III. -/
theorem prefix_piece_two (W : S.Source d) (gen : Function.Injective (H.eval s₀)) :
    ∃ a : H.A, H.eval s₀ a ≠ 0 ∧
    ∀ {J : Hall} (r : W.Restriction J), IsUnit (r.p.ψ a) → Complex.I ∈ J.E →
    ∀ {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
      {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft},
      q.hom = r.z.hom ≫ W.m.hom.hom →
      (∀ i, IsUnit (eval (r.p.ψ ∘ W.ν i) (form b))) →
    ∀ (L : PencilFamily y b q) (M : r.I.Marked),
    ∃ (N : FI) (_ : Nonempty N) (Y : Panel 2 J N) (w e : N → ℤ),
      Y.Sound ∧ Moderate Y.P ∧ (∀ t j, (Y.fiber t).W j = std (-w) (-j)) ∧
      (∀ t, (Y.fiber t).F = push (Y.P t).val (std e)) ∧
      (∃ inc : M.C₀.Map Y, inc.Mono) ∧
      ∃ D : PlaneSection L.P Y, D.curve = (model L.coeffsAt).sft := by
  classical
  obtain ⟨a, ha, use⟩ := central_columns W gen
  refine ⟨a, ha, ?_⟩
  intro J r unit hi ι _ y b q hq hb L M
  obtain ⟨B, fin, dec, m, lat⟩ := pencil_lattice r L hq hb
  obtain ⟨m₀, ar, agree⟩ := central_marking r M
  obtain ⟨u⟩ := L.adjoints W.hd m lat
  obtain ⟨V, X, ⟨real⟩, pres, good, tr, grade, _, period⟩ :=
    L.measured_coefficient W.hd m lat u
  have per (s) : (V.P s).val = (L.measured W.hd m lat u).matrix s :=
    real.periods s
  obtain ⟨p, U, A, v, bd, ⟨pin⟩, paths, read⟩ :=
    adapted_pencil_readings r L hq hb M m lat u m₀ agree V per
  obtain ⟨K, hk⟩ := use r unit u.e M (paths J.zero).size
  have raw (s) := hk.raw s p (A s) (paths s) (U (J.loc s)) (read s)
  have hu (x) : IsUnit (U x) := by
    obtain ⟨s, eq⟩ := J.mark_properties.2.1 x
    exact eq ▸ (raw s).2
  have hs : V.Sound := GriffithsVariation.sound L.compat real.frame
  have hgrade (i) : 0 ≤ X.grade i ∧ X.grade i ≤ 1 := by
    have e : X.grade i = if i ∈ regularSet u.e then 1 else 0 := congrFun grade i
    rw [e]
    split <;> decide
  let F : SectionFrame (S := J) (J := L.P.star.U.H)
      (L.P.sectionEdge L.D.ρ L.D.h0 L.D.s) (Rows S B) M.c Unit :=
    ⟨v.ray, v.collapse, 0, 0⟩
  have law : F.CollapseLaw M.C₀ X.toArithmeticSystem :=
    F.collapse_of_sweeps M.C₀ _ L.central L.generic
      (BettiMarkingLaws.sound _ (BettiMarkingLaws.solid L.compat)) m₀ m ar tr
      (fun _ => ⟨_, _, (single r.I.Z).isCart_bc _⟩)
      (fun _ => ⟨_, _, (single (model L.coeffsAt).sft).isCart_bc _⟩)
      pin.pinch pin.matrix pin.sweeps
  let w : Rows S B → ℤ := Sum.elim (fun _ => 2) (Sum.elim (fun _ => 1) (fun _ => 0))
  have smooth : Smooth (model L.coeffsAt).sft.π := L.smooth
  suffices out : ∃ Y : Panel 2 J (Rows S B), Y.Sound ∧ Moderate Y.P ∧
      (∀ t j, (Y.fiber t).W j = std (-w) (-j)) ∧
      (∀ t, (Y.fiber t).F = push (Y.P t).val (std X.grade)) ∧
      (∃ inc : M.C₀.Map Y, inc.Mono) ∧
      ∃ D : PlaneSection L.P Y, D.curve = (model L.coeffsAt).sft by
    obtain ⟨Y, hy⟩ := out
    exact ⟨FI.of (Rows S B), ⟨Sum.inl (.inr ())⟩, Y, w, X.grade, hy⟩
  refine PlaneChart.boundary_panel bd hu hs.cont good pres.2.1 pres.1 hi L.g L.time
    _ m tr pres.2.2.2 hgrade (shifts_constant V) w (Smoothing.logRows_weight p)
    _ M.sound v law K (fun s => (raw s).1) ?_
  intro F C val rows turn
  obtain ⟨inj, zero, eq, Y, hom⟩ := hk.continued C L.D.s (A J.zero) (fun _ => p) A paths
    (fun s => by rw [val]; exact read s) rows turn
  rw [grade]
  exact ⟨⟨Y, K, inj, zero, hom, eq⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
