import SectionConjecture.LogBound.PlaneAnchor.AdaptedPencil
import SectionConjecture.LogBound.PlaneAnchor.EdgeSections
import SectionConjecture.LogBound.PlaneAnchor.IncidenceMove
import SectionConjecture.LogBound.PlaneAnchor.NodeBound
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
Every integral marking of the smooth fibre has `(d - 1)(d - 2)` columns, by its adjoint frame.
By `node_bound` there is room for two rows at every node label other than `P`. The remaining
rows are `B`. Only the row type and the integral marking are fixed here. -/
theorem pencil_lattice [DecidableEq S.o] [DecidableEq S.a] :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
      (m : Marking L.P.star.U.H (Rows S B) (single (model L.coeffsAt).sft) 1), m.Lattice := by
  have parts (T : Type) [Fintype T] {k : ℕ} (h : 2 * Fintype.card T ≤ k) :
      Nonempty (Fin k ≃ T ⊕ Fin (k - 2 * Fintype.card T) ⊕ T) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨k, m, lat⟩ : ∃ (k : ℕ)
      (m : Marking L.P.star.U.H (Fin k) (single (model L.coeffsAt).sft) 1), m.Lattice :=
    BettiMarkingLaws.lattice L.P.star.U.H (BettiMarkingLaws.solid L.compat) 1
  obtain ⟨u⟩ := L.adjoints W.hd m lat
  have size : Fintype.card (Fin k) = Fintype.card (Terms (d - 3) ⊕ Terms (d - 3)) :=
    Fintype.card_congr u.e
  rw [Fintype.card_fin, Fintype.card_sum, ← two_mul, twice_card_adjoints d W.hd] at size
  obtain ⟨e⟩ := parts ((S.o ⊕ S.a) ⊕ Unit) (W.node_bound.trans_eq size.symm)
  refine ⟨Fin (k - 2 * Fintype.card ((S.o ⊕ S.a) ⊕ Unit)), inferInstance, inferInstance,
    ⟨fun s => (m.b s).reindex e, fun a j => ?_⟩, fun s => (lat s).reindex e⟩
  obtain ⟨z, hz⟩ := m.flat a (e.symm j)
  exact ⟨z, fun t => (hz t).trans (Module.Basis.reindex_apply (m.b (a t)) e j).symm⟩

omit [Current] [BettiMarkingLaws] [TracePurity] [Purity] [BettiExcision] [ArtinKit]
  [ConnectingMapLaws] [Geo.Comparison] [TopSite.LocalSlice.{0,0}] in
/-- C2.16 of #2721 for trperiod, Lemma `lem:gen`; point 1 of the central comparison (#3475).
The central curve `Z` of the restricted incidence spread is Betti stiff over the whole base.
The incidence data label the two preimages of every node by sections
of the smooth components. Move the two branches locally over the base,
preserving the sections through them. The resulting maps agree after
projection, so the proper quotient inherits local movement. -/
theorem central_stiff : BettiStiff (Cell.single r.I.Z) := by
  let q := (r.z.comp (SFT.Cart.ofIso W.m)).cast (Category.comp_id _)
  have : IsProper r.I.Z.π := MorphismProperty.of_isPullback (P := @IsProper) q.pb
    (inferInstanceAs (IsProper (model W.a).π))
  have : IsProper r.I.J.π := MorphismProperty.of_isPullback (P := @IsProper) r.l.pb
    (show IsProper S.L.π from IsProjective.isProper _)
  have : Smooth r.I.J.π := MorphismProperty.of_isPullback (P := @Smooth) r.l.pb
    (inferInstanceAs (Smooth S.L.π))
  obtain ⟨t, e, bij, lift⟩ := r.edge_sections
  exact r.I.stiff_of_sections t e bij lift

omit [Current] [BettiMarkingLaws] [TracePurity] [Purity] [BettiExcision] [ArtinKit]
  [ConnectingMapLaws] [Geo.Comparison] [TopSite.LocalSlice.{0,0}] in
/-- At the base mark, `onLine` identifies the fibre of the joining line with the line
`JoiningSection.Nodes.line` of the plane. This bijection is continuous on the compact fibre,
so it is a homeomorphism onto the projective line. -/
private theorem joining_homeo :
    Nonempty (r.I.J.pt (J.seat (J.loc J.zero)) ≃ₜ JoiningSection.Nodes.Line) := by
  have key : ∀ (p : Pass J H) (t : H.Mark), p.lift J.zero = t →
      (J.loc J.zero).toRingHom.comp p.ψ = (H.loc t).toRingHom := by
    intro p t hp
    ext a
    rw [← hp, p.loc_lift]
    rfl
  have seat : (Sp.map r.p.ψ).pt (J.seat (J.loc J.zero)) = Sp.pt (H.loc s₀).toRingHom := by
    change (Sp.map r.p.ψ).pt (Sp.pt (J.loc J.zero).toRingHom) = _
    rw [Sp.map_pt, Sp.toRingHom_pt, key r.p s₀ r.atZero]
  obtain ⟨e, he⟩ := W.onLine
  have : IsProper S.L.π := IsProjective.isProper _
  have : CompactSpace (S.L.pt (Sp.pt (H.loc s₀).toRingHom)) := S.L.π.compactSpace_an _
  have hl : Continuous fun l : JoiningSection.Nodes.Line =>
      PSpace.relPt (JoiningSection.Nodes.line l) :=
    ((Scheme.Hom.continuous_pt (PSpace.relSnd (Fin 3) (Sp ℂ))).comp
      continuous_subtype_val).comp ((PSpace.relEmb (Sp ℂ) (Fin.succEmb 2)).an _).continuous
  have emb := hl.isClosedEmbedding
    (PSpace.relPt_injective.comp JoiningSection.Nodes.line_injective)
  have hg : Continuous fun w : S.L.pt (Sp.pt (H.loc s₀).toRingHom) =>
      (model W.a).incl ((W.m.hom.an _) (S.ℓ.an _ w)) :=
    ((Scheme.Hom.continuous_pt (model W.a).j).comp continuous_subtype_val).comp
      ((W.m.hom.an _).continuous.comp (S.ℓ.an _).continuous)
  have hc : Continuous e := by
    rw [emb.isEmbedding.continuous_iff]
    exact hg.congr fun w => he w
  exact ⟨(r.l.ptHomeo seat).trans (hc.homeoOfEquivCompactToT2 (f := e))⟩

omit [Current] [BettiMarkingLaws] [TracePurity] [Purity] [BettiExcision] [ArtinKit]
  [ConnectingMapLaws] [Geo.Comparison] [TopSite.LocalSlice.{0,0}] in
/-- Where the joining line is a projective line, it has no `H¹`, and its `H⁰` comes from
the base: the section `jP` splits the pullback along `t`, and both groups have rank one. -/
private theorem line_classes {K : IncidenceSpread J} {x : (Sp J.A).pt ℂ}
    (φ : K.J.pt x ≃ₜ JoiningSection.Nodes.Line) :
    Function.Surjective (pullB x ℚ 0 (singleMap K.t)) ∧ Subsingleton ((single K.J).HB x ℚ 1) := by
  have proj := Betti.ProjectiveRanks.assembled (Sp.pt (RingHom.id ℂ))
  have : Subsingleton (Betti.cohom ℚ JoiningSection.Nodes.Line 1) :=
    proj.subsingleton (ι := Fin 2) 1 (by simp only [Int.even_iff]; omega)
  have : Subsingleton (Betti.cohom ℚ (K.J.pt x) 1) :=
    (pullH_bijective ℚ ⟨φ.symm, φ.symm.continuous⟩ φ.symm.isHomeomorph 1).injective.subsingleton
  refine ⟨?_, (singleB x ℚ 1 K.J).injective.subsingleton⟩
  have inj : Function.Injective (pullB x ℚ 0 (singleMap K.t)) := by
    refine Function.LeftInverse.injective (g := pullB x ℚ 0 (singleMap K.jP)) fun y => ?_
    rw [ContractAttachment.pullB_comp x ℚ
      (by rw [← Cell.singleMap_comp, K.htP, Cell.singleMap_id]) 0 y,
      ContractAttachment.pullB_id]
  have : Module.Finite ℚ (Betti.cohom ℚ JoiningSection.Nodes.Line 0) := proj.finite (Fin 2) 0
  have : Nonempty ((SFT.base (Sp J.A)).pt x) := ⟨SFT.basePt x⟩
  let eJ := (singleB x ℚ 0 K.J).trans (LinearEquiv.ofBijective (pullH ℚ ⟨φ, φ.continuous⟩ 0)
    (pullH_bijective ℚ _ φ.isHomeomorph 0)).symm
  let eT := (singleB x ℚ 0 (SFT.base (Sp J.A))).trans (Betti.constEquiv _ ℚ ℚ).symm
  have : Module.Finite ℚ ((single K.J).HB x ℚ 0) := Module.Finite.equiv eJ.symm
  have : Module.Finite ℚ ((single (SFT.base (Sp J.A))).HB x ℚ 0) := Module.Finite.equiv eT.symm
  have hJ : Module.finrank ℚ ((single K.J).HB x ℚ 0) = 1 := by
    rw [eJ.finrank_eq, proj.finrank (Fin 2) 0]
    simp
  have hT : Module.finrank ℚ ((single (SFT.base (Sp J.A))).HB x ℚ 0) = 1 := by
    rw [eT.finrank_eq, Module.finrank_self]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hT.trans hJ.symm)).mp inj

set_option linter.unusedSectionVars false in
/-- C2.16 of #2721 for trperiod, Lemma `lem:gen`.
Use the normalization square and the joining-line contraction
on the same labels. Apply `compare_marking` to their two maps out of the cone.
Keep the pullback identities for every column, including the joining column. -/
theorem central_marking :
    ∃ m₀ : Marking J M.c (single r.I.Z) 1,
      m₀.DefinesArithmeticTransport M.C₀.toArithmeticSystem ∧
      ∀ s k, r.I.SameClass s (M.m.b s k) (m₀.b s k) := by
  obtain ⟨h, k, sq, -, bij⟩ := r.I.incidence
  have : Smooth r.I.J.π := r.l.smooth_π
  have : IsProjective r.I.J.π := IsProjective.of_isPullback r.l.pb inferInstance
  have hW : BettiStiff (Cell.cone r.I.map) := by
    refine BettiMarkingLaws.solid (GradedPolarizationLaws.compact _ ?_ ?_)
    · rintro ((((i | i) | i) | i) | (i | i))
      · exact inferInstanceAs (Smooth r.I.O.π)
      · exact inferInstanceAs (Smooth r.I.A.π)
      · exact inferInstanceAs (Smooth (𝟙 (Sp J.A)))
      · exact inferInstanceAs (Smooth (𝟙 (Sp J.A)))
      · exact inferInstanceAs (Smooth r.I.C.π)
      · exact inferInstanceAs (Smooth r.I.J.π)
    · rintro ((((i | i) | i) | i) | (i | i))
      · exact inferInstanceAs (IsProjective r.I.O.π)
      · exact inferInstanceAs (IsProjective r.I.A.π)
      · exact inferInstanceAs (IsProjective (𝟙 (Sp J.A)))
      · exact inferInstanceAs (IsProjective (𝟙 (Sp J.A)))
      · exact inferInstanceAs (IsProjective r.I.C.π)
      · exact inferInstanceAs (IsProjective r.I.J.π)
  have hX : Compatible (Cell.cone r.I.cone) := by
    refine GradedPolarizationLaws.compact _ ?_ ?_
    · rintro (((i | i) | i) | i)
      · exact inferInstanceAs (Smooth r.I.O.π)
      · exact inferInstanceAs (Smooth r.I.A.π)
      · exact inferInstanceAs (Smooth (𝟙 (Sp J.A)))
      · exact inferInstanceAs (Smooth r.I.C.π)
    · rintro (((i | i) | i) | i)
      · exact inferInstanceAs (IsProjective r.I.O.π)
      · exact inferInstanceAs (IsProjective r.I.A.π)
      · exact inferInstanceAs (IsProjective (𝟙 (Sp J.A)))
      · exact inferInstanceAs (IsProjective r.I.C.π)
  obtain ⟨φ⟩ := joining_homeo r
  obtain ⟨surj, line⟩ := line_classes φ
  obtain ⟨w, m₀, -, ar, pull⟩ := compare_marking _ _ hW hX (central_stiff r) M.frame J.zero
    ((bij (J.seat (J.loc J.zero)) ℚ).2 surj line) (bij (J.seat (J.loc J.zero)) ℚ).1
  refine ⟨m₀, ar, fun s i => ?_⟩
  exact ⟨h, k, sq, (pull s i).1.trans (pull s i).2.symm⟩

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
  have hs : V.Sound :=
    GriffithsVariation.sound (L.measured W.hd m lat u).compat real.frame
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
