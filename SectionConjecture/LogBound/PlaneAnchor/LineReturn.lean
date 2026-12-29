import SectionConjecture.LogBound.PlaneAnchor.CentralPrimitive
import SectionConjecture.LogBound.PlaneAnchor.IncidencePlane
import SectionConjecture.LogBound.PlaneAnchor.ContractAttachment
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.CP

/-!
# Closing a return on the finite joining line

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721, only the closing path
on the line changes. The contraction in SameClass kills all of its
closed loops at the given mark. The normalization path and both
endpoints stay fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Analytic Betti Cell PeriodBounds MarkedSystems
open PlaneTest IncidenceSpread

namespace IncidenceSpread

variable {H : Hall} {I : IncidenceSpread H} {s : H.Mark}

local notation "seat₀" => H.seat (H.loc s)

/-- The contracted summand of the comparison factors through a point. -/
theorem SameClass.line_zero {a : (Cell.cone I.cone).HB seat₀ ℚ 1}
    {b : (single I.Z).HB seat₀ ℚ 1} (hab : I.SameClass s a b) :
    pullB seat₀ ℚ 1 (singleMap (I.l ≫ I.π)) b = 0 := by
  obtain ⟨h, k, sq, hab⟩ := hab
  have e₁ : (Cell.plus.inr (single I.C) (single I.J) ≫ inCone I.map) ≫
      coneMap I.map I.cone _ I.contract sq =
      singleMap I.t ≫ singleMap I.P ≫ inCone I.cone := by
    rw [Category.assoc, inCone_coneMap, ← Category.assoc,
      show Cell.plus.inr (single I.C) (single I.J) ≫ I.contract =
        singleMap I.t ≫ singleMap I.P from Cell.plus.inr_desc _ _, Category.assoc]
  have e₂ : (Cell.plus.inr (single I.C) (single I.J) ≫ inCone I.map) ≫
      (coneMap I.map _ _ _ h ≫ coneDesc _ (singleMap I.π) k) = singleMap (I.l ≫ I.π) := by
    rw [Category.assoc, inCone_coneMap_assoc, inCone_desc, Cell.plus.inr_desc_assoc,
      singleMap_comp]
  have hres := congrArg (pullB seat₀ ℚ 1
    (Cell.plus.inr (single I.C) (single I.J) ≫ inCone I.map)) hab
  rw [ContractAttachment.pullB_comp _ ℚ e₁ 1 a, ContractAttachment.pullB_comp _ ℚ e₂ 1 b] at hres
  have : Nonempty ((SFT.base (Sp H.A)).pt seat₀) := ⟨SFT.basePt _⟩
  have : Subsingleton (cohom ℚ ((SFT.base (Sp H.A)).pt seat₀) 1) :=
    Betti.cohom_subsingleton_contractible (by decide)
  have := (singleB seat₀ ℚ 1 (SFT.base (Sp H.A))).injective.subsingleton
  rw [← hres, ← ContractAttachment.pullB_comp seat₀ ℚ (u := singleMap I.t)
    (v := singleMap I.P ≫ inCone I.cone) rfl 1 a,
    show pullB seat₀ ℚ 1 (singleMap I.P ≫ inCone I.cone) a = 0 from Subsingleton.elim _ _,
    map_zero]

/-- Two paths on the line with the same ordered ends give equal readings
after appending either one to the same return on the normalization. -/
theorem SameClass.change_closing {a : (Cell.cone I.cone).HB seat₀ ℚ 1}
    {b : (single I.Z).HB seat₀ ℚ 1} (hab : I.SameClass s a b)
    {x y : I.J.pt seat₀} (q q' : Path x y) {z : I.Z.pt seat₀}
    (u : Path z ((I.l ≫ I.π).an seat₀ x)) (v v' : Path ((I.l ≫ I.π).an seat₀ x) z)
    (hv : ∀ t, v t = (I.l ≫ I.π).an seat₀ (q t))
    (hv' : ∀ t, v' t = (I.l ≫ I.π).an seat₀ (q' t)) :
    loopValue (u.trans v) (singleB seat₀ ℚ 1 I.Z b) =
      loopValue (u.trans v') (singleB seat₀ ℚ 1 I.Z b) := by
  let f := (I.l ≫ I.π).an seat₀
  have zero : loopValue ((q.trans q'.symm).map f.continuous) (singleB seat₀ ℚ 1 I.Z b) = 0 := by
    have hz : singleB seat₀ ℚ 1 I.J (pullB seat₀ ℚ 1 (singleMap (I.l ≫ I.π)) b) = 0 := by
      rw [hab.line_zero, map_zero]
    rw [singleB_pullB, pullH_apply] at hz
    rw [← loopValue_pull f, hz, map_zero]
  obtain ⟨c, hc, he⟩ := Cx.cl_surj (singleB seat₀ ℚ 1 I.Z b)
  rw [← he, loopValue_cl _ hc, Path.map_trans, ← Path.map_symm, pathEval_trans hc,
    pathEval_symm hc, ← sub_eq_add_neg, sub_eq_zero] at zero
  rw [← he, loopValue_cl _ hc, loopValue_cl _ hc, pathEval_trans hc, pathEval_trans hc,
    pathEval_congr (p := v) (q := q.map f.continuous) hv,
    pathEval_congr (p := v') (q := q'.map f.continuous) hv', zero]

/-- A return in the finite chart. The second case closes it by an
analytic path on the affine part of the joining line. -/
def Return.FiniteTrace {view : I.Z.pt seat₀ → (PSpace (Fin 3)).pt ℂ}
    (R : I.Return s view) {z : I.Z.pt seat₀} (γ : Path z z) : Prop :=
  (∀ t, γ t = R.atZ t) ∨
    ∃ (y : I.Z.pt seat₀) (u : Path z y) (v : Path y z) (x : ℝ → ℂ),
      (∀ t, u t = R.atZ t) ∧ AnalyticOnNhd ℝ x Set.univ ∧
      (∀ t : unitInterval, PSpace.Rep (view (v t)) ![0, 1, x t]) ∧ γ = u.trans v

end IncidenceSpread

namespace PlaneSpread.Source

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
    (e : Rows S B ≃ FrameLabels d) (s : J.Mark)

local notation "base₀" => J.seat (J.loc s)
local notation "j₀" => r.I.jP.an base₀ (SFT.basePt _)

/-- The finite part of the line has a continuous inverse in the given
normalization, without choosing a path on the projective line at infinity. -/
private theorem line_parameter (im : ∀ z : Fin 2 → ℂ,
    (∃ w, PSpace.Rep (((r.face e).view s) (((r.I.l ≫ r.I.π).an base₀) w)) ![z 1, 1, z 0]) ↔ z 1 = 0) :
    ∃ j : C(ℂ, r.I.J.pt base₀), ∀ x, PSpace.Rep (((r.face e).view s) (((r.I.l ≫ r.I.π).an base₀) (j x))) ![0, 1, x] := by
  have : IsProper r.I.J.π := MorphismProperty.of_isPullback (P := @IsProper) r.l.pb
    (show IsProper S.L.π from IsProjective.isProper _)
  have : CompactSpace (r.I.J.pt base₀) := r.I.J.π.compactSpace_an _
  let f := (r.planeView (J.loc s)).comp ((r.I.l ≫ r.I.π).an base₀)
  have emb : Topology.IsEmbedding f :=
    (f.continuous.isClosedEmbedding
      ((r.planeView_injective (J.loc s)).comp (r.I.line_injective base₀))).isEmbedding
  have choosePoint (x : ℂ) : ∃ w, PSpace.Rep (f w) ![0, 1, x] :=
    (im ![x, 0]).mpr rfl
  choose j hj using choosePoint
  let v : ℂ → Fin 3 → ℂ := fun x => ![0, 1, x]
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  have h : Continuous j := by
    apply emb.isInducing.continuous_iff.mpr
    rw [show f ∘ j = CP.proj ∘ v from funext fun x => (CP.proj_of_rep (hj x)).symm]
    exact continuous_iff_continuousAt.mpr fun x =>
      (CP.regAt_proj (k := .hol) (CP.rep_iff_proj.mp (hj x)).1).continuousAt.comp (f := v) (x := x) hv.continuousAt
  exact ⟨⟨j, h⟩, hj⟩

set_option maxHeartbeats 400000 in
/-- Replace only the closing path in Return.joins, using the finite
straight segment. Apply with `im := joining_image r e s` and evaluate
the last identity on each of the classes supplied by `Paths.agrees`. -/
theorem straight_join (im : ∀ z : Fin 2 → ℂ,
    (∃ w, PSpace.Rep (((r.face e).view s) (((r.I.l ≫ r.I.π).an base₀) w)) ![z 1, 1, z 0]) ↔ z 1 = 0)
    {R : r.I.Return s ((r.face e).view s)} {z : r.I.Z.pt base₀} {γ : Path z z}
    {b : SFT.base (Sp J.A) ⟶ r.I.C} {k : SFT.base (Sp J.A) ⟶ r.I.J}
    (h : R.joins γ b k) :
    ∃ (u : Path z (((r.I.l ≫ r.I.π).an base₀) j₀)) (v : Path (((r.I.l ≫ r.I.π).an base₀) j₀) z) (x : ℝ → ℂ),
      (∀ t, u t = R.atZ t) ∧ AnalyticOnNhd ℝ x Set.univ ∧
      (∀ t : unitInterval, PSpace.Rep (((r.face e).view s) (v t)) ![0, 1, x t]) ∧
      R.joins (u.trans v) b k ∧
      ∀ (a : (Cell.cone r.I.cone).HB base₀ ℚ 1) (w : (single r.I.Z).HB base₀ ℚ 1),
        r.I.SameClass s a w →
        loopValue γ (singleB base₀ ℚ 1 r.I.Z w) =
          loopValue (u.trans v) (singleB base₀ ℚ 1 r.I.Z w) := by
  obtain ⟨hb, hp, q, u, v, hu, hv, rfl⟩ := h
  let j₁ := k.an base₀ (SFT.basePt _)
  have h₀ : ((r.I.l ≫ r.I.π).an base₀) j₀ = R.atZ 1 := by simpa only [Path.target] using hu 1
  have hz : z = ((r.I.l ≫ r.I.π).an base₀) j₁ := by simpa only [Path.target] using hv 1
  have h₁ : ((r.I.l ≫ r.I.π).an base₀) j₁ = R.atZ 0 := hz.symm.trans (by simpa only [Path.source] using hu 0)
  obtain ⟨j, hj⟩ := line_parameter r e s im
  have atEnd (w : r.I.J.pt base₀) (t : unitInterval) (h : ((r.I.l ≫ r.I.π).an base₀) w = R.atZ t) :
      j (R.xy t 0) = w := by
    have rep : PSpace.Rep (((r.face e).view s) (((r.I.l ≫ r.I.π).an base₀) w)) ![R.xy t 1, 1, R.xy t 0] := by
      rw [h]
      exact R.affine t
    have hy := (im (R.xy t)).mp ⟨w, rep⟩
    rw [hy] at rep
    exact r.I.line_injective base₀ (r.planeView_injective (J.loc s) ((hj _).unique rep))
  let x := fun t : ℝ => (1 - (t : ℂ)) * R.xy 1 0 + (t : ℂ) * R.xy 0 0
  have hx : AnalyticOnNhd ℝ x Set.univ := by
    intro t _
    have ht := Complex.ofRealCLM.analyticAt t
    exact ((analyticAt_const.sub ht).mul analyticAt_const).add (ht.mul analyticAt_const)
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t =>
    (hx t (Set.mem_univ t)).continuousAt
  let q' : Path j₀ j₁ :=
    ⟨⟨fun t => j (x t), j.continuous.comp (cx.comp continuous_subtype_val)⟩,
      by simpa [x] using atEnd j₀ 1 h₀, by simpa [x] using atEnd j₁ 0 h₁⟩
  let v' := (q'.map ((r.I.l ≫ r.I.π).an base₀).continuous).cast rfl hz
  refine ⟨u, v', x, hu, hx, fun t => hj (x t),
    ⟨hb, hp, q', u, v', hu, fun _ => rfl, rfl⟩, ?_⟩
  intro a w hw
  exact hw.change_closing q q' u v v' hv (fun _ => rfl)

/-- Put a return into the finite plane, preserving its parametrization
on the normalization and the readings of all the specified classes. -/
theorem finite_return {R : r.I.Return s ((r.face e).view s)} {z : r.I.Z.pt base₀} {γ : Path z z}
    {t : B ⊕ ((S.o ⊕ S.a) ⊕ Unit)} (h : R.traces γ r.eo r.ea t) :
    ∃ δ : Path z z, R.FiniteTrace δ ∧
      ∀ (a : (Cell.cone r.I.cone).HB base₀ ℚ 1) (w : (single r.I.Z).HB base₀ ℚ 1),
        r.I.SameClass s a w →
        loopValue δ (singleB base₀ ℚ 1 r.I.Z w) =
          loopValue γ (singleB base₀ ℚ 1 r.I.Z w) := by
  rcases t with b | ((i | i) | i)
  · exact ⟨γ, .inl h.2, fun _ _ _ => rfl⟩
  · exact ⟨γ, .inl h.2.2, fun _ _ _ => rfl⟩
  · obtain ⟨u, v, x, hu, hx, hv, _, read⟩ := straight_join r e s (joining_image r e s)
      (R := R) (γ := γ) (b := r.ea i ≫ r.I.b) (k := r.ea i ≫ r.I.k) h
    exact ⟨u.trans v, .inr ⟨_, u, v, x, hu, hx, hv, rfl⟩, fun a w hw => (read a w hw).symm⟩
  · obtain ⟨u, v, x, hu, hx, hv, _, read⟩ := straight_join r e s (joining_image r e s)
      (R := R) (γ := γ) (b := r.I.Q) (k := r.I.jQ) h
    exact ⟨u.trans v, .inr ⟨_, u, v, x, hu, hx, hv, rfl⟩, fun a w hw => (read a w hw).symm⟩

end PlaneSpread.Source
end SectionConjecture.LogBound.PlaneAnchor.Relative
