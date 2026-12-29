import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import SectionConjecture.LogBound.PlaneAnchor.CentralForms
import SectionConjecture.LogBound.PlaneAnchor.CentralWitness
import SectionConjecture.LogBound.PlaneAnchor.PlaneEvaluation
import SectionConjecture.LogBound.AbelianPanel.Fibres

/-!
# Reading on the affine inverse image of the return path

All the maps here use the same affine open of the normalization and
the same path in its complex fibre. The integral runs from the second
label to the first.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Matrix LimitWeight LinkFrame
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell SFT Geo LogFam Analytic PlaneTest PeriodBounds.FlagInterpolation
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

variable {H : Hall} {I : IncidenceSpread H} {o a B : Type}
  [Fintype o] [Fintype a] [Fintype B] [DecidableEq o] [DecidableEq a] [DecidableEq B]
  {Y : I.Face o a B} {s : H.Mark} {U : AffinePart Y} {r : Return I s (Y.view s)}

local notation "pt₀" => Sp.pt (RingHom.id ℂ)

/-- A lift of the *given* return to the fibre of the affine open,
including the ordered parameter and the two affine coordinates. -/
structure Return.Lift (U : AffinePart Y) (r : Return I s (Y.view s)) where
  X : SchFT ℂ
  [smoothX : Smooth X.π]
  c : SFT.Cart (Sp.map (H.eval s)) X U.V
  x : Option Unit → (SFT.base (Sp ℂ) ⟶ X)
  p : Route x pt₀
  F : ℝ → X.pt pt₀
  smooth : SmoothOn F (Set.Icc 0 1)
  path : ∀ t : unitInterval, F t = p.symm t
  liesOver : ∀ t : unitInterval,
    U.j.an (H.seat (H.loc s)) (c.ptEquiv' r.seat_eq (F t)) = r.atCurve t
  xval : ∀ t : unitInterval, (F t).val.evalΓ (c.hom.appTop.hom U.x) = r.xy t 0
  yval : ∀ t : unitInterval, (F t).val.evalΓ (c.hom.appTop.hom U.y) = r.xy t 1

attribute [instance] Return.Lift.smoothX

/-- The inverse of the open immersion is smooth wherever the original
path is in its image. This includes open neighbourhoods of the endpoints,
even though the image condition is only imposed on the closed interval. -/
private theorem smooth_preimage {S : Scheme.{0}} {V C : SFT S} {b : S.pt ℂ}
    (j : V ⟶ C) [IsOpenImmersion j.hom] (f : ℝ → C.pt b)
    (hf : SmoothOn f (Set.Icc 0 1)) (h : ∀ t : unitInterval, ∃ v, j.an b v = f t) :
    ∃ g : ℝ → V.pt b, SmoothOn g (Set.Icc 0 1) ∧ ∀ t : unitInterval, j.an b (g t) = f t := by
  classical
  have : Nonempty (V.pt b) := ⟨(h 0).choose⟩
  let g (t : ℝ) := Function.invFun j.pt (f t)
  have hg (t : ℝ) (ht : f t ∈ Set.range j.pt) : j.pt (g t) = f t := Function.invFun_eq ht
  refine ⟨g, ?_, fun t => hg t (h t)⟩
  intro t ht
  apply j.regAt_pt_comp_iff.mp
  apply (hf ht).congr
  have h₀ : f t ∈ Set.range j.pt := h ⟨t, ht⟩
  exact ((hf ht).continuousAt.eventually
    ((j.isOpenEmbedding_pt b).isOpen_range.eventually_mem h₀)).mono fun z hz => (hg z hz).symm

/-- A route points from the first marked section to the second, in reverse
order to the given parametrization of the return. -/
private theorem reversed_route {X : SchFT ℂ} (F : ℝ → X.ratPt)
    (smooth : SmoothOn F (Set.Icc 0 1)) :
    ∃ (x : Option Unit → (SFT.base (Sp ℂ) ⟶ X)) (p : Route x pt₀),
      ∀ t : unitInterval, F t = p.symm t := by
  let x : Option Unit → (SFT.base (Sp ℂ) ⟶ X) :=
    fun i => X.sectionEquiv (i.elim (F 1) fun _ => F 0)
  have e (i : Option Unit) :
      (SFT.markMap x).an pt₀ (SFT.markPt pt₀ (Option Unit) i) =
        i.elim (F 1) fun _ => F 0 := by
    rw [SFT.Hom.an_apply, SFT.markMap_pt, SFT.pt_sectionEquiv]
  let q : Path (F 0) (F 1) :=
    { toFun := fun t => F t
      continuous_toFun :=
        smooth.continuousOn.comp_continuous continuous_subtype_val fun t => t.2
      source' := rfl
      target' := rfl }
  refine ⟨x, q.symm.cast (e none) (e (some ())), fun t => ?_⟩
  change F t = F (unitInterval.symm (unitInterval.symm t))
  rw [unitInterval.symm_symm]

private theorem read_middle {p : (PSpace (Fin 3)).pt ℂ} {x y X Y : ℂ}
    (hx : PSpace.Rep p ![y, 1, x]) (hX : PSpace.Rep p ![Y, 1, X]) :
    x = X ∧ y = Y := by
  have h : PSpace.InChart p 1 := hx.inChart_iff.mpr (by simp)
  have e (j : Fin 3) : ![y, (1 : ℂ), x] j = ![Y, (1 : ℂ), X] j := by
    simpa using (hx.mul_normVec h j).symm.trans (hX.mul_normVec h j)
  exact ⟨e 2, e 0⟩

/-- Use the cartesian fibre of U.V. The inverse of the open immersion
is smooth on its image, which contains the path by cover. Lift on an
open neighborhood of the closed interval. Take the two complex sections
at the endpoints in reverse order. Comparing the middle homogeneous
coordinate 1 in the two representatives gives xval and yval.
See trperiod, Lemma `lem:gen`. -/
theorem Return.lift_affine (U : AffinePart Y) (r : Return I s (Y.view s)) :
    Nonempty (r.Lift U) := by
  let X := U.V.baseChange (Sp.map (H.eval s))
  let c := U.V.cart (Sp.map (H.eval s))
  have : Smooth X.π := MorphismProperty.of_isPullback (P := @Smooth) c.pb U.smooth
  have : IsOpenImmersion U.j.hom := U.opn
  let f : ℝ → I.C.pt (H.seat (H.loc s)) := r.c.pb.anHomeomorph r.seat_eq ∘ r.F
  have hf : SmoothOn f (Set.Icc 0 1) := by
    intro t ht
    exact (r.c.pb.regAt_anHomeomorph (k := .hol) r.seat_eq _).smoothAt.comp (r.smooth ht)
  obtain ⟨g, hg, hOver⟩ := smooth_preimage U.j f hf
    (fun t => U.cover s (r.atCurve t) (r.xy t) (r.affine t))
  let e := c.pb.anHomeomorph r.seat_eq
  let F : ℝ → X.ratPt := e.symm ∘ g
  have sm : SmoothOn F (Set.Icc 0 1) := by
    intro t ht
    exact (c.pb.regAt_anHomeomorph_symm (k := .hol) r.seat_eq _).smoothAt.comp (hg ht)
  have lies (t : unitInterval) : U.j.an (H.seat (H.loc s)) (c.ptEquiv' r.seat_eq (F t)) =
      r.atCurve t := by
    change U.j.an _ (e (e.symm (g t))) = _
    rw [e.apply_symm_apply]
    exact hOver t
  have coords (t : unitInterval) :
      (F t).val.evalΓ (c.hom.appTop.hom U.x) = r.xy t 0 ∧
      (F t).val.evalΓ (c.hom.appTop.hom U.y) = r.xy t 1 := by
    have h := U.chart s (c.ptEquiv' r.seat_eq (F t))
    rw [SFT.comp_an, ContinuousMap.comp_apply, lies t] at h
    exact read_middle h (r.affine t)
  obtain ⟨x, p, path⟩ := reversed_route (X := X) F sm
  exact ⟨{
    X := X
    c := c
    x := x
    p := p
    F := F
    smooth := sm
    path := path
    liesOver := lies
    xval := fun t => (coords t).1
    yval := fun t => (coords t).2 }⟩

/-- Use the pullbacks of the two original coefficients, prior to
evaluating them on the analytic path. -/
def Return.Lift.form (L : r.Lift U) (P Q : MvPolynomial (Fin 2) H.A) : L.X.AlgForms.E 1 :=
  let f := L.c.hom.appTop.hom
  let D := rd (Sp.adj L.X.π)
  (toNΓ L.X).f 1 (f (planeEval U.V U.x U.y P) • D.dx₁ (f U.x) +
    f (planeEval U.V U.x U.y Q) • D.dx₁ (f U.y))

section

open Opposite LogSch
open SectionConjecture.LogBound.AbelianPanel

attribute [local implicit_reducible] SFT.baseChangeFunctor

/-- Specialization of a single term a dx along the given cartesian square. -/
private theorem cartesian_term {R : Type} [CommRing R] {σ : R →+* ℂ}
    {V : SchFT R} {X : SchFT ℂ} (c : SFT.Cart (Sp.map σ) X V) (a x : Γ(V.X, ⊤)) :
    (((ofSFT _).map (c.iso (V.cart (Sp.map σ))).hom).globalAllows.pieceMap 1)
      ((((naiveCart σ).app V).globalAllows.pieceMap 1)
        (a • (rd (Sp.adj V.π)).dx₁ x)) =
      c.hom.appTop.hom a • (rd (Sp.adj X.π)).dx₁ (c.hom.appTop.hom x) := by
  have eq (z : Γ(V.X, ⊤)) :
      (c.iso (V.cart (Sp.map σ))).hom.hom.appTop ((V.cart (Sp.map σ)).hom.appTop z) =
        c.hom.appTop z := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, SFT.Cart.iso_hom]
  erw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ,
    Diff.Allows.pieceMap_dx₁, Diff.Allows.pieceMap_dx₁]
  exact congrArg₂ (fun b y : Γ(X.X, ⊤) => b • (rd (Sp.adj X.π)).dx₁ y) (eq a) (eq x)

set_option maxHeartbeats 400000 in
omit [DecidableEq o] [DecidableEq a] [DecidableEq B] in
/-- In single-cell coordinates the pullback is the lifted form itself. -/
private theorem Return.Lift.pull_form (L : r.Lift U) (P Q : MvPolynomial (Fin 2) H.A) :
    let w := planeEval U.V U.x U.y P • (rd (Sp.adj U.V.π)).dx₁ U.x +
      planeEval U.V U.x U.y Q • (rd (Sp.adj U.V.π)).dx₁ U.y
    ((Along.singleCart L.c).pull (NΓbase (H.eval s))).f 1
      ((cohSingleIso (NΓ H.A) U.V).inv.f 1 ((toNΓ U.V).f 1 w)) =
      (cohSingleIso (NΓ ℂ) L.X).inv.f 1 (L.form P Q) := by
  intro w
  apply (Cx.iso_bijective (cohSingleIso (NΓ ℂ) L.X) 1).1
  rw [Cx.square_f_apply (Along.pull_singleCart (NΓbase (H.eval s)) L.c),
    Cx.iso_inv_hom_apply, Cx.iso_inv_hom_apply]
  change ((NΓ ℂ).map (L.c.iso (U.V.cart (Sp.map (H.eval s)))).hom.op).f 1
    (((NΓbase (H.eval s)).app (op U.V)).f 1 ((toNΓ U.V).f 1 w)) = L.form P Q
  rw [NΓbase_toNΓ]
  refine (map_toNΓ (L.c.iso (U.V.cart (Sp.map (H.eval s)))).hom 1
    ((((naiveCart (H.eval s)).app U.V).globalAllows.pieceMap 1) w)).trans ?_
  dsimp only [Return.Lift.form, w]
  refine congrArg ((toNΓ L.X).f 1) ?_
  erw [map_add, map_add]
  exact congrArg₂ (· + ·) (cartesian_term L.c (planeEval U.V U.x U.y P) U.x)
    (cartesian_term L.c (planeEval U.V U.x U.y Q) U.y)

/-- Pull back a zero-boundary cochain which is already known to be a
cycle in the cone. This uses no vanishing assumption on the labels. -/
private theorem pull_zero_cycle
    {S T : Scheme.{0}} {u : S ⟶ T} {P : (SFT S)ᵒᵖ ⥤ Cx.{0}} {Q : (SFT T)ᵒᵖ ⥤ Cx.{0}}
    {A X : Cell (SFT S)} {B Y : Cell (SFT T)} {f : A ⟶ X} {g : B ⟶ Y}
    {i : Along A B u} {j : Along X Y u}
    (ρ : Cx.NatX Q ((SFT.baseChangeFunctor u).op ⋙ P)) (e : i.Comm j f g)
    (x : (Y.coh Q).E 1) (y : (X.coh P).E 1) (hy : (j.pull ρ).f 1 x = y)
    (hx : ((Cell.cone g).coh Q).Cycle ((cohConeIso Q g).inv.f 1 (Cx.fiber.mk x 0))) :
    (X.coh P).Cycle y ∧
      ((Along.cone f g i j e).pull ρ).H 1
        (((Cell.cone g).coh Q).cl ((cohConeIso Q g).inv.f 1 (Cx.fiber.mk x 0))) =
        relativeClass P f y := by
  have ev : (cohConeIso P f).hom.f 1 (((Along.cone f g i j e).pull ρ).f 1
      ((cohConeIso Q g).inv.f 1 (Cx.fiber.mk x 0))) = Cx.fiber.mk y 0 := by
    rw [Cx.square_f_apply (Along.pull_cone ρ e), Cx.iso_inv_hom_apply]
    apply Cx.fiber.ext
    · exact hy
    · rw [Cx.fiber.snd_map, Cx.fiber.snd_mk, Cx.fiber.snd_mk, map_zero]
  have hc := hx.map ((Along.cone f g i j e).pull ρ)
  constructor
  · have h := hc.map (cohConeIso P f).hom
    rw [ev, Cx.fiber.cycle_mk] at h
    exact h.1
  · apply (Cx.iso_qiso (cohConeIso P f) 1).1
    rw [relativeClass, Cx.iso_inv_hom_H_apply, Cx.Hom.H_cl _ hx, Cx.Hom.H_cl _ hc, ev]

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

set_option maxHeartbeats 400000 in
/-- Specialize the actual zero-boundary representative via Along.pull_cone
and the one-form computation of SpecializedIntegral.lean. On the two
marks use pullD_pairForm_zero. Work with the cycle in Represents itself,
so no vanishing of one-forms on all the label schemes is needed.
See trperiod, Lemma `lem:gen`. -/
theorem AffinePart.Represents.on_lift [Geo.Comparison]
    {P Q : MvPolynomial (Fin 2) H.A} {z : (Cell.cone I.cone).HN 1}
    (h : U.Represents P Q z) (L : r.Lift U)
    (i : Along (single (SFT.base (Sp ℂ)))
      (((single I.O).plus (single I.A)).plus (single (SFT.base (Sp H.A)))) (Sp.map (H.eval s)))
    (e : i.Comm (Along.singleCart L.c) (diff L.x) U.g) :
    let V : Cell (SchFT H.A) := Cell.cone U.g
    let f : V ⟶ Cell.cone I.cone := coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq
    let g : Along (cell L.x) V (Sp.map (H.eval s)) :=
      Along.cone (diff L.x) U.g i (Along.singleCart L.c) e
    PairFormCycle (i := 1) (markMap L.x) (L.form P Q) 0 ∧
    (cell L.x).fromN 1 (g.pullN 1 (pullN 1 f z)) =
      pullD 1 (toMarks L.x) (pairForm (markMap L.x) 1 (L.form P Q) 0) := by
  intro V f g
  let w := planeEval U.V U.x U.y P • (rd (Sp.adj U.V.π)).dx₁ U.x +
    planeEval U.V U.x U.y Q • (rd (Sp.adj U.V.π)).dx₁ U.y
  let α := (cohSingleIso (NΓ H.A) U.V).inv.f 1 ((toNΓ U.V).f 1 w)
  let a₀ := (cohConeIso (NΓ H.A) U.g).inv.f 1 (Cx.fiber.mk α 0)
  let β := (cohSingleIso (NΓ ℂ) L.X).inv.f 1 (L.form P Q)
  change (V.coh (NΓ H.A)).Cycle a₀ ∧
    pullN 1 f z = intoN V ((V.coh (NΓ H.A)).cl a₀) at h
  obtain ⟨hc, key⟩ := pull_zero_cycle (NΓbase (H.eval s)) e α β (L.pull_form P Q) h.1
  have cyc : PairFormCycle (i := 1) (markMap L.x) (L.form P Q) 0 := by
    apply pairFormCycle_one
    have hβ := hc.map (cohSingleIso (NΓ ℂ) L.X).hom
    dsimp only [β] at hβ
    rwa [Cx.iso_inv_hom_apply] at hβ
  refine ⟨cyc, ?_⟩
  rw [h.2, intoN_pull]
  change (Cell.cone (diff L.x)).fromN 1
    (intoN _ (((Along.cone _ _ _ _ e).pull (NΓbase (H.eval s))).H 1
      (((Cell.cone U.g).coh (NΓ H.A)).cl a₀))) = _
  rw [key]
  exact (pullD_pairForm_zero (X := L.X) (x := L.form P Q)
    (TwoMarks.square (X := L.X) L.x) cyc).symm

end

/-- The density along a plot is additive in the algebraic one-form. -/
private theorem density_add {X : SchFT ℂ} (f : ℝ → X.pt (Sp.pt (RingHom.id ℂ))) (t : ℝ)
    (v w : (rd (Sp.adj X.π)).cdga.Piece 1) :
    PlotDifferential.density f t (v + w) =
      PlotDifferential.density f t v + PlotDifferential.density f t w := by
  simp only [PlotDifferential.density, map_add, Form.eval_add]

/-- At a smooth point of a plot, the density of `a dx + b dy` is
`a (f t) * (x ∘ f)' t + b (f t) * (y ∘ f)' t`. -/
private theorem density_pair {X : SchFT ℂ} {f : ℝ → X.pt (Sp.pt (RingHom.id ℂ))} {t : ℝ}
    (hf : SmoothAt f t) (a b x y : Γ(X.X, ⊤)) :
    PlotDifferential.density f t
        (a • (rd (Sp.adj X.π)).dx₁ x + b • (rd (Sp.adj X.π)).dx₁ y) =
      (f t).val.evalΓ a * deriv (fun u => (f u).val.evalΓ x) t +
        (f t).val.evalΓ b * deriv (fun u => (f u).val.evalΓ y) t := by
  rw [density_add, PlotDifferential.density_smul hf, PlotDifferential.density_smul hf,
    PlotDifferential.density_diff hf, PlotDifferential.density_diff hf]

set_option linter.unusedSectionVars false in
/-- Evaluate each pulled coefficient by eval_plane_cart and the two
differentials by differentiation of the evaluated sections. Use xval
and yval only on the open interval when taking derivatives. Equality
almost everywhere suffices for the integral.
See trperiod, Lemma `lem:gen`. -/
theorem Return.Lift.integrate (L : r.Lift U) (P Q : MvPolynomial (Fin 2) H.A) :
    (∫ t in (0 : ℝ)..1, Analytic.Ext.eval (fun _ : Fin 1 => (1 : ℝ))
      ((asForm (RingHom.id ℂ) (L.form P Q)).eval L.F t)) =
      r.integral (MvPolynomial.map (H.eval s) P) (MvPolynomial.map (H.eval s) Q) := by
  rw [Return.integral]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with t h1 ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  -- `t` lies in the open interval, so `[0, 1]` is a neighbourhood of it.
  have near : Set.Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 h1)
  have hxy : ![(L.F t).val.evalΓ (L.c.hom.appTop.hom U.x),
      (L.F t).val.evalΓ (L.c.hom.appTop.hom U.y)] = r.xy t := by
    rw [L.xval ⟨t, hI⟩, L.yval ⟨t, hI⟩]
    funext i
    fin_cases i <;> rfl
  have dx : deriv (fun u => (L.F u).val.evalΓ (L.c.hom.appTop.hom U.x)) t =
      deriv (fun v => r.xy v 0) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [near] with u hu
    exact L.xval ⟨u, hu⟩
  have dy : deriv (fun u => (L.F u).val.evalΓ (L.c.hom.appTop.hom U.y)) t =
      deriv (fun v => r.xy v 1) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [near] with u hu
    exact L.yval ⟨u, hu⟩
  change PlotDifferential.density L.F t
    (L.c.hom.appTop.hom (planeEval U.V U.x U.y P) •
        (rd (Sp.adj L.X.π)).dx₁ (L.c.hom.appTop.hom U.x) +
      L.c.hom.appTop.hom (planeEval U.V U.x U.y Q) •
        (rd (Sp.adj L.X.π)).dx₁ (L.c.hom.appTop.hom U.y)) = _
  rw [density_pair (L.smooth hI), dx, dy, eval_plane_cart L.c r.seat_eq,
    eval_plane_cart L.c r.seat_eq, hxy, MvPolynomial.eval_map, MvPolynomial.eval_map]

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
