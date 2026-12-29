import SectionConjecture.LogBound.PlaneAnchor.CentralForms
import SectionConjecture.LogBound.PlaneAnchor.OpenLifts

/-!
# An open at infinity on the normalization

In the chart [y,1,x] the central plane has nodes. Use the chart
[r,t,1] only where the partial derivative in r is a unit. The
overlap therefore avoids all nodes. The signed incidences themselves
remain on the original affine chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory MvPolynomial PlaneEquation PlaneTest
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems Geo LogFam
open IncidenceSpread

namespace IncidenceSpread.AffinePart

variable {H : Hall} {I : IncidenceSpread H}
  {o a B : Type} [Fintype o] [Fintype a] [Fintype B]
  {Y : I.Face o a B} (U : AffinePart Y)

/-- The representative used by `Represents`, in the original coordinates. -/
def differential (P Q : MvPolynomial (Fin 2) H.A) : (rd (Sp.adj U.V.π)).cdga.Piece 1 :=
  planeEval U.V U.x U.y P • (rd (Sp.adj U.V.π)).dx₁ U.x +
    planeEval U.V U.x U.y Q • (rd (Sp.adj U.V.π)).dx₁ U.y

/-- A second open of the same curve and its intersection with U.
No generator on the entire singular plane is required. -/
structure Infinity {d : ℕ} (c : Terms d → H.A) where
  V : SchFT H.A
  W : SchFT H.A
  j : V ⟶ I.C
  a : W ⟶ U.V
  b : W ⟶ V
  exc : IsOpenExcision U.j.hom j.hom
  pb : IsPullback a.hom b.hom U.j.hom j.hom
  [smooth : Smooth V.π]
  [smoothW : Smooth W.π]
  dim : ∀ x, V.π.rdim x = 1
  dimW : ∀ x, W.π.rdim x = 1
  t : Γ(V.X, ⊤)
  r : Γ(V.X, ⊤)
  first : planeEval U.V U.x U.y (dehom (form c)) = 0
  second : eval₂Hom (Sp.adj V.π) ![r, t, 1] (form c) = 0
  unit : IsUnit (eval₂Hom (Sp.adj V.π) ![r, t, 1] (pderiv 0 (form c)))
  xt : a.hom.appTop U.x * b.hom.appTop t = 1
  ty : b.hom.appTop t * a.hom.appTop U.y = b.hom.appTop r

attribute [instance] Infinity.smooth Infinity.smoothW

end IncidenceSpread.AffinePart

namespace PlaneSpread.Source

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d}
  (r : W.Restriction J) {B : Type} [Fintype B] [DecidableEq B]
  [DecidableEq S.o] [DecidableEq S.a] (e : Rows S B ≃ FrameLabels d)
  (U : AffinePart (r.face e))

/-- A nonempty locally closed set of points of a scheme of finite type over a Hall contains
the support of a complex point over some mark, since the marks cover all complex points of
the base. -/
private lemma exists_marked_point (X : SchFT J.A) {Z : Set X.X} (hne : Z.Nonempty)
    (hc : IsLocallyClosed Z) :
    ∃ (s : J.Mark) (u : X.pt (J.seat (J.loc s))), u.val.support ∈ Z := by
  have : LocallyOfFiniteType (Sp.map (algebraMap J.E J.A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨p, hp⟩ := (X.π ≫ Sp.map (algebraMap J.E J.A)).exists_geom_of_locallyClosed
    (Sp.pt (algebraMap J.E ℂ)) hne hc
  have hσ : (X.π.pt p.val).toRingHom.comp (algebraMap J.E J.A) = algebraMap J.E ℂ := by
    have h := congrArg Scheme.pt.toRingHom p.property
    rwa [Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt] at h
  obtain ⟨t, ht⟩ := J.surjective ⟨(X.π.pt p.val).toRingHom, fun c => by
    rw [← RingHom.comp_apply, hσ]⟩
  refine ⟨t, ⟨p.val, ?_⟩, hp⟩
  change X.π.pt p.val = Sp.pt (J.loc t).toRingHom
  rw [ht]
  exact (Sp.pt_toRingHom _).symm

/-- On a reduced scheme of finite type over a Hall, a global function vanishing at every
complex point over the marks is zero. -/
private lemma eq_zero_of_marked (X : SchFT J.A) [IsReduced X.X] (f : Γ(X.X, ⊤))
    (h : ∀ (s : J.Mark) (u : X.pt (J.seat (J.loc s))), u.val.evalΓ f = 0) : f = 0 := by
  rw [← basicOpen_eq_bot_iff]
  by_contra hne
  obtain ⟨s, u, hu⟩ := exists_marked_point X
    ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne)
    (X.X.basicOpen f).isOpen.isLocallyClosed
  rw [SetLike.mem_coe, Scheme.pt.support_basicOpen_iff_evalΓ, h s u] at hu
  exact not_isUnit_zero hu

/-- Pull the chart `Z ≠ 0` of the plane back along `φ` and invert the first partial derivative
of the form there, with `r` and `t` the two ratio coordinates. A field point lies on this open
as soon as its image in the plane is `[y, z, 1]` with nonzero first partial derivative. -/
private lemma second_chart {R : Type} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    (c : Terms n → R) (X : SchFT R) (φ : X.X ⟶ PSpace (Fin 3))
    (heq : ∀ {A : Type} [CommRing A] [IsLocalRing A] (x : X.X.pt A) {v : Fin 3 → A},
      PSpace.Rep (φ.pt x) v → eval₂ (X.π.pt x).toRingHom v (form c) = 0) :
    ∃ (V : SchFT R) (j : V ⟶ X) (_ : IsOpenImmersion j.hom) (r t : Γ(V.X, ⊤)),
      eval₂Hom (Sp.adj V.π) ![r, t, 1] (form c) = 0 ∧
      IsUnit (eval₂Hom (Sp.adj V.π) ![r, t, 1] (pderiv 0 (form c))) ∧
      (∀ {A : Type} [CommRing A] [IsLocalRing A] (v : V.X.pt A),
        PSpace.Rep (φ.pt (j.hom.pt v)) ![v.evalΓ r, v.evalΓ t, 1]) ∧
      ∀ {K : Type} [Field K] (x : X.X.pt K) (y z : K),
        PSpace.Rep (φ.pt x) ![y, z, 1] →
        eval ![y, z, 1] (pderiv 0 (form ((X.π.pt x).toRingHom ∘ c))) ≠ 0 →
        x.support ∈ Set.range j.hom := by
  let O : X.X.Opens := φ ⁻¹ᵁ PSpace.chart 2
  let i₂ := X.openImm O
  have h₂ : ⊤ ≤ (i₂.hom ≫ φ) ⁻¹ᵁ PSpace.chart 2 := fun x _ => x.property
  let ρ (k : Fin 3) : Γ((X.openSub O).X, ⊤) :=
    ((i₂.hom ≫ φ).appLE _ ⊤ h₂) (PSpace.ratio 2 k)
  have inChart {A : Type} [CommRing A] (x : (X.openSub O).X.pt A) :
      PSpace.InChart ((i₂.hom ≫ φ).pt x) 2 :=
    fun p _ => h₂ (show x.hom p ∈ (⊤ : (X.openSub O).X.Opens) from trivial)
  have evalρ {A : Type} [CommRing A] (x : (X.openSub O).X.pt A) (k : Fin 3) :
      x.evalΓ (ρ k) = PSpace.normVec 2 ((i₂.hom ≫ φ).pt x) k := by
    rw [(inChart x).normVec_def, Scheme.pt.evalΓ_def]
    apply congrArg Sp.global.symm
    change x.hom.app ⊤ ((i₂.hom ≫ φ).appLE _ ⊤ h₂ (PSpace.ratio 2 k)) = _
    rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
    rfl
  have vec {A : Type} [CommRing A] (x : (X.openSub O).X.pt A) :
      (fun k => x.evalΓ (![ρ 0, ρ 1, 1] k)) = PSpace.normVec 2 ((i₂.hom ≫ φ).pt x) := by
    funext k
    fin_cases k
    · exact evalρ x 0
    · exact evalρ x 1
    · exact (map_one x.evalΓ).trans (inChart x).normVec_self.symm
  have base {A : Type} [CommRing A] (x : (X.openSub O).X.pt A) :
      x.evalΓ.comp (Sp.adj (X.openSub O).π) = (X.π.pt (i₂.hom.pt x)).toRingHom := by
    ext a
    rw [RingHom.comp_apply, Scheme.pt.evalΓ_adj, ← Scheme.pt.pt_comp]
    rfl
  have eq₂ : eval₂Hom (Sp.adj (X.openSub O).π) ![ρ 0, ρ 1, 1] (form c) = 0 := by
    apply Scheme.ext_evalΓ_local
    intro A _ _ x
    rw [coe_eval₂Hom, hom_eval₂, map_zero, vec, base]
    exact heq _ (by rw [← Scheme.pt.pt_comp]; exact (inChart x).rep)
  let g := eval₂Hom (Sp.adj (X.openSub O).π) ![ρ 0, ρ 1, 1] (pderiv 0 (form c))
  let Vo := (X.openSub O).X.basicOpen g
  let k := (X.openSub O).openImm Vo
  let r := k.hom.appTop (ρ 0)
  let t := k.hom.appTop (ρ 1)
  have tr (P : MvPolynomial (Fin 3) R) :
      eval₂Hom (Sp.adj ((X.openSub O).openSub Vo).π) ![r, t, 1] P =
        k.hom.appTop (eval₂Hom (Sp.adj (X.openSub O).π) ![ρ 0, ρ 1, 1] P) := by
    rw [coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
    congr 1
    funext i
    fin_cases i <;> simp [r, t]
  refine ⟨(X.openSub O).openSub Vo, k ≫ i₂,
    show IsOpenImmersion (k.hom ≫ i₂.hom) from inferInstance, r, t, ?_, ?_, ?_, ?_⟩
  · rw [tr, eq₂, map_zero]
  · rw [tr]
    refine RingedSpace.isUnit_of_isUnit_germ ((X.openSub O).openSub Vo).X.toRingedSpace ⊤ _
      fun x _ => ?_
    refine (Scheme.mem_basicOpen_top ((X.openSub O).openSub Vo).X _ x).mp ?_
    rw [← Scheme.preimage_basicOpen_top]
    change x ∈ Vo.ι ⁻¹ᵁ Vo
    rw [Scheme.Opens.ι_preimage_self]
    trivial
  · intro A _ _ v
    have e : ![v.evalΓ r, v.evalΓ t, 1] =
        PSpace.normVec 2 ((i₂.hom ≫ φ).pt (k.hom.pt v)) := by
      funext i
      fin_cases i
      · exact (Scheme.pt.evalΓ_pt k.hom v (ρ 0)).symm.trans (evalρ _ 0)
      · exact (Scheme.pt.evalΓ_pt k.hom v (ρ 1)).symm.trans (evalρ _ 1)
      · exact (inChart _).normVec_self.symm
    have hp : φ.pt ((k ≫ i₂).hom.pt v) = (i₂.hom ≫ φ).pt (k.hom.pt v) := by
      rw [SFT.comp_hom, Scheme.pt.pt_comp, Scheme.pt.pt_comp]
    rw [e, hp]
    exact (inChart _).rep
  · intro K _ x y z hrep hd
    have hin : PSpace.InChart (φ.pt x) 2 := hrep.inChart_iff.mpr (by simp)
    have hO : x.support ∈ O := by
      have := PSpace.inChart_iff.mp hin
      rw [Scheme.pt.support_pt] at this
      exact this
    let x₂ := x.restrict O hO
    have hx₂ : i₂.hom.pt x₂ = x := x.pt_restrict O hO
    have hnv : PSpace.normVec 2 ((i₂.hom ≫ φ).pt x₂) = ![y, z, 1] := by
      rw [Scheme.pt.pt_comp, hx₂]
      funext k
      simpa using hrep.mul_normVec hin k
    have hg : x₂.evalΓ g ≠ 0 := by
      change x₂.evalΓ (eval₂Hom (Sp.adj (X.openSub O).π) ![ρ 0, ρ 1, 1]
        (pderiv 0 (form c))) ≠ 0
      rw [coe_eval₂Hom, hom_eval₂, vec, hnv, base, hx₂, eval₂_eq_eval_map, ← pderiv_map,
        map_form]
      exact hd
    have hVo : x₂.support ∈ Vo :=
      (Scheme.pt.support_basicOpen_iff_evalΓ x₂ g).mpr (isUnit_iff_ne_zero.mpr hg)
    have hpt : (k ≫ i₂).hom.pt (x₂.restrict Vo hVo) = x := by
      rw [SFT.comp_hom, Scheme.pt.pt_comp]
      exact (congrArg i₂.hom.pt (x₂.pt_restrict Vo hVo)).trans hx₂
    refine ⟨(x₂.restrict Vo hVo).support, ?_⟩
    rw [← Scheme.pt.support_pt, hpt]

omit [DecidableEq S.o] [DecidableEq S.a] in
/-- The relative dimension of the curve is one everywhere. On the distinguished complex
fibre it is read from the pointed model, as in `curve_origin`. The locus of a given dimension
is open and closed, so its image under the smooth proper projection is all of the connected
base, and it meets the distinguished fibre in a complex point. -/
private lemma curve_rdim (x : r.I.C.X) : r.I.C.π.rdim x = 1 := by
  obtain ⟨K, _, _, _, _, _, _, M, _, _, _, _, _, _, DC, cD, bD, _, _⟩ := W.projection
  have hS : ∀ y : S.C.X.pt ℂ, S.C.π.pt y = Sp.pt (H.loc s₀).toRingHom →
      S.C.π.rdim y.support = 1 := by
    intro y hy
    have h : (Sp.map (H.loc s₀).toRingHom).pt (Sp.pt (RingHom.id ℂ)) =
        Sp.pt (H.loc s₀).toRingHom := by
      rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
    obtain ⟨z, hz⟩ := (cD.ptEquiv' h).surjective ⟨y, hy⟩
    have hz' : cD.hom.pt z.1 = y := congrArg Subtype.val hz
    rw [← hz', Scheme.pt.support_pt, ← cD.rdim_π, bD.rdim_π, M.dim]
  have hx : (Sp.map r.p.ψ).pt (J.seat (J.loc J.zero)) = Sp.pt (H.loc s₀).toRingHom := by
    have := r.p.toHom.seat (J.loc J.zero)
    rw [← r.p.loc_lift, r.atZero] at this
    exact this
  have key (y : r.I.C.pt (J.seat (J.loc J.zero))) : r.I.C.π.rdim y.1.support = 1 := by
    rw [r.c.rdim_π]
    exact hS (r.c.hom.pt y.1) ((r.c.pt y).2.trans hx)
  have := IsProjective.isProper r.I.C.π
  let D : Set r.I.C.X := {y | r.I.C.π.rdim y = r.I.C.π.rdim x}
  have hD : IsClopen D := (Scheme.Hom.isLocallyConstant_rdim r.I.C.π).isClopen_fiber _
  have himg : r.I.C.π '' D = Set.univ :=
    (isClopen_iff.mp ⟨r.I.C.π.isClosedMap _ hD.isClosed,
      r.I.C.π.isOpenMap _ hD.isOpen⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨_, x, rfl, rfl⟩)
  let q := J.seat (J.loc J.zero)
  obtain ⟨y, hyD, hyq⟩ : q.support ∈ r.I.C.π '' D := by
    rw [himg]
    trivial
  have hP : (Limits.pullback.fst r.I.C.π q.hom ⁻¹' D).Nonempty := by
    have hy : y ∈ Set.range (Limits.pullback.fst r.I.C.π q.hom) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨IsLocalRing.closedPoint ℂ, hyq.symm⟩
    obtain ⟨w, rfl⟩ := hy
    exact ⟨w, hyD⟩
  obtain ⟨p, hp⟩ := (Limits.pullback.snd r.I.C.π q.hom).exists_geom_of_locallyClosed
    (Sp.pt (RingHom.id ℂ)) hP
    (hD.isOpen.preimage (Limits.pullback.fst r.I.C.π q.hom).continuous).isLocallyClosed
  have hz : r.I.C.π.pt ((Limits.pullback.fst r.I.C.π q.hom).pt p.val) = q := by
    rw [← Scheme.pt.pt_comp, Limits.pullback.condition, Scheme.pt.pt_comp, p.property,
      Scheme.pt.pt_hom_id]
  have hzD : r.I.C.π.rdim ((Limits.pullback.fst r.I.C.π q.hom).pt p.val).support =
      r.I.C.π.rdim x := by
    rw [Scheme.pt.support_pt]
    exact hp
  exact hzD.symm.trans (key ⟨_, hz⟩)

/-- Pull the second plane chart back through the given projection
and invert the r-partial there. The infinity clause of r.nodal
and monicity cover the complement of U by U.cover. Use U.chart
for the two ratio identities and the first equation. Test these
equalities at complex points of the smooth opens. The relative
dimension on the proper curve is constant since each nonempty
dimension locus is open and closed and surjects onto the connected
base by smoothness and properness. The distinguished fibre is
connected and U contains P. -/
theorem infinity_chart :
    Nonempty (U.Infinity (r.p.ψ ∘ W.a)) := by
  have := U.smooth
  have := U.opn
  have : IsNoetherianRing J.A := Algebra.FiniteType.isNoetherianRing J.E J.A
  -- the projection of the curve to the plane
  let φ : r.I.C.X ⟶ PSpace (Fin 3) :=
    r.I.c.hom ≫ r.I.π.hom ≫ r.z.hom ≫ W.m.hom.hom ≫ (model W.a).j
  have heq {A : Type} [CommRing A] [IsLocalRing A] (x : r.I.C.X.pt A) {v : Fin 3 → A}
      (h : PSpace.Rep (φ.pt x) v) :
      eval₂ (r.I.C.π.pt x).toRingHom v (form (r.p.ψ ∘ W.a)) = 0 := by
    let y := W.m.hom.hom.pt (r.z.hom.pt (r.I.π.hom.pt (r.I.c.hom.pt x)))
    have hy : φ.pt x = (model W.a).j.pt y := by
      simp only [φ, y, Scheme.pt.pt_comp]
    have hb : ((model W.a).π.pt y).toRingHom = (r.I.C.π.pt x).toRingHom.comp r.p.ψ := by
      have h' : (model W.a).π.pt y = (Sp.map r.p.ψ).pt (r.I.C.π.pt x) := by
        change (model W.a).sft.π.pt (W.m.hom.hom.pt _) = _
        rw [SFT.Hom.pt_over, ← Scheme.pt.pt_comp, SFT.Cart.over, Scheme.pt.pt_comp,
          SFT.Hom.pt_over, SFT.Hom.pt_over]
      rw [h', Sp.map_pt, Sp.toRingHom_pt]
    rw [hy] at h
    have e0 := (point_iff W.a _ h).mp ⟨⟨y, rfl⟩, rfl⟩
    rw [hb, ← eval₂_map, map_form] at e0
    exact e0
  have view (s : J.Mark) (u : r.I.C.pt (J.seat (J.loc s))) :
      (r.face e).view s ((r.I.c ≫ r.I.π).an _ u) = φ.pt u.val := by
    show (model W.a).j.pt (W.m.hom.hom.pt (r.z.hom.pt ((r.I.c.hom ≫ r.I.π.hom).pt u.val))) = _
    simp only [φ, Scheme.pt.pt_comp]
  have viewU (s : J.Mark) (u : U.V.pt (J.seat (J.loc s))) :
      (r.face e).view s ((U.j ≫ r.I.c ≫ r.I.π).an _ u) = φ.pt (U.j.hom.pt u.val) := by
    show (model W.a).j.pt (W.m.hom.hom.pt (r.z.hom.pt
      ((U.j.hom ≫ r.I.c.hom ≫ r.I.π.hom).pt u.val))) = _
    simp only [φ, Scheme.pt.pt_comp]
  obtain ⟨V, j, _, rr, t, second, unit, rep, range⟩ :=
    second_chart (r.p.ψ ∘ W.a) r.I.C φ (fun x _ h => heq x h)
  have hsm : Smooth V.π := j.smooth_π
  -- the overlap of the two charts
  let W' : SchFT J.A :=
    ⟨Limits.pullback U.j.hom j.hom, Limits.pullback.fst U.j.hom j.hom ≫ U.V.π⟩
  let a : W' ⟶ U.V := ⟨Limits.pullback.fst U.j.hom j.hom, rfl⟩
  let b : W' ⟶ V := ⟨Limits.pullback.snd U.j.hom j.hom, by
    change _ ≫ V.π = Limits.pullback.fst U.j.hom j.hom ≫ U.V.π
    rw [← j.over, ← U.j.over, ← Category.assoc, ← Category.assoc,
      Limits.pullback.condition]⟩
  have pb : IsPullback a.hom b.hom U.j.hom j.hom := IsPullback.of_hasPullback _ _
  have hsmW : Smooth W'.π := a.smooth_π
  have cross (s : J.Mark) (w : W'.pt (J.seat (J.loc s))) :
      (a.hom.pt w.val).evalΓ U.x * (b.hom.pt w.val).evalΓ t = 1 ∧
      (b.hom.pt w.val).evalΓ t * (a.hom.pt w.val).evalΓ U.y = (b.hom.pt w.val).evalΓ rr := by
    have hc := U.chart s (a.pt w)
    rw [viewU] at hc
    change PSpace.Rep (φ.pt (U.j.hom.pt (a.hom.pt w.val)))
      ![(a.hom.pt w.val).evalΓ U.y, 1, (a.hom.pt w.val).evalΓ U.x] at hc
    have hv := rep (b.hom.pt w.val)
    have hsame : j.hom.pt (b.hom.pt w.val) = U.j.hom.pt (a.hom.pt w.val) := by
      rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, pb.w]
    rw [hsame] at hv
    have k12 : (1 : ℂ) * 1 = (a.hom.pt w.val).evalΓ U.x * (b.hom.pt w.val).evalΓ t :=
      hc.cross hv 1 2
    have k02 : (a.hom.pt w.val).evalΓ U.y * 1 =
        (a.hom.pt w.val).evalΓ U.x * (b.hom.pt w.val).evalΓ rr :=
      hc.cross hv 0 2
    refine ⟨by rw [← k12, one_mul], ?_⟩
    rw [mul_one] at k02
    rw [k02, ← mul_assoc, mul_comm _ ((a.hom.pt w.val).evalΓ U.x), ← k12, one_mul, one_mul]
  refine ⟨{
    V := V, W := W', j := j, a := a, b := b, exc := ?exc, pb := pb,
    smooth := hsm, smoothW := hsmW,
    dim := fun x => (j.rdim_π x).trans (curve_rdim r _),
    dimW := fun x => (a.rdim_π x).trans (U.dim _),
    t := t, r := rr, first := ?first, second := second, unit := unit, xt := ?xt, ty := ?ty }⟩
  case exc =>
    apply IsOpenExcision.of_or
    intro x
    by_contra hx
    rw [not_or] at hx
    have hopen : IsOpen (Set.range U.j.hom ∪ Set.range j.hom) :=
      U.j.hom.isOpenEmbedding.isOpen_range.union j.hom.isOpenEmbedding.isOpen_range
    obtain ⟨s, u, hu⟩ := exists_marked_point r.I.C
      (Z := (Set.range U.j.hom ∪ Set.range j.hom)ᶜ)
      ⟨x, fun h => h.elim hx.1 hx.2⟩ hopen.isClosed_compl.isLocallyClosed
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hu
    have hσ : (r.I.C.π.pt u.val).toRingHom = J.eval s := by
      rw [u.property]
      exact Sp.toRingHom_pt _
    have nod := r.nodal (J.eval s)
    obtain ⟨v, hv⟩ := PSpace.exists_rep (φ.pt u.val)
    have scale (i : Fin 3) (hi : v i ≠ 0) : PSpace.Rep (φ.pt u.val) (fun k => v k / v i) := by
      have := hv.unit_smul (Units.mk0 (v i)⁻¹ (inv_ne_zero hi))
      convert this using 1
      funext k
      simp [div_eq_inv_mul]
    have h1 : v 1 = 0 := by
      by_contra h1
      obtain ⟨w, hw⟩ := U.cover s u ![v 2 / v 1, v 0 / v 1] (by
        rw [view]
        convert scale 1 h1 using 1
        funext k
        fin_cases k <;> simp [h1])
      apply hu.1
      refine ⟨w.val.support, ?_⟩
      rw [← Scheme.pt.support_pt]
      exact congrArg (fun z => z.val.support) hw
    have h2 : v 2 ≠ 0 := by
      intro h2
      have h0 : v 0 ≠ 0 := by
        intro h0
        obtain ⟨i, hi⟩ := hv.unimod.exists_isUnit
        have hz : v i = 0 := by
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        exact not_isUnit_zero (hz ▸ hi)
      have hr : PSpace.Rep (φ.pt u.val) ![1, 0, 0] := by
        convert scale 0 h0 using 1
        funext k
        fin_cases k <;> simp [h0, h1, h2]
      have e0 := heq u.val hr
      rw [hσ, eval₂_eq_eval_map, map_form] at e0
      exact one_ne_zero (nod.monic.symm.trans e0)
    have hr : PSpace.Rep (φ.pt u.val) ![v 0 / v 2, 0, 1] := by
      convert scale 2 h2 using 1
      funext k
      fin_cases k <;> simp [h1, h2]
    have e0 := heq u.val hr
    rw [hσ, eval₂_eq_eval_map, map_form] at e0
    exact hu.2 (range u.val _ _ hr (by rw [hσ]; exact nod.infinity _ e0))
  case first =>
    have : IsReduced U.V.X := Smooth.isReduced U.V.π
    apply eq_zero_of_marked U.V
    intro s u
    have hc := U.chart s u
    rw [viewU] at hc
    have h0 := heq _ hc
    rw [SFT.Hom.pt_over, u.property] at h0
    have hd : (planeEval U.V U.x U.y).comp dehom = eval₂Hom (Sp.adj U.V.π) ![U.y, 1, U.x] := by
      ext i
      · simp [planeEval, dehom]
      · fin_cases i <;> simp [planeEval, dehom]
    have hd' : planeEval U.V U.x U.y (dehom (form (r.p.ψ ∘ W.a))) =
        eval₂Hom (Sp.adj U.V.π) ![U.y, 1, U.x] (form (r.p.ψ ∘ W.a)) := by
      rw [← hd]
      rfl
    rw [hd', coe_eval₂Hom, hom_eval₂]
    convert h0 using 2
    · ext a
      rw [RingHom.comp_apply, Scheme.pt.evalΓ_adj, u.property]
    · funext i
      fin_cases i <;> simp
  case xt =>
    have : IsReduced W'.X := Smooth.isReduced W'.π
    rw [← sub_eq_zero]
    apply eq_zero_of_marked W'
    intro s w
    rw [map_sub, map_mul, map_one, ← Scheme.pt.evalΓ_pt, ← Scheme.pt.evalΓ_pt, (cross s w).1,
      sub_self]
  case ty =>
    have : IsReduced W'.X := Smooth.isReduced W'.π
    rw [← sub_eq_zero]
    apply eq_zero_of_marked W'
    intro s w
    rw [map_sub, map_mul, ← Scheme.pt.evalΓ_pt, ← Scheme.pt.evalΓ_pt, ← Scheme.pt.evalΓ_pt,
      (cross s w).2, sub_self]

/-- On the overlap t is a unit. By homogeneity the y-partial is
therefore a unit there too. Use the plane relation to write P dx + Q dy
as its numerator times dx/F_y. The coefficient identity Z.eqn holds
over J.A by hall_ext applied to each coefficient. Apply low_transition
and high_transition to each summand using the same chosenSplits as
r.face. Sum their other-chart forms and primitives with weights Z.W.
For a low column, Z.adapted on the corresponding basis vector kills
all high weights at every mark, so their sum vanishes over J.A. -/
theorem infinity_forms {κ : Type} [Fintype κ] (Z : Numerators (r.face e) κ)
    (D : U.Infinity (r.p.ψ ∘ W.a)) :
    ∃ (v : κ → (rd (Sp.adj D.V.π)).cdga.Piece 1) (f : κ → Γ(D.W.X, ⊤)),
      (∀ k, Column.restrictForm D.a (U.differential (Z.P k) (Z.Q k)) -
        Column.restrictForm D.b (v k) = (rd (Sp.adj D.W.π)).dx₁ (f k)) ∧
      ∀ k ∈ Z.low, f k = 0 := by
  sorry

end PlaneSpread.Source
end SectionConjecture.LogBound.PlaneAnchor.Relative
