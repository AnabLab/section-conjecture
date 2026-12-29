import SectionConjecture.LogBound.PlaneAnchor.IncidenceFromPlane
import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import SectionConjecture.LogBound.PlaneAnchor.PlaneCart
import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation

/-!
# The descent of the plane configuration to a chart

Step I.2 of piece I of input 1 (`Prefix`, #2920; C2.1–C2.16 of the plan on #2721): the spread.
With `PlaneSpread.of_field` (`PlaneFieldSpread`), this is the half of I.2 that produces the
`PlaneSpread` consumed by `PlaneSpread.incidence`.

`PlaneSpread.descend`: a configuration over a field with an injective complex point is defined
over every ring `R'` that reads a finite set of its elements through an injective complex point,
after inverting one function. It has the same complex fibre, the same marked points and the same
map into the abelian variety, the plane model of the descended form, and node coordinates over
`R` with the inverted function as common denominator.

In the application the field is the node field over the function field of the scalar open
(route (c) of piece IV). `R` is
the ring of IV's cover chart, read at its generic mark. `R'` is its localization at the descended
denominator, a Hall given by `Pass.inlet_mark`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence PlaneEquation

/-- The labels of a configuration moved along equivalences of the self-node and attachment
labels. -/
def labelMap {o a o' a' : Type} (eo : o ≃ o') (ea : a ≃ a') :
    ((o ⊕ a) ⊕ Unit) ⊕ Unit → ((o' ⊕ a') ⊕ Unit) ⊕ Unit :=
  Sum.map (Sum.map (Sum.map eo ea) id) id

lemma labelMap_refl {o a : Type} : labelMap (Equiv.refl o) (Equiv.refl a) = id := by
  funext e
  rcases e with ((e | e) | e) | e <;> rfl

namespace PlaneSpread

namespace Descent

open SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Spread

section Carts

variable {S T U : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}

/-- Cancel a cartesian square on the right: if `P → A` over `w = u ≫ v` and `Q → A` over `v`
are cartesian, so is the induced `P → Q` over `u`. -/
def cancel {P : SFT S} {Q : SFT T} {A : SFT U} (p : SFT.Cart w P A) (q : SFT.Cart v Q A)
    (e : u ≫ v = w) : SFT.Cart u P Q where
  hom := q.pb.lift p.hom (P.π ≫ u) (by rw [p.over, Category.assoc, e])
  pb := IsPullback.of_right (by rw [q.pb.lift_fst, e]; exact p.pb) (q.pb.lift_snd _ _ _) q.pb

@[reassoc (attr := simp)]
lemma cancel_hom {P : SFT S} {Q : SFT T} {A : SFT U} (p : SFT.Cart w P A) (q : SFT.Cart v Q A)
    (e : u ≫ v = w) : (cancel p q e).hom ≫ q.hom = p.hom :=
  q.pb.lift_fst _ _ _

/-- Compatibility of two maps along cancelled squares. -/
lemma comm_cancel {P P' : SFT S} {Q Q' : SFT T} {A A' : SFT U}
    {p : SFT.Cart w P A} {p' : SFT.Cart w P' A'} {q : SFT.Cart v Q A} {q' : SFT.Cart v Q' A'}
    (a : SFT.Cart u P Q) (a' : SFT.Cart u P' Q') (ha : a.hom ≫ q.hom = p.hom)
    (ha' : a'.hom ≫ q'.hom = p'.hom) {f : P ⟶ P'} {g : Q ⟶ Q'} {h : A ⟶ A'}
    (hp : p.Comm p' f h) (hq : q.Comm q' g h) : a.Comm a' f g := by
  show f.hom ≫ a'.hom = a.hom ≫ g.hom
  apply q'.pb.hom_ext
  · rw [Category.assoc, ha', hp.eq, Category.assoc, hq.eq, reassoc_of% ha]
  · simp only [Category.assoc, SFT.Cart.over, SFT.Hom.over, SFT.Hom.over_assoc]

end Carts

/-- Two points of a projective space over `B` agreeing after an injective map agree. -/
lemma pspace_pt_eq {B K : Type} [CommRing B] [CommRing K] (f : B →+* K)
    (hf : Function.Injective f) {ι : Type} [Finite ι] {x y : (PSpace ι).pt B}
    (h : x.map f = y.map f) : x = y := by
  have : IsSchemeTheoreticallyDominant (Sp.map f) := dense_specMap (CommRingCat.ofHom f) hf
  exact Scheme.pt.ext (ext_of_dense (terminal.from (PSpace ι)) (terminal.hom_ext _ _)
    (Sp.map f) (congrArg Scheme.pt.hom h))

/-- A unimodular vector over `B` represents a point of the plane if it does after an injective
map. -/
lemma rep_of_map {B K : Type} [CommRing B] [CommRing K] (f : B →+* K)
    (hf : Function.Injective f) {y : (PSpace (Fin 3)).pt B} {v : Fin 3 → B}
    (hv : PSpace.Unimod v) (h : PSpace.Rep (y.map f) (f ∘ v)) : PSpace.Rep y v := by
  have e : y = PSpace.ofVec v hv :=
    pspace_pt_eq f hf (by rw [PSpace.map_ofVec]; exact h.ofVec_eq.symm)
  rw [e]
  exact PSpace.rep_ofVec v hv

/-- The value of a section at a complex point, read through a map to a scheme, is the image of
a point over `B` when the section is the base change of one over `B`. -/
lemma pt_section {R' B : Type} [CommRing R'] [CommRing B] (f : B →+* R') {Q : SchFT R'}
    {X : Scheme.{0}} (K : Q.X ⟶ X) (σ : SFT.base (Sp R') ⟶ Q) (y : X.pt B)
    (h : σ.hom ≫ K = Sp.map f ≫ y.hom) (t : (Sp R').pt ℂ) (w : (SFT.base (Sp R')).pt t) :
    K.pt (σ.an t w).val = y.map (t.toRingHom.comp f) := by
  have hw : w.val = t := (Scheme.pt.pt_id _).symm.trans w.property
  apply Scheme.pt.ext
  change (w.val.hom ≫ σ.hom) ≫ K = Sp.map (t.toRingHom.comp f) ≫ y.hom
  rw [Category.assoc, h, Sp.map_comp_assoc, hw]
  congr 1
  exact (Sp.map_pre t.hom).symm

/-- The curve point of the true branch at a label. -/
def curveSec {R : Type} [CommRing R] {o a : Type} (D : Data R o a) :
    Lab o a → (SFT.base (Sp R) ⟶ D.C)
  | .inl (.inl (.inl e)) => D.r true e
  | .inl (.inl (.inr e)) => D.b e
  | .inl (.inr _) => D.Q
  | .inr _ => D.P

lemma planeNode_eq {R : Type} [CommRing R] {o a : Type} (D : Data R o a) (t : (Sp R).pt ℂ)
    (e : Lab o a) (w : (SFT.base (Sp R)).pt t) :
    planeNode D.φ D.ℓ D.r D.b D.k D.Q D.P D.jQ D.jP e w = (curveSec D e ≫ D.φ).an t w := by
  rcases e with ((e | e) | e) | e <;> rfl

/-- The pulled back configuration along `f`, with a given cartesian plane image. -/
def _root_.SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Spread.Data.pullZ
    {R R' : Type} [CommRing R] [CommRing R'] {o a : Type} (D : Data R o a)
    (f : R →+* R') (Z : SchFT R') (z : SFT.Cart (Sp.map f) Z D.Z) : Data R' o a where
  C := D.C.baseChange (Sp.map f)
  L := D.L.baseChange (Sp.map f)
  Z := Z
  φ := (D.C.cart (Sp.map f)).liftMap z D.φ
  ℓ := (D.L.cart (Sp.map f)).liftMap z D.ℓ
  r b e := (SFT.Cart.base (Sp.map f)).liftMap (D.C.cart (Sp.map f)) (D.r b e)
  b e := (SFT.Cart.base (Sp.map f)).liftMap (D.C.cart (Sp.map f)) (D.b e)
  k e := (SFT.Cart.base (Sp.map f)).liftMap (D.L.cart (Sp.map f)) (D.k e)
  Q := (SFT.Cart.base (Sp.map f)).liftMap (D.C.cart (Sp.map f)) D.Q
  P := (SFT.Cart.base (Sp.map f)).liftMap (D.C.cart (Sp.map f)) D.P
  jQ := (SFT.Cart.base (Sp.map f)).liftMap (D.L.cart (Sp.map f)) D.jQ
  jP := (SFT.Cart.base (Sp.map f)).liftMap (D.L.cart (Sp.map f)) D.jP
  hr e := (((SFT.Cart.base _).comm_liftMap _ _).comp ((D.C.cart _).comm_liftMap z D.φ)).unique
    (by
      rw [D.hr e]
      exact ((SFT.Cart.base _).comm_liftMap _ _).comp ((D.C.cart _).comm_liftMap z D.φ))
  hb e := (((SFT.Cart.base _).comm_liftMap _ _).comp ((D.C.cart _).comm_liftMap z D.φ)).unique
    (by
      rw [D.hb e]
      exact ((SFT.Cart.base _).comm_liftMap _ _).comp ((D.L.cart _).comm_liftMap z D.ℓ))
  hQ := (((SFT.Cart.base _).comm_liftMap _ _).comp ((D.C.cart _).comm_liftMap z D.φ)).unique
    (by
      rw [D.hQ]
      exact ((SFT.Cart.base _).comm_liftMap _ _).comp ((D.L.cart _).comm_liftMap z D.ℓ))
  hP := (((SFT.Cart.base _).comm_liftMap _ _).comp ((D.C.cart _).comm_liftMap z D.φ)).unique
    (by
      rw [D.hP]
      exact ((SFT.Cart.base _).comm_liftMap _ _).comp ((D.L.cart _).comm_liftMap z D.ℓ))

lemma curveSec_pullZ {R R' : Type} [CommRing R] [CommRing R'] {o a : Type} (D : Data R o a)
    (f : R →+* R') (Z : SchFT R') (z : SFT.Cart (Sp.map f) Z D.Z) (e : Lab o a) :
    curveSec (D.pullZ f Z z) e =
      (SFT.Cart.base (Sp.map f)).liftMap (D.C.cart (Sp.map f)) (curveSec D e) := by
  rcases e with ((e | e) | e) | e <;> rfl

/-- The fibre tests transfer along cartesian squares compatible with all the data. -/
lemma good_iff_of_cart {R R' : Type} [CommRing R] [CommRing R'] {o a : Type} (D : Data R o a)
    (D' : Data R' o a) (f : R →+* R') (cC : SFT.Cart (Sp.map f) D'.C D.C)
    (cL : SFT.Cart (Sp.map f) D'.L D.L) (cZ : SFT.Cart (Sp.map f) D'.Z D.Z)
    (hφ : cC.Comm cZ D'.φ D.φ) (hℓ : cL.Comm cZ D'.ℓ D.ℓ)
    (hr : ∀ z e, (SFT.Cart.base (Sp.map f)).Comm cC (D'.r z e) (D.r z e))
    (hb : ∀ e, (SFT.Cart.base (Sp.map f)).Comm cC (D'.b e) (D.b e))
    (hk : ∀ e, (SFT.Cart.base (Sp.map f)).Comm cL (D'.k e) (D.k e))
    (hQ : (SFT.Cart.base (Sp.map f)).Comm cC D'.Q D.Q)
    (hP : (SFT.Cart.base (Sp.map f)).Comm cC D'.P D.P)
    (hjQ : (SFT.Cart.base (Sp.map f)).Comm cL D'.jQ D.jQ)
    (hjP : (SFT.Cart.base (Sp.map f)).Comm cL D'.jP D.jP) (t : (Sp R').pt ℂ) :
    D'.Good t ↔ D.Good ((Sp.map f).pt t) := by
  let eN : (D'.nod t).N ≃ (D.nod ((Sp.map f).pt t)).N :=
    Equiv.sumCongr (cC.ptEquiv t) (cL.ptEquiv t)
  let eE : (D'.nod t).E ≃ (D.nod ((Sp.map f).pt t)).E :=
    Equiv.sigmaCongrRight fun _ => (SFT.Cart.base (Sp.map f)).ptEquiv t
  let eZ : (D'.nod t).Z ≃ (D.nod ((Sp.map f).pt t)).Z := cZ.ptEquiv t
  have hπ : ∀ y, (D.nod ((Sp.map f).pt t)).π (eN y) = eZ ((D'.nod t).π y) := by
    rintro (y | y)
    · exact (hφ.pt y).symm
    · exact (hℓ.pt y).symm
  have hbr : ∀ z q, (D.nod ((Sp.map f).pt t)).br z (eE q) = eN ((D'.nod t).br z q) := by
    rintro z ⟨((e | e) | e) | e, w⟩ <;> cases z
    all_goals first
      | exact congrArg Sum.inl ((hr _ e).pt w).symm
      | exact congrArg Sum.inl ((hb e).pt w).symm
      | exact congrArg Sum.inr ((hk e).pt w).symm
      | exact congrArg Sum.inl (hQ.pt w).symm
      | exact congrArg Sum.inr (hjQ.pt w).symm
      | exact congrArg Sum.inl (hP.pt w).symm
      | exact congrArg Sum.inr (hjP.pt w).symm
  have hi : ∀ q, (D.nod ((Sp.map f).pt t)).i (eE q) = eZ ((D'.nod t).i q) := fun q => by
    show (D.nod _).π ((D.nod _).br true (eE q)) = eZ ((D'.nod t).π ((D'.nod t).br true q))
    rw [hbr, hπ]
  exact ⟨fun h => h.map eN eE eZ hπ hi hbr, fun h => h.comap eN eE eZ hπ hi hbr⟩

/-- A plane configuration with its fibre tests at an injective point. -/
def toPlaneSpread {R : Type} [CommRing R] {o a : Type} [Fintype o] [Fintype a] (D : Data R o a)
    [Smooth D.C.π] [IsProjective D.C.π] [Smooth D.L.π] [IsProjective D.L.π] (x : R →+* ℂ)
    [PathConnectedSpace (D.C.pt (Sp.pt x))] (hx : Function.Injective x)
    (h : D.Good (Sp.pt x)) : PlaneSpread R x where
  C := D.C
  L := D.L
  Z := D.Z
  φ := D.φ
  ℓ := D.ℓ
  o := o
  a := a
  r := D.r
  b := D.b
  k := D.k
  Q := D.Q
  P := D.P
  jQ := D.jQ
  jP := D.jP
  hr := D.hr
  hb := D.hb
  hQ := D.hQ
  hP := D.hP
  generic := hx
  off₀ z hz := h.1 z (by rintro ⟨⟨e, w⟩, he⟩; exact hz e w he.symm)
  over₀ e w y hy := h.2.1 ⟨e, w⟩ y hy
  node₀ e e' w he := congrArg Sigma.fst (@h.2.2 ⟨e, w⟩ ⟨e', w⟩ he)

/-- The elements of `E` that a ring `R'` reads through an injective point `x'`, after inverting
`g δ`, form an `E₀`-algebra map from the subalgebra they generate. -/
lemma exists_reading {E₀ E R R' : Type} [Field E₀] [Field E] [Algebra E₀ E] [CommRing R]
    [Algebra E₀ R] [CommRing R'] [Algebra E₀ R'] (ε : E →+* ℂ) (s : Set E) (x : R →+* ℂ)
    (hE₀ : ∀ c : E₀, x (algebraMap E₀ R c) = ε (algebraMap E₀ E c)) {δ : R}
    (hδ : ∀ f ∈ s, ∃ u, x u = ε f * x δ) (g : R →ₐ[E₀] R') (x' : R' →+* ℂ)
    (hx : x'.comp g.toRingHom = x) (hu : IsUnit (g δ)) (hinj : Function.Injective x') :
    ∃ h : Algebra.adjoin E₀ s →ₐ[E₀] R', ∀ b, x' (h b) = ε b := by
  have hx' : ∀ r, x' (g r) = x r := fun r => RingHom.congr_fun hx r
  let P : Subalgebra E₀ E :=
    { carrier := {b | ∃ r, x' r = ε b}
      mul_mem' := fun {_ _} ⟨r, hr⟩ ⟨q, hq⟩ => ⟨r * q, by rw [map_mul, map_mul, hr, hq]⟩
      add_mem' := fun {_ _} ⟨r, hr⟩ ⟨q, hq⟩ => ⟨r + q, by rw [map_add, map_add, hr, hq]⟩
      algebraMap_mem' := fun c => ⟨algebraMap E₀ R' c, by rw [← g.commutes, hx', hE₀]⟩ }
  have hle : Algebra.adjoin E₀ s ≤ P := Algebra.adjoin_le fun f hf => by
    obtain ⟨u, hu'⟩ := hδ f hf
    refine ⟨g u * ↑hu.unit⁻¹, ?_⟩
    rw [map_mul, hx', hu', mul_assoc, ← hx' δ, ← map_mul, hu.mul_val_inv, map_one, mul_one]
  choose k hk using fun b : Algebra.adjoin E₀ s => hle b.2
  refine ⟨{ toFun := k
            map_one' := hinj (by rw [hk, map_one, OneMemClass.coe_one, map_one])
            map_mul' := fun a b => hinj (by rw [hk, map_mul, hk, hk, MulMemClass.coe_mul,
              map_mul])
            map_zero' := hinj (by rw [hk, map_zero, ZeroMemClass.coe_zero, map_zero])
            map_add' := fun a b => hinj (by rw [hk, map_add, hk, hk, AddMemClass.coe_add,
              map_add])
            commutes' := fun c => hinj (by
              rw [hk, ← g.commutes, hx', hE₀]
              rfl) }, hk⟩

end Descent

end PlaneSpread

namespace PlaneSpread

namespace Descent

open SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Spread
open OAI.NumberTheory.Transcendence.Spread

/-- **The configuration over a finitely generated subalgebra.** The curve, the line, the plane
image, all the sections and the map into `Y` descend to the subalgebra `B ⊆ E` generated by a
finite set `s ⊇ c`, with smoothness and projectivity; the plane image of the descent is a base
change of the model of the coefficients over `B`, compatibly with every further base change.
This is the spreading out of `spread_pointed_curve` along the tower `RingTower.fg E₀ E`. -/
theorem exists_stage {E₀ E : Type} [Field E₀] [Field E] [Algebra E₀ E] {ε : E →+* ℂ}
    (S : PlaneSpread E ε) (Y : SchFT E₀)
    (j : S.C ⟶ Y.baseChange (Sp.map (algebraMap E₀ E))) {d : ℕ} (a₀ : Terms d → E)
    (m₀ : S.Z ≅ (model a₀).sft) (c : Finset E) (hc : ∀ i, a₀ i ∈ c) :
    ∃ s : Finset E, c ⊆ s ∧
      ∃ (D : Data (Algebra.adjoin E₀ (s : Set E)) S.o S.a)
        (cC : SFT.Cart (Sp.map (Algebra.adjoin E₀ (s : Set E)).val.toRingHom) S.C D.C)
        (cL : SFT.Cart (Sp.map (Algebra.adjoin E₀ (s : Set E)).val.toRingHom) S.L D.L)
        (cZ : SFT.Cart (Sp.map (Algebra.adjoin E₀ (s : Set E)).val.toRingHom) S.Z D.Z)
        (YB : SchFT (Algebra.adjoin E₀ (s : Set E)))
        (yB : SFT.Cart (Sp.map (algebraMap E₀ (Algebra.adjoin E₀ (s : Set E)))) YB Y)
        (cY : SFT.Cart (Sp.map (Algebra.adjoin E₀ (s : Set E)).val.toRingHom)
          (Y.baseChange (Sp.map (algebraMap E₀ E))) YB)
        (jB : D.C ⟶ YB) (aB : Terms d → Algebra.adjoin E₀ (s : Set E))
        (J : D.Z.X ⟶ PSpace (Fin 3)),
        Smooth D.C.π ∧ IsProjective D.C.π ∧ Smooth D.L.π ∧ IsProjective D.L.π ∧
        cC.Comm cZ S.φ D.φ ∧ cL.Comm cZ S.ℓ D.ℓ ∧
        (∀ z e, (SFT.Cart.base _).Comm cC (S.r z e) (D.r z e)) ∧
        (∀ e, (SFT.Cart.base _).Comm cC (S.b e) (D.b e)) ∧
        (∀ e, (SFT.Cart.base _).Comm cL (S.k e) (D.k e)) ∧
        (SFT.Cart.base _).Comm cC S.Q D.Q ∧ (SFT.Cart.base _).Comm cC S.P D.P ∧
        (SFT.Cart.base _).Comm cL S.jQ D.jQ ∧ (SFT.Cart.base _).Comm cL S.jP D.jP ∧
        cY.hom ≫ yB.hom = (Y.cart _).hom ∧ cC.Comm cY j jB ∧
        (∀ i, (aB i : E) = a₀ i) ∧ cZ.hom ≫ J = m₀.hom.hom ≫ (model a₀).j ∧
        ∀ {R' : Type} [CommRing R'] (h : Algebra.adjoin E₀ (s : Set E) →+* R')
          (a' : Terms d → R'), (∀ i, h (aB i) = a' i) →
          ∃ z : SFT.Cart (Sp.map h) (model a').sft D.Z, (model a').j = z.hom ≫ J := by
  classical
  let T := (RingTower.fg E₀ E).spec
  let Bc := Algebra.adjoin E₀ (c : Set E)
  have : Algebra.FiniteType E₀ Bc := RingTower.finiteType_fg E₀ E c
  have : IsNoetherianRing Bc := Algebra.FiniteType.isNoetherianRing E₀ Bc
  let aC : Terms d → Bc := fun i => ⟨a₀ i, Algebra.subset_adjoin (hc i)⟩
  let M : SchFT Bc := (model aC).sft
  have fpM : IsFP M.π := .mk
  have fpY : IsFP Y.π := .mk
  have fpC : IsFP S.C.π := .mk
  have fpL : IsFP S.L.π := .mk
  -- The family of plane models and the family of `Y`, both base changes of fixed schemes.
  have hbZ : FixedBase T (fun i : Scope c => T.map i.le) := fun i _ h => T.map_comp i.le h
  let UZ := hbZ.unif (fun i => M.cart (T.map i.le)) fpM
  let β : T.obj ↑c ⟶ Sp E₀ := Sp.map (algebraMap E₀ Bc)
  have hbY : FixedBase T (fun i : Scope c => T.map i.le ≫ β) := fun i _ h => by
    rw [T.map_comp_assoc]
  let UY := hbY.unif (fun i => Y.cart (T.map i.le ≫ β)) fpY
  -- The generic values.
  obtain ⟨gc, hgc⟩ := plane_cart Bc.val.toRingHom aC a₀ (fun _ => rfl)
  let isoZ : S.Z ≅ M.baseChange (T.map (⊤ : Scope c).le) :=
    m₀ ≪≫ gc.iso ((M.cart (T.map (⊤ : Scope c).le)).cast rfl)
  have hbtop : T.map (⊤ : Scope c).le ≫ β = Sp.map (algebraMap E₀ E) := by
    show Sp.map Bc.val.toRingHom ≫ Sp.map (algebraMap E₀ Bc) = _
    rw [← Sp.map_comp]
    rfl
  let isoY : Y.baseChange (Sp.map (algebraMap E₀ E)) ≅ Y.baseChange (T.map (⊤ : Scope c).le ≫ β) :=
    (Y.cart _).iso ((Y.cart _).cast hbtop)
  -- Spread the curve and the line.
  obtain ⟨e₁, h₁, XC, ⟨UC⟩⟩ := (spread_obj_from T S.C fpC c).exists
  obtain ⟨e₂, h₂, XL, ⟨UL⟩⟩ := (spread_obj_from T S.L fpL e₁).exists
  -- Spread the maps and the sections.
  obtain ⟨e₃, h₃, ⟨φL, hφL⟩, ⟨ℓL, hℓL⟩, ⟨jL, hjL⟩, hrL, hbL, hkL, ⟨QL, hQL⟩, ⟨PL, hPL⟩,
      ⟨jQL, hjQL⟩, ⟨jPL, hjPL⟩⟩ :=
    (((UC.res h₂).spread_hom (UZ.res (h₁.trans h₂)) (S.φ ≫ isoZ.hom)).and
    ((UL.spread_hom (UZ.res (h₁.trans h₂)) (S.ℓ ≫ isoZ.hom)).and
    (((UC.res h₂).spread_hom (UY.res (h₁.trans h₂)) (j ≫ isoY.hom)).and
    ((From.all fun p : Bool × S.o => (Unif.base T e₂).spread_hom (UC.res h₂) (S.r p.1 p.2)).and
    ((From.all fun e : S.a => (Unif.base T e₂).spread_hom (UC.res h₂) (S.b e)).and
    ((From.all fun e : S.a => (Unif.base T e₂).spread_hom UL (S.k e)).and
    (((Unif.base T e₂).spread_hom (UC.res h₂) S.Q).and
    (((Unif.base T e₂).spread_hom (UC.res h₂) S.P).and
    (((Unif.base T e₂).spread_hom UL S.jQ).and
    ((Unif.base T e₂).spread_hom UL S.jP)))))))))).exists
  -- Spread smoothness, projectivity and the equalities.
  have p₁ := ((UC.res h₂).res h₃).spread @Smooth (inferInstanceAs (Smooth S.C.π))
  have p₂ := ((UC.res h₂).res h₃).spread @IsProjective (inferInstanceAs (IsProjective S.C.π))
  have p₃ := (UL.res h₃).spread @Smooth (inferInstanceAs (Smooth S.L.π))
  have p₄ := (UL.res h₃).spread @IsProjective (inferInstanceAs (IsProjective S.L.π))
  have q₁ := Filter.eventually_all.mpr fun e : S.o =>
    ((hrL (true, e)).choose_spec.comp hφL).eq ((hrL (false, e)).choose_spec.comp hφL)
      (show S.r true e ≫ (S.φ ≫ isoZ.hom) = S.r false e ≫ (S.φ ≫ isoZ.hom) by
        rw [← Category.assoc, S.hr e, Category.assoc])
  have q₂ := Filter.eventually_all.mpr fun e : S.a =>
    ((hbL e).choose_spec.comp hφL).eq ((hkL e).choose_spec.comp hℓL)
      (show S.b e ≫ (S.φ ≫ isoZ.hom) = S.k e ≫ (S.ℓ ≫ isoZ.hom) by
        rw [← Category.assoc, S.hb e, Category.assoc])
  have q₃ := (hQL.comp hφL).eq (hjQL.comp hℓL)
      (show S.Q ≫ (S.φ ≫ isoZ.hom) = S.jQ ≫ (S.ℓ ≫ isoZ.hom) by
        rw [← Category.assoc, S.hQ, Category.assoc])
  have q₄ := (hPL.comp hφL).eq (hjPL.comp hℓL)
      (show S.P ≫ (S.φ ≫ isoZ.hom) = S.jP ≫ (S.ℓ ≫ isoZ.hom) by
        rw [← Category.assoc, S.hP, Category.assoc])
  obtain ⟨i₀, hi₀, H⟩ := eventually_stages.mp
    (p₁.and (p₂.and (p₃.and (p₄.and (q₁.and (q₂.and (q₃.and q₄)))))))
  obtain ⟨s, hs, rfl⟩ := Scope.exists_of hi₀
  obtain ⟨sm₁, pr₁, sm₂, pr₂, eq₁, eq₂, eq₃, eq₄⟩ := H _ le_rfl
  have hcs : c ⊆ s := h₁.trans (h₂.trans (h₃.trans hs))
  let i : Scope e₃ := Scope.of s hs
  let iZ : Scope c := (i.up h₃).up (h₁.trans h₂)
  let incl : Bc →ₐ[E₀] Algebra.adjoin E₀ (s : Set E) :=
    Subalgebra.inclusion (Algebra.adjoin_mono (show (c : Set E) ⊆ s from hcs))
  have hiZ : T.map iZ.le = Sp.map incl.toRingHom := rfl
  have hsY : T.map iZ.le ≫ β = Sp.map (algebraMap E₀ (Algebra.adjoin E₀ (s : Set E))) := by
    show Sp.map incl.toRingHom ≫ Sp.map (algebraMap E₀ Bc) = _
    rw [← Sp.map_comp]
    rfl
  let D : Data (Algebra.adjoin E₀ (s : Set E)) S.o S.a :=
    { C := XC.val ((i.up h₃).up h₂)
      L := XL.val (i.up h₃)
      Z := M.baseChange (T.map iZ.le)
      φ := φL.val i
      ℓ := ℓL.val i
      r := fun z e => (hrL (z, e)).choose.val i
      b := fun e => (hbL e).choose.val i
      k := fun e => (hkL e).choose.val i
      Q := QL.val i
      P := PL.val i
      jQ := jQL.val i
      jP := jPL.val i
      hr := eq₁
      hb := eq₂
      hQ := eq₃
      hP := eq₄ }
  let cC : SFT.Cart (Sp.map (Algebra.adjoin E₀ (s : Set E)).val.toRingHom) S.C D.C :=
    ((UC.res h₂).res h₃).cart (le_top : i ≤ ⊤)
  let cL : SFT.Cart (Sp.map (Algebra.adjoin E₀ (s : Set E)).val.toRingHom) S.L D.L :=
    (UL.res h₃).cart (le_top : i ≤ ⊤)
  let cZ : SFT.Cart (Sp.map (Algebra.adjoin E₀ (s : Set E)).val.toRingHom) S.Z D.Z :=
    ((SFT.Cart.ofIso isoZ).comp (((UZ.res (h₁.trans h₂)).res h₃).cart (le_top : i ≤ ⊤))).cast
      (Category.id_comp _)
  let cY : SFT.Cart (Sp.map (Algebra.adjoin E₀ (s : Set E)).val.toRingHom)
      (Y.baseChange (Sp.map (algebraMap E₀ E))) (Y.baseChange (T.map iZ.le ≫ β)) :=
    ((SFT.Cart.ofIso isoY).comp (((UY.res (h₁.trans h₂)).res h₃).cart (le_top : i ≤ ⊤))).cast
      (Category.id_comp _)
  let aB : Terms d → Algebra.adjoin E₀ (s : Set E) :=
    fun i => ⟨a₀ i, Algebra.subset_adjoin (hcs (hc i))⟩
  refine ⟨s, hcs, D, cC, cL, cZ, Y.baseChange (T.map iZ.le ≫ β), (Y.cart _).cast hsY, cY,
    jL.val i, aB, (M.cart (T.map iZ.le)).hom ≫ (model aC).j, sm₁, pr₁, sm₂, pr₂, ?_, ?_,
    fun z e => (hrL (z, e)).choose_spec.comm (le_top : i ≤ ⊤),
    fun e => (hbL e).choose_spec.comm (le_top : i ≤ ⊤),
    fun e => (hkL e).choose_spec.comm (le_top : i ≤ ⊤),
    hQL.comm (le_top : i ≤ ⊤), hPL.comm (le_top : i ≤ ⊤), hjQL.comm (le_top : i ≤ ⊤),
    hjPL.comm (le_top : i ≤ ⊤), ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (hφL.comm (le_top : i ≤ ⊤)).eq
  · exact (Category.assoc _ _ _).symm.trans (hℓL.comm (le_top : i ≤ ⊤)).eq
  · exact (Category.assoc _ _ _).trans ((congrArg (isoY.hom.hom ≫ ·)
      (hbY.unif_comp (fun i => Y.cart (T.map i.le ≫ β)) fpY (le_top : iZ ≤ ⊤))).trans
      (SFT.Cart.iso_hom _ ((Y.cart _).cast hbtop)))
  · exact (Category.assoc _ _ _).symm.trans (hjL.comm (le_top : i ≤ ⊤)).eq
  · have e₁ := hbZ.unif_comp (fun i => M.cart (T.map i.le)) fpM (le_top : iZ ≤ ⊤)
    have e₂ := SFT.Cart.iso_hom gc ((M.cart (T.map (⊤ : Scope c).le)).cast rfl)
    exact (Category.assoc _ _ _).trans ((congrArg (isoZ.hom.hom ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (model aC).j) e₁))).trans
      ((Category.assoc _ _ _).trans (congrArg (m₀.hom.hom ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (model aC).j) e₂).trans hgc.symm)))))
  · intro R' _ h a' ha'
    obtain ⟨g, hg⟩ := plane_cart (h.comp incl.toRingHom) aC a' (fun i => ha' i)
    refine ⟨cancel g (M.cart (T.map iZ.le)) (Sp.map_comp h incl.toRingHom).symm, ?_⟩
    exact hg.trans ((congrArg (· ≫ (model aC).j)
      (cancel_hom g (M.cart (T.map iZ.le)) (Sp.map_comp h incl.toRingHom).symm).symm).trans
      (Category.assoc _ _ _))

end Descent

end PlaneSpread

/-- **Descent of the plane configuration** (step I.2, spreading out). Let `S` be a configuration
over a field `E` with an injective complex point `ε`, with:
* a map `j` of its curve into the base change of `Y` over the subfield `E₀`;
* its plane image the plane model of the form `a₀`;
* node coordinates `ν₀`.

Then there is a finite set `F ⊆ E` with the following property. Let `R` be a domain over `E₀` with
an injective complex point `x` that agrees with `ε` on `E₀` and reads every element of `F` as a
fraction. Then there is `δ` with `x δ ≠ 0` such that every `R'` under `R` that inverts `δ`, with an
injective complex point `x'` extending `x`, carries a configuration `S'` with:
* the same labels;
* the descended map `j'`;
* the plane model of the descended form `a'`;
* node coordinates `ν` over `R` with common denominator `δ`;
* one complex curve `D` (and `DY` for `Y`) that is the fibre of both `S'.C` at `x'` and `S.C` at
  `ε`, compatibly with `P`, `Q` and the two maps into `Y`;
* on `D`, and on a common fibre `DL` of the two joining lines, the two plane maps into `P²` agree
  (so the joining line and the projection of piece I carry over, `PlaneSpread.Source`).

Proof: the configuration is of finite presentation over `E`. It descends with all its maps and
sections to a finitely generated `E₀`-subalgebra `B` of `E` (the tower `RingTower.fg`,
`spread_obj_from`, `Unif.spread_hom`, as in `spread_pointed_curve`), together with smoothness,
projectivity and the equalities. `F` generates `B`, and `x⁻¹ ∘ ε` maps `B` into `R[1/δ]`, which
is well defined since `x` is injective. The fibres of the base changes at `x'` and `ε` are both
the fibre of the configuration over `B` at `ε|_B`, so the fibre tests and the connectedness
carry over. Trperiod 1098–1102 and 1145–1155 (generically, then a shrink), trmark 95–107. -/
theorem PlaneSpread.descend {E₀ E : Type} [Field E₀] [Field E] [Algebra E₀ E] {ε : E →+* ℂ}
    (S : PlaneSpread E ε) (Y : SchFT E₀) (j : S.C ⟶ Y.baseChange (Sp.map (algebraMap E₀ E)))
    {d : ℕ} (a₀ : Terms d → E) (m₀ : S.Z ≅ (model a₀).sft)
    (ν₀ : ((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit → Fin 3 → E)
    (hν₀ : ∀ e w, PSpace.Rep ((model a₀).incl ((m₀.hom.an (Sp.pt ε))
      (planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP e w))) (ε ∘ ν₀ e)) :
    ∃ F : Finset E, ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra E₀ R] (x : R →+* ℂ),
      Function.Injective x → (∀ c : E₀, x (algebraMap E₀ R c) = ε (algebraMap E₀ E c)) →
      (∀ f ∈ F, ∃ u δ : R, x δ ≠ 0 ∧ x u = ε f * x δ) →
      ∃ δ : R, x δ ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] [Algebra E₀ R'] (g : R →ₐ[E₀] R')
        (x' : R' →+* ℂ), x'.comp g.toRingHom = x → IsUnit (g δ) → Function.Injective x' →
        ∃ (S' : PlaneSpread R' x') (eo : S'.o ≃ S.o) (ea : S'.a ≃ S.a)
          (j' : S'.C ⟶ Y.baseChange (Sp.map (algebraMap E₀ R')))
          (a' : Terms d → R') (m' : S'.Z ≅ (model a').sft)
          (ν : ((S'.o ⊕ S'.a) ⊕ Unit) ⊕ Unit → Fin 3 → R)
          (D DY : SchFT ℂ) (cD : SFT.Cart (Sp.map x') D S'.C) (bD : SFT.Cart (Sp.map ε) D S.C)
          (cY : SFT.Cart (Sp.map x') DY (Y.baseChange (Sp.map (algebraMap E₀ R'))))
          (bY : SFT.Cart (Sp.map ε) DY (Y.baseChange (Sp.map (algebraMap E₀ E))))
          (k : D ⟶ DY) (PD QD : SFT.base (Sp ℂ) ⟶ D),
          cD.Comm cY k j' ∧ bD.Comm bY k j ∧
          cY.hom ≫ (Y.cart (Sp.map (algebraMap E₀ R'))).hom =
            bY.hom ≫ (Y.cart (Sp.map (algebraMap E₀ E))).hom ∧
          (SFT.Cart.base _).Comm cD PD S'.P ∧ (SFT.Cart.base _).Comm bD PD S.P ∧
          (SFT.Cart.base _).Comm cD QD S'.Q ∧ (SFT.Cart.base _).Comm bD QD S.Q ∧
          (∀ i, x' (a' i) = ε (a₀ i)) ∧
          (∀ e i, x (ν e i) = ε (ν₀ (labelMap eo ea e) i) * x δ) ∧
          cD.hom ≫ S'.φ.hom ≫ m'.hom.hom ≫ (model a').j =
            bD.hom ≫ S.φ.hom ≫ m₀.hom.hom ≫ (model a₀).j ∧
          (∃ (DL : SchFT ℂ) (cL : SFT.Cart (Sp.map x') DL S'.L) (bL : SFT.Cart (Sp.map ε) DL S.L),
            cL.hom ≫ S'.ℓ.hom ≫ m'.hom.hom ≫ (model a').j =
              bL.hom ≫ S.ℓ.hom ≫ m₀.hom.hom ≫ (model a₀).j) ∧
          ∀ (t : (Sp R').pt ℂ) e w, PSpace.Rep ((model a').incl ((m'.hom.an t)
            (planeNode S'.φ S'.ℓ S'.r S'.b S'.k S'.Q S'.P S'.jQ S'.jP e w)))
            (fun i => t.toRingHom (g (ν e i))) := by
  classical
  -- A nonzero coordinate of each node, to keep the node vectors unimodular.
  have hw : ∀ e, ∃ i, ν₀ e i ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := (hν₀ e ⟨Sp.pt ε, Scheme.pt.pt_id _⟩).unimod.exists_isUnit
    exact ⟨i, fun h => by simp [h] at hi⟩
  choose i₀ hi₀ using hw
  let c : Finset E := (Finset.univ.image a₀ ∪
    Finset.univ.image fun p : (((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit) × Fin 3 => ν₀ p.1 p.2) ∪
    Finset.univ.image fun e => (ν₀ e (i₀ e))⁻¹
  have ha₀c : ∀ i, a₀ i ∈ c := fun i => Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hν₀c : ∀ e i, ν₀ e i ∈ c := fun e i =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(e, i), Finset.mem_univ _, rfl⟩))
  have hinvc : ∀ e, (ν₀ e (i₀ e))⁻¹ ∈ c := fun e =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
  obtain ⟨s, hcs, D, cC, cL, cZ, YB, yB, cY, jB, aB, J, hsC, hpC, hsL, hpL, hφ, hℓ, hr, hb, hk,
    hQ, hP, hjQ, hjP, hyB, hjB, haB, hJ, hz⟩ := Descent.exists_stage S Y j a₀ m₀ c ha₀c
  let B := Algebra.adjoin E₀ (s : Set E)
  let ι : B →+* E := B.val.toRingHom
  have hι : Function.Injective (ε.comp ι) := ε.injective.comp Subtype.val_injective
  have memB : ∀ {f : E}, f ∈ c → f ∈ B := fun hf => Algebra.subset_adjoin (hcs hf)
  let v : (((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit) → Fin 3 → B := fun e i => ⟨ν₀ e i, memB (hν₀c e i)⟩
  -- The node points over `B`.
  let y : (((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit) → (PSpace (Fin 3)).pt B :=
    fun e => ⟨(Descent.curveSec D e ≫ D.φ).hom ≫ J⟩
  have hsec : ∀ e, (SFT.Cart.base (Sp.map ι)).Comm cC (Descent.curveSec S.toData e)
      (Descent.curveSec D e) := by
    rintro (((e | e) | e) | e)
    exacts [hr true e, hb e, hQ, hP]
  have hyrep : ∀ e, PSpace.Rep (y e) (v e) := fun e => by
    have hv : PSpace.Unimod (v e) := PSpace.unimod_of_isUnit (i := i₀ e)
      ⟨⟨v e (i₀ e), ⟨_, memB (hinvc e)⟩, Subtype.ext (mul_inv_cancel₀ (hi₀ e)),
        Subtype.ext (inv_mul_cancel₀ (hi₀ e))⟩, rfl⟩
    refine Descent.rep_of_map (ε.comp ι) hι hv ?_
    let w₀ : (SFT.base (Sp E)).pt (Sp.pt ε) := ⟨Sp.pt ε, Scheme.pt.pt_id _⟩
    have h₁ := hν₀ e w₀
    rw [show planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP e w₀ =
      (Descent.curveSec S.toData e ≫ S.φ).an _ w₀ from Descent.planeNode_eq S.toData _ e w₀] at h₁
    have h₂ := Descent.pt_section ι (m₀.hom.hom ≫ (model a₀).j)
      (Descent.curveSec S.toData e ≫ S.φ) (y e) (by
        change (Descent.curveSec S.toData e).hom ≫ S.φ.hom ≫ m₀.hom.hom ≫ (model a₀).j =
          Sp.map ι ≫ (Descent.curveSec D e).hom ≫ D.φ.hom ≫ J
        rw [← hJ]
        exact (congrArg (fun q => (Descent.curveSec S.toData e).hom ≫ q)
          ((reassoc_of% hφ.eq) J)).trans ((reassoc_of% (hsec e).eq) (D.φ.hom ≫ J)))
        (Sp.pt ε) w₀
    rw [Sp.toRingHom_pt] at h₂
    rw [← h₂]
    exact h₁
  refine ⟨s, fun R _ _ _ x hx hE₀ hF => ?_⟩
  choose! U δf hδf hU using hF
  let δ : R := ∏ f ∈ s, δf f
  have hxδ : x δ ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun f hf => hδf f hf
  have hδ : ∀ f ∈ s, ∃ u, x u = ε f * x δ := fun f hf => ⟨U f * ∏ f' ∈ s.erase f, δf f', by
    simp only [δ, map_mul, map_prod, hU f hf, mul_assoc,
      Finset.mul_prod_erase s (fun f' => x (δf f')) hf]⟩
  refine ⟨δ, hxδ, fun R' _ _ g x' hgx hu hx' => ?_⟩
  obtain ⟨hA, hhA⟩ := Descent.exists_reading ε (s : Set E) x hE₀ hδ g x' hgx hu hx'
  let h : B →+* R' := hA.toRingHom
  have hxh : x'.comp h = ε.comp ι := RingHom.ext hhA
  let a' : Terms d → R' := fun i => h (aB i)
  obtain ⟨z, hzj⟩ := hz h a' (fun _ => rfl)
  let D' := D.pullZ h (model a').sft z
  have hpt : (Sp.map h).pt (Sp.pt x') = (Sp.map ι).pt (Sp.pt ε) := by
    rw [Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt, hxh]
  have : Smooth D'.C.π := (D.C.cart (Sp.map h)).smooth_π
  have : IsProjective D'.C.π := IsProjective.of_isPullback (D.C.cart (Sp.map h)).pb hpC
  have : Smooth D'.L.π := (D.L.cart (Sp.map h)).smooth_π
  have : IsProjective D'.L.π := IsProjective.of_isPullback (D.L.cart (Sp.map h)).pb hpL
  have : PathConnectedSpace (D'.C.pt (Sp.pt x')) :=
    ((cC.ptHomeo hpt.symm).trans ((D.C.cart (Sp.map h)).ptHomeo rfl).symm).pathConnectedSpace
  have hgoodD : D.Good ((Sp.map ι).pt (Sp.pt ε)) :=
    (Descent.good_iff_of_cart D S.toData ι cC cL cZ hφ hℓ hr hb hk hQ hP hjQ hjP
      (Sp.pt ε)).mp (Spread.good S)
  have hgood' : D'.Good (Sp.pt x') :=
    (Descent.good_iff_of_cart D D' h (D.C.cart _) (D.L.cart _) z
      ((D.C.cart _).comm_liftMap z D.φ) ((D.L.cart _).comm_liftMap z D.ℓ)
      (fun _ _ => (SFT.Cart.base _).comm_liftMap _ _)
      (fun _ => (SFT.Cart.base _).comm_liftMap _ _)
      (fun _ => (SFT.Cart.base _).comm_liftMap _ _)
      ((SFT.Cart.base _).comm_liftMap _ _) ((SFT.Cart.base _).comm_liftMap _ _)
      ((SFT.Cart.base _).comm_liftMap _ _) ((SFT.Cart.base _).comm_liftMap _ _)
      (Sp.pt x')).mpr (by rw [hpt]; exact hgoodD)
  let S' : PlaneSpread R' x' := Descent.toPlaneSpread D' x' hx' hgood'
  -- The map into `Y` and the common complex fibre.
  have e₃ : Sp.map h ≫ Sp.map (algebraMap E₀ B) = Sp.map (algebraMap E₀ R') := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map hA.comp_algebraMap
  let yR := Descent.cancel (Y.cart (Sp.map (algebraMap E₀ R'))) yB e₃
  let j' : D'.C ⟶ Y.baseChange (Sp.map (algebraMap E₀ R')) :=
    (D.C.cart (Sp.map h)).liftMap yR jB
  let τ₀ : B →+* ℂ := ε.comp ι
  have e₁ : Sp.map ε ≫ Sp.map ι = Sp.map τ₀ := (Sp.map_comp ε ι).symm
  have e₂ : Sp.map x' ≫ Sp.map h = Sp.map τ₀ := by rw [← Sp.map_comp, hxh]
  let bD := Descent.cancel (D.C.cart (Sp.map τ₀)) cC e₁
  let cD := Descent.cancel (D.C.cart (Sp.map τ₀)) (D.C.cart (Sp.map h)) e₂
  let bY := Descent.cancel (YB.cart (Sp.map τ₀)) cY e₁
  let cY' := Descent.cancel (YB.cart (Sp.map τ₀)) yR e₂
  let k := jB.baseChange (Sp.map τ₀)
  let PD := (SFT.Cart.base (Sp.map τ₀)).liftMap (D.C.cart (Sp.map τ₀)) D.P
  let QD := (SFT.Cart.base (Sp.map τ₀)).liftMap (D.C.cart (Sp.map τ₀)) D.Q
  choose! Ue hUe using hδ
  let ν : (((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit) → Fin 3 → R := fun e i => Ue (ν₀ e i)
  have hbase₁ : (SFT.Cart.base (Sp.map x')).hom ≫ (SFT.Cart.base (Sp.map h)).hom =
      (SFT.Cart.base (Sp.map τ₀)).hom := e₂
  have hbase₂ : (SFT.Cart.base (Sp.map ε)).hom ≫ (SFT.Cart.base (Sp.map ι)).hom =
      (SFT.Cart.base (Sp.map τ₀)).hom := e₁
  let cL₂ := Descent.cancel (D.L.cart (Sp.map τ₀)) (D.L.cart (Sp.map h)) e₂
  let bL₂ := Descent.cancel (D.L.cart (Sp.map τ₀)) cL e₁
  refine ⟨S', Equiv.refl _, Equiv.refl _, j', a', Iso.refl _, ν, _, _, cD, bD, cY', bY, k, PD,
    QD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, cL₂, bL₂, ?_⟩, ?_⟩
  · exact Descent.comm_cancel cD cY' (Descent.cancel_hom _ _ _) (Descent.cancel_hom _ _ _)
      (SFT.comm_baseChange jB _) ((D.C.cart _).comm_liftMap yR jB)
  · exact Descent.comm_cancel bD bY (Descent.cancel_hom _ _ _) (Descent.cancel_hom _ _ _)
      (SFT.comm_baseChange jB _) hjB
  · -- both maps are the base change of `Y` over `B` along `ε ∘ ι`, followed by `yB`
    rw [← Descent.cancel_hom (Y.cart (Sp.map (algebraMap E₀ R'))) yB e₃, ← hyB,
      ← Category.assoc, ← Category.assoc, Descent.cancel_hom (YB.cart (Sp.map τ₀)) yR e₂,
      Descent.cancel_hom (YB.cart (Sp.map τ₀)) cY e₁]
  · exact Descent.comm_cancel (SFT.Cart.base _) cD hbase₁ (Descent.cancel_hom _ _ _)
      ((SFT.Cart.base _).comm_liftMap _ _) ((SFT.Cart.base _).comm_liftMap _ _)
  · exact Descent.comm_cancel (SFT.Cart.base _) bD hbase₂ (Descent.cancel_hom _ _ _)
      ((SFT.Cart.base _).comm_liftMap _ _) hP
  · exact Descent.comm_cancel (SFT.Cart.base _) cD hbase₁ (Descent.cancel_hom _ _ _)
      ((SFT.Cart.base _).comm_liftMap _ _) ((SFT.Cart.base _).comm_liftMap _ _)
  · exact Descent.comm_cancel (SFT.Cart.base _) bD hbase₂ (Descent.cancel_hom _ _ _)
      ((SFT.Cart.base _).comm_liftMap _ _) hQ
  · exact fun i => (hhA (aB i)).trans (congrArg ε (haB i))
  · intro e i
    rcases e with ((e | e) | e) | e <;> exact hUe _ (hcs (hν₀c _ i))
  · -- both are the plane map of the configuration over `B`, read on its fibre at `ε ∘ ι`
    have l1 : cD.hom ≫ (D.C.cart (Sp.map h)).hom = (D.C.cart (Sp.map τ₀)).hom :=
      Descent.cancel_hom _ _ _
    have l2 : bD.hom ≫ cC.hom = (D.C.cart (Sp.map τ₀)).hom := Descent.cancel_hom _ _ _
    have l3 : ((D.C.cart (Sp.map h)).liftMap z D.φ).hom ≫ (model a').j =
        (D.C.cart (Sp.map h)).hom ≫ D.φ.hom ≫ J := by
      rw [hzj]
      exact SFT.Cart.liftMap_hom_assoc (D.C.cart (Sp.map h)) z D.φ J
    change cD.hom ≫ ((D.C.cart (Sp.map h)).liftMap z D.φ).hom ≫
      (𝟙 (model a').sft : (model a').sft ⟶ (model a').sft).hom ≫ (model a').j = _
    rw [SFT.id_hom, Category.id_comp, l3, reassoc_of% l1, ← hJ, reassoc_of% hφ.eq,
      reassoc_of% l2]
  · -- the same for the joining line
    have l1 : cL₂.hom ≫ (D.L.cart (Sp.map h)).hom = (D.L.cart (Sp.map τ₀)).hom :=
      Descent.cancel_hom _ _ _
    have l2 : bL₂.hom ≫ cL.hom = (D.L.cart (Sp.map τ₀)).hom := Descent.cancel_hom _ _ _
    have l3 : ((D.L.cart (Sp.map h)).liftMap z D.ℓ).hom ≫ (model a').j =
        (D.L.cart (Sp.map h)).hom ≫ D.ℓ.hom ≫ J := by
      rw [hzj]
      exact SFT.Cart.liftMap_hom_assoc (D.L.cart (Sp.map h)) z D.ℓ J
    change cL₂.hom ≫ ((D.L.cart (Sp.map h)).liftMap z D.ℓ).hom ≫
      (𝟙 (model a').sft : (model a').sft ⟶ (model a').sft).hom ≫ (model a').j = _
    rw [SFT.id_hom, Category.id_comp, l3, reassoc_of% l1, ← hJ, reassoc_of% hℓ.eq,
      reassoc_of% l2]
  · intro t e w
    have hg : ∀ i, g (ν e i) = g δ * h (v e i) := fun i => hx' (by
      rw [map_mul]
      show x'.comp g.toRingHom (ν e i) = x'.comp g.toRingHom δ * x'.comp h (v e i)
      rw [hgx, hxh]
      exact (hUe _ (hcs (hν₀c e i))).trans (mul_comm _ _))
    have h₂ := Descent.pt_section h (model a').j (Descent.curveSec D' e ≫ D'.φ) (y e) (by
        change (Descent.curveSec D' e).hom ≫ D'.φ.hom ≫ (model a').j =
          Sp.map h ≫ (Descent.curveSec D e).hom ≫ D.φ.hom ≫ J
        rw [hzj, show Descent.curveSec D' e = _ from Descent.curveSec_pullZ D h (model a').sft z e]
        exact (congrArg (fun q => ((SFT.Cart.base (Sp.map h)).liftMap (D.C.cart (Sp.map h))
            (Descent.curveSec D e)).hom ≫ q)
            (SFT.Cart.liftMap_hom_assoc (D.C.cart (Sp.map h)) z D.φ J)).trans
          (SFT.Cart.liftMap_hom_assoc (SFT.Cart.base (Sp.map h)) (D.C.cart (Sp.map h))
            (Descent.curveSec D e) (D.φ.hom ≫ J))) t w
    have h₃ : (model a').incl ((Iso.refl S'.Z).hom.an t
        (planeNode S'.φ S'.ℓ S'.r S'.b S'.k S'.Q S'.P S'.jQ S'.jP e w)) =
        (y e).map (t.toRingHom.comp h) := by
      rw [← h₂, ← Descent.planeNode_eq D' t e w]
      rfl
    convert ((hyrep e).map (t.toRingHom.comp h)).unit_smul (hu.map t.toRingHom).unit using 1
    · exact h₃
    · funext i
      change t.toRingHom (g (ν e i)) = t.toRingHom (g δ) * t.toRingHom (h (v e i))
      rw [hg, map_mul]

end SectionConjecture.LogBound.PlaneAnchor.Relative
