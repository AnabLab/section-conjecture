/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from OAI.NumberTheory.Transcendence.Geo.Proj.Pointed and Geo.Proj.Ample.
-/
import OAI.NumberTheory.Transcendence.Geo.Proj.Pointed
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
import OAI.NumberTheory.Transcendence.Geo.Point.AChart
import OAI.NumberTheory.Transcendence.Geo.Point.SubCart
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.PD.SNC
import OAI.NumberTheory.Transcendence.Geo.Smooth.Shrink
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # A transverse joining section through two marked points

Adapted from OpenAI/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/Transcendence/Geo/Proj/Pointed.lean and Ample.lean.
Here the hyperplane is retained together with its defining form and divisor.

The parameters are homogeneous forms in the coordinates of a fixed closed
embedding. Keep the particular form cutting out the joining divisor, so
subsequent choices of plane coordinates can use the same form.
-/

noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData IsLocalRing

namespace SectionConjecture.LogBound.PlaneAnchor

variable {K : Type} [Field K]

/-- A very ample system and a specified form of degree `n` in this system
whose zero scheme is transverse and contains both marked points. -/
structure JoiningSection (C : SchFT K) (P Q : C.ratPt) (n : ℕ) where
  L : C.X.Line
  veryAmple : L.IsVeryAmple C.π
  ι : Type
  [finite : Finite ι]
  s : ι → C.X.Raw
  gen : L.Generates s
  closed : IsClosedImmersion (prod.lift C.π gen.hom)
  s₀ : MvPolynomial.homogeneousSubmodule ι K n
  I : C.X.IdealSheafData
  stalk : ∀ z, I.stalk z = Ideal.span {C.π.polyRaw s s₀.val z}
  snc : C.π.SNC (fun j : Option Empty => j.elim I Empty.elim)
  left : P.val.support ∈ I.support
  right : Q.val.support ∈ I.support
  affine : IsAffineOpen I.support.compl

namespace JoiningSection

attribute [instance] finite closed

variable {C : SchFT K} {P Q : C.ratPt} {n : ℕ}

/-- Pointed Bertini with two order-two jets, retaining the original
embedding and the homogeneous form chosen by Bertini. -/
theorem exists_of_curve [Infinite K] [Smooth C.π] [IsProjective C.π]
    (hd : ∀ z, C.π.rdim z = 1) (hne : P ≠ Q) (hn : 5 ≤ n) :
    Nonempty (JoiningSection C P Q n) := by
  have := IsProjective.isProper C.π
  have := QuasiCompact.compactSpace_of_compactSpace C.π
  obtain ⟨L, hL⟩ := IsProjective.exists_isVeryAmple C.π
  obtain ⟨ι, _, s, hg, _⟩ := LineBundle.isVeryAmple_iff.mp hL
  have hc : IsClosedImmersion (prod.lift C.π hg.hom) := by
    have : IsProper (prod.lift C.π hg.hom) :=
      (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
    exact ⟨⟨(prod.lift C.π hg.hom).isEmbedding,
      (prod.lift C.π hg.hom).isClosedMap.isClosed_range⟩⟩
  let D : Empty → C.X.IdealSheafData := Empty.elim
  have h : C.π.SNC D := Scheme.Hom.snc_empty.mpr inferInstance
  let x : Bool → C.X.pt K := fun b => cond b P.val Q.val
  have hx (b) : C.π.pt (x b) = Sp.pt (.id K) := by
    cases b
    · exact Q.property
    · exact P.property
  have hinj : Function.Injective x := by
    have e : P.val ≠ Q.val := fun a => hne (Subtype.ext a)
    intro i j
    cases i <;> cases j <;> simp [x, e, Ne.symm e]
  choose u hu hu' using fun i => (h.sncAt _).exists_sliceAt (x i)
    (by rw [hx, Sp.toRingHom_pt]) (by simp [hd, D])
  have hb : ∑ _ : Bool, 2 < n := by simp; omega
  obtain ⟨I, p, sn, hp, hI, hj, -⟩ := h.bertini_poly hg.hasCoords hx hinj hu'
    (m := fun _ => 2) (fun _ => le_refl 2) hb Set.finite_empty (fun _ => Set.notMem_empty _)
  let t := C.π.polyRaw s p
  have ht : (L ^ n).Reg t := C.π.reg_polyRaw hp hg.reg
  have supp (z) : z ∉ I.support ↔ IsUnit (t z) := by
    rw [mem_support_iff_stalk_ne_top, not_ne_iff, hI, Ideal.span_singleton_eq_top]
  have aff : I.support.compl = C.X.unitOpen t := SetLike.ext fun z =>
    (supp z).trans ht.mem_unitOpen.symm
  have mark (i) : (x i).support ∈ I.support := by
    have hi : u i ∈ maximalIdeal _ := fun a => (a.map (x i).evalOs).ne_zero (hu i)
    have hv : t (x i).support ∈ maximalIdeal _ := by
      rw [← sub_sub_cancel (u i) (t (x i).support)]
      exact sub_mem hi (Ideal.pow_le_self (by decide : 2 ≠ 0) (hj i))
    exact by_contra fun a => hv ((supp _).mp a)
  exact ⟨⟨L, hL, ι, s, hg, hc, ⟨p, hp⟩, I, hI, sn, mark true, mark false,
    aff.symm ▸ (hL.isAmple.pow (by omega : 0 < n)).isAffineOpen C.π ht⟩⟩

variable (J : JoiningSection C P Q n)

/-- The raw section used as joining coordinate. -/
abbrev coord := C.π.polyRaw J.s J.s₀.val

theorem regular : (J.L ^ n).Reg J.coord :=
  C.π.reg_polyRaw J.s₀.property J.gen.reg

theorem veryAmple_pow (hn : 0 < n) : (J.L ^ n).IsVeryAmple C.π :=
  J.veryAmple.pow hn

theorem cartier : J.I.IsCartier :=
  J.snc.isCartier none

/-- The joining divisor with its scheme structure. -/
abbrev divisor := C.closedSub J.I

theorem smooth : Smooth J.divisor.π :=
  (SFT.snc_closedSub J.snc none).smooth

theorem reduced : AlgebraicGeometry.IsReduced J.divisor.X := by
  have := J.smooth
  exact Smooth.isReduced J.divisor.π

theorem etale (hd : ∀ z, C.π.rdim z = 1) : Etale J.divisor.π := by
  have := J.smooth
  exact Scheme.Hom.etale_iff_forall_etaleAt.mpr fun z =>
    (J.divisor.π.smoothAt z).etaleAt (SFT.pureDim_closedSub J.snc none hd z)

theorem finite_divisor (hd : ∀ z, C.π.rdim z = 1) : IsFinite J.divisor.π := by
  have := J.etale hd
  have : LocallyQuasiFinite J.divisor.π := by
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    exact top_unique fun z _ => (J.divisor.π.etaleAt z).quasiFiniteAt
  exact IsFinite.of_locallyQuasiFinite J.divisor.π

open scoped nonZeroDivisors in
theorem coord_regular_element (z : C.X) : J.coord z ∈ (C.X.Os z)⁰ :=
  (J.cartier.principal z).of_le_span (J.stalk z).le

theorem s₀_ne_zero : J.s₀ ≠ 0 := by
  intro h
  have hz := nonZeroDivisors.ne_zero (J.coord_regular_element P.val.support)
  exact hz (by simp [coord, h])

/-- Write the chosen form in the ordered monomial system. -/
theorem exists_coefficients [Fintype J.ι] :
    ∃ c : (Fin n → J.ι) → K,
      ∑ j, C.π.spCoord (c j) * ∏ i, J.s (j i) = J.coord := by
  have hp : J.s₀.val.IsHomogeneous n := J.s₀.property
  obtain ⟨c, hc⟩ := hp.exists_sum_prod_X
  exact ⟨c, by simpa using congrArg (C.π.polyRaw J.s) hc⟩

/-- On the very same coefficient space, arbitrary rational jets of
total order at most `n+1` can be interpolated. -/
theorem interpolate {κ : Type} [Fintype κ] {x : κ → C.ratPt}
    (hinj : Function.Injective x) {m : κ → ℕ} (hm : ∑ i, m i ≤ n + 1)
    (v : ∀ i, C.X.Os (x i).val.support) :
    ∃ p : MvPolynomial.homogeneousSubmodule J.ι K n, ∀ i,
      v i - C.π.polyRaw J.s p.val (x i).val.support ∈ maximalIdeal _ ^ m i := by
  obtain ⟨p, hp, e⟩ := J.gen.hasCoords.jets C.π (x := fun i => (x i).val)
    (fun i => (x i).property) (Subtype.val_injective.comp hinj) hm v
  exact ⟨⟨p, hp⟩, e⟩

variable {F : Type} [Field F]

theorem mem_support_iff (x : C.X.pt F) :
    x.support ∈ J.I.support ↔ x.eval J.coord = 0 := by
  rw [mem_support_iff_stalk_ne_top, J.stalk, Ne, Ideal.span_singleton_eq_top,
    ← isUnit_map_iff x.evalOs, ← x.eval_def, isUnit_iff_ne_zero, not_ne_iff]

theorem point_range {a : (Sp K).pt F} (x : C.pt a) :
    x ∈ Set.range (C.closedImm J.I).pt ↔ x.val.support ∈ J.I.support := by
  have eq : x.val ∈ Set.range (C.closedImm J.I).hom.pt ↔ x.val.support ∈ J.I.support := by
    rw [Scheme.Hom.range_pt_support, SFT.closedImm_hom, range_subschemeι]
    rfl
  rw [← eq]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨y, by rw [← (C.closedImm J.I).pt_over, hy, x.property]⟩, Subtype.ext hy⟩

theorem marked_lifts (hne : P ≠ Q) :
    ∃ p q : J.divisor.ratPt, (C.closedImm J.I).pt p = P ∧
      (C.closedImm J.I).pt q = Q ∧ p ≠ q := by
  obtain ⟨p, hp⟩ := (J.point_range P).mpr J.left
  obtain ⟨q, hq⟩ := (J.point_range Q).mpr J.right
  exact ⟨p, q, hp, hq, fun he => hne (hp.symm.trans (he ▸ hq))⟩

theorem finite_geometric [IsAlgClosed F] (hd : ∀ z, C.π.rdim z = 1)
    (a : (Sp K).pt F) : Finite (J.divisor.pt a) := by
  have := J.finite_divisor hd
  exact J.divisor.π.finite_pointsFiber a

theorem card_geometric [IsAlgClosed F] (hd : ∀ z, C.π.rdim z = 1)
    (a : (Sp K).pt F) : Nat.card (J.divisor.pt a) = J.divisor.π.finrank a.support := by
  have := J.finite_divisor hd
  have := J.etale hd
  exact (J.divisor.π.finrank_eq_card_pointsFiber a fun x _ => J.divisor.π.etaleAt _).symm

/-- Over one finite extension of the ground field, all geometric points
of the joining divisor become rational at once. -/
theorem split (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
    (hd : ∀ z, C.π.rdim z = 1) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧
      ∃ e : J.divisor.pt (Sp.pt (algebraMap K Ω)) ≃ J.divisor.pt (Sp.pt (algebraMap K E)),
        ∀ x, (e x).val.map E.val.toRingHom = x.val := by
  classical
  have := J.finite_divisor hd
  have : IsAffine J.divisor.X := isAffine_of_isAffineHom J.divisor.π
  obtain ⟨c, hc⟩ := AChart.exists_chart J.divisor.π (isAffineOpen_top _)
  let T := J.divisor.pt (Sp.pt (algebraMap K Ω))
  have : Finite T := J.finite_geometric hd _
  let vals : T × c.I → Ω := fun p => c.ev p.1.val p.2
  let t := (Set.finite_range vals).toFinset
  let E := IntermediateField.adjoin K (t : Set Ω)
  have hfin : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  let U := J.divisor.pt (Sp.pt (algebraMap K E))
  have desc (x : T) : ∃ y : U, y.val.map E.val.toRingHom = x.val := by
    let a : c.I → E := fun i => ⟨c.ev x.val i, IntermediateField.subset_adjoin K _
      (by simpa only [t, Finset.mem_coe, Set.Finite.mem_toFinset] using
        (show c.ev x.val i ∈ Set.range vals from ⟨(x,i), rfl⟩))⟩
    obtain ⟨y, hy, h⟩ := c.lift E.val.toRingHom E.val.toRingHom.injective
      (algebraMap K E) a x.val
      { mem := by simp [hc]
        base := by rw [x.property, Sp.toRingHom_pt]; rfl
        reads := fun i => x.val.reads_of_reg (c.reg i _ (by simp [hc])) }
    exact ⟨⟨y, Sp.ptEquiv.injective (hy.base.trans (Sp.toRingHom_pt _).symm)⟩, h⟩
  choose f hf using desc
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext ((hf x).symm.trans (by rw [h, hf]))
    · intro y
      let x : T := ⟨y.val.map E.val.toRingHom, by
        rw [Scheme.pt.pt_map, y.property, Sp.pt_map]; rfl⟩
      exact ⟨x, Subtype.ext (Scheme.pt.map_field_injective _ (hf x))⟩
  exact ⟨E, hfin, Equiv.ofBijective f bij, hf⟩

section ChangeField

variable {f : K →+* F} {C' : SchFT F} (a : SFT.Cart (Sp.map f) C' C)

/-- A marked rational point over the new field. -/
def pointOver (x : C.ratPt) : C'.ratPt :=
  a.ratEquiv.symm (C.ratMap (Sp.pt f) x)

theorem pointOver_injective : Function.Injective (pointOver a) :=
  a.ratEquiv.symm.injective.comp (C.ratMap_injective _)

theorem pointOver_support (x : C.ratPt) :
    a.hom (pointOver a x).val.support = x.val.support := by
  rw [← Scheme.pt.support_pt, ← a.ratEquiv_val, pointOver, Equiv.apply_symm_apply,
    SFT.val_ratMap, Scheme.pt.support_map]

/-- The identical polynomial and system over an extension field, with
zero scheme the pullback of the joining divisor. -/
def baseChange :
    JoiningSection C' (pointOver a P) (pointOver a Q) n where
  L := a.hom.lineMap J.L
  veryAmple := J.veryAmple.baseChange a.pb
  ι := J.ι
  s := fun i => a.hom.rawMap (J.s i)
  gen := J.gen.pull a.hom
  closed := by
    rw [J.gen.pull_hom]
    exact MorphismProperty.of_isPullback (isPullback_prodLift_of_isPullback a.pb J.gen.hom)
      J.closed
  s₀ := ⟨J.s₀.val.map f, by
    have hp : J.s₀.val.IsHomogeneous n := J.s₀.property
    exact hp.map f⟩
  I := J.I.comap a.hom
  stalk := by
    intro z
    rw [stalk_comap, J.stalk, Ideal.map_span, Set.image_singleton, ← Scheme.Hom.rawMap_apply,
      Scheme.Hom.rawMap_polyRaw, a.over]
    exact congrArg (fun r => Ideal.span {r z}) (C'.π.polyRaw_map _ f _).symm
  snc := by
    have e : (fun j : Option Empty => j.elim (J.I.comap a.hom) Empty.elim) =
        (fun j : Option Empty => (j.elim J.I Empty.elim).comap a.hom) := by
      funext j
      cases j
      · rfl
      · contradiction
    rw [e]
    exact J.snc.baseChange a.pb
  left := by
    rw [support_comap]
    change a.hom (pointOver a P).val.support ∈ J.I.support
    exact (pointOver_support a P).symm ▸ J.left
  right := by
    rw [support_comap]
    change a.hom (pointOver a Q).val.support ∈ J.I.support
    exact (pointOver_support a Q).symm ▸ J.right
  affine := by
    have : IsAffineHom a.hom :=
      MorphismProperty.of_isPullback (P := @IsAffineHom) a.pb.flip (by infer_instance)
    rw [support_comap]
    exact J.affine.preimage a.hom

theorem baseChange_coord :
    (J.baseChange a).coord = a.hom.rawMap J.coord := by
  change C'.π.polyRaw (fun i => a.hom.rawMap (J.s i)) (J.s₀.val.map f) = _
  rw [Scheme.Hom.polyRaw_map, ← a.over, Scheme.Hom.rawMap_polyRaw]

/-- The canonical cartesian arrow on the actual joining divisors. -/
def divisorCart : SFT.Cart (Sp.map f) (J.baseChange a).divisor J.divisor :=
  a.closedSub _ J.I rfl

theorem divisorCart_comm :
    (J.divisorCart a).Comm a (C'.closedImm (J.baseChange a).I) (C.closedImm J.I) :=
  a.comm_closedImm rfl

end ChangeField

section Labelling

/-- An enumeration of the entire support by distinct rational points, with
the two distinguished indices recorded. -/
structure Labels (J : JoiningSection C P Q n) (d : ℕ) where
  point : Fin d → C.ratPt
  injective : Function.Injective point
  support : ∀ z, z ∈ J.I.support ↔ ∃ i, (point i).val.support = z
  p : Fin d
  q : Fin d
  point_p : point p = P
  point_q : point q = Q
  ne : p ≠ q

variable {J} {d : ℕ}

/-- The labelled zeros remain exactly the zeros over any extension field. -/
theorem Labels.zero_iff (l : J.Labels d) {s : (Sp K).pt F} (x : C.pt s) :
    x.val.eval J.coord = 0 ↔ ∃ i, C.ratMap s (l.point i) = x := by
  rw [← J.mem_support_iff, l.support]
  constructor
  · rintro ⟨i, hi⟩
    have sur := ((Scheme.pt.surjective_eval_pt_iff C.π (l.point i).val).mp
      (by rw [(l.point i).property]; exact Scheme.pt.surjective_eval_id)).2
    refine ⟨i, Subtype.ext (Scheme.pt.ext_of_surjective_mapRes C.π sur ?_ hi.symm
      ((C.ratMap s (l.point i)).property.trans x.property.symm))⟩
    rw [SFT.val_ratMap, Scheme.pt.support_map]
  · rintro ⟨i, rfl⟩
    exact ⟨i, by rw [SFT.val_ratMap, Scheme.pt.support_map]⟩

theorem Labels.injective_over (l : J.Labels d) (s : (Sp K).pt F) :
    Function.Injective (fun i => C.ratMap s (l.point i)) :=
  (C.ratMap_injective s).comp l.injective

variable (J)

private theorem labels_of_rational (hne : P ≠ Q) (e : Fin d ≃ J.divisor.ratPt)
    (sur : Function.Surjective fun x : J.divisor.ratPt => x.val.support) :
    Nonempty (J.Labels d) := by
  let point : Fin d → C.ratPt := fun i => (C.closedImm J.I).pt (e i)
  have inj : Function.Injective point := by
    intro i j h
    exact e.injective (Subtype.ext ((C.closedImm J.I).hom.pt_injective (congrArg Subtype.val h)))
  have hs (z : C.X) : z ∈ J.I.support ↔ ∃ i, (point i).val.support = z := by
    have hr : Set.range (C.closedImm J.I).hom = J.I.support := range_subschemeι _
    rw [← SetLike.mem_coe, ← hr]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := sur y
      obtain ⟨i, rfl⟩ := e.surjective x
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(e i).val.support, rfl⟩
  obtain ⟨p, hp⟩ := (hs _).mp J.left
  obtain ⟨q, hq⟩ := (hs _).mp J.right
  have ep : point p = P := C.support_injective hp
  have eq : point q = Q := C.support_injective hq
  exact ⟨⟨point, inj, hs, p, q, ep, eq, fun h => hne (ep.symm.trans (h ▸ eq))⟩⟩

private theorem rational_of_split {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {Z : SchFT K} [IsFinite Z.π] {Z' : SchFT F}
    {f : K →+* F} (a : SFT.Cart (Sp.map f) Z' Z) (j : F →+* Ω)
    (h : ∀ x : Z.pt (Sp.pt (j.comp f)), ∃ y : Z.pt (Sp.pt f), y.val.map j = x.val) :
    Function.Surjective fun x : Z'.ratPt => x.val.support := by
  have : IsFinite Z'.π := MorphismProperty.of_isPullback (P := @IsFinite) a.pb inferInstance
  have := Z'.π.discrete_of_isFinite_field
  intro z
  obtain ⟨x, hx⟩ := Z'.π.exists_geom_of_closed (Sp.pt j) (x := z) (isClosed_discrete _)
  obtain ⟨y, hy⟩ := h (a.ptEquiv' (s := Sp.pt j) (by rw [Sp.map_pt, Sp.toRingHom_pt]) x)
  let p := a.ratEquiv.symm y
  have e : p.val.map j = x.val := by
    apply a.pb.pt_ext
    · rw [Scheme.pt.pt_map, ← a.ratEquiv_val, show a.ratEquiv p = y from
        a.ratEquiv.apply_symm_apply y]
      exact hy
    · rw [Scheme.pt.pt_map, p.property, x.property, Sp.pt_map, RingHom.comp_id]
  exact ⟨p, show p.val.support = z from by rw [← Scheme.pt.support_map p.val j, e, hx]⟩

/-- The number of geometric points, measured on the finite étale zero scheme. -/
abbrev degree := J.divisor.π.finrank (IsLocalRing.closedPoint K)

/-- After a single finite extension, every geometric zero is individually
labelled. This works for any choice of the cartesian square for that extension. -/
theorem exists_labels (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    [IsAlgClosed Ω] (hd : ∀ z, C.π.rdim z = 1) (hne : P ≠ Q) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧
      ∀ {C' : SchFT E} (a : SFT.Cart (Sp.map (algebraMap K E)) C' C),
        Nonempty ((J.baseChange a).Labels J.degree) := by
  obtain ⟨E, hfin, e, he⟩ := J.split Ω hd
  refine ⟨E, hfin, fun {C'} a => ?_⟩
  have := J.finite_divisor hd
  have := J.finite_geometric hd (Sp.pt (algebraMap K Ω))
  have card : Nat.card (J.divisor.pt (Sp.pt (algebraMap K Ω))) = J.degree := by
    rw [J.card_geometric hd]
    exact congrArg J.divisor.π.finrank (Subsingleton.elim ..)
  let b := J.divisorCart a
  let labels := (Finite.equivFinOfCardEq card).symm.trans (e.trans b.ratEquiv.symm)
  refine (J.baseChange a).labels_of_rational (fun h => hne (pointOver_injective a h))
    labels (rational_of_split b E.val.toRingHom ?_)
  exact fun x => ⟨e x, he x⟩

end Labelling

end JoiningSection
end SectionConjecture.LogBound.PlaneAnchor
