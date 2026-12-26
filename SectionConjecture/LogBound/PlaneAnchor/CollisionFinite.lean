import OAI.NumberTheory.Transcendence.Geo.Cycle.Chow
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Morse

/-!
# Finitely many transverse collisions on a smooth curve

Let `C` be a smooth curve over a field and let `f`, `g` be functions regular on an open `U`. If the
derivative vectors of `(f, g)` at any two distinct rational points of `U` with the same values of
`f` and `g` are linearly independent, then there are only finitely many such pairs of points.
This is step C2.1 of the plan for the plane curve construction on issue #2721.

On `C × C` consider the differences `h_s = pr₁^* s - pr₂^* s` for `s = f, g`, and the closed set
`Z` where neither of them is invertible. At a transverse collision the two differences vanish and
have independent differentials, so they are part of a coordinate system. As `C × C` has dimension
two, the collision is a maximal point of `Z` in the specialization order, that is, the generic
point of an irreducible component of `Z`. There are finitely many of these.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Projection

open AlgebraicGeometry

namespace CollisionFinite

open Scheme.Hom Filter Topology

variable {K : Type} [Field K]

/-- The difference `pr₁^* s - pr₂^* s` on `C × C` of the two pullbacks of a raw function `s`. -/
def diff (C : SchFT K) (s : C.X.Raw) : (C.prod C).X.Raw :=
  (SFT.fst C C).hom.rawMap s - (SFT.snd C C).hom.rawMap s

/-- The closed subset of `C × C` where neither `diff C f` nor `diff C g` is invertible. -/
def locus (C : SchFT K) (f g : C.X.Raw) : TopologicalSpace.Closeds (C.prod C).X :=
  ((C.prod C).X.unitOpen (diff C f) ⊔ (C.prod C).X.unitOpen (diff C g)).compl

/-- The difference of the pullbacks of `s` is regular at `(x, y)` if `s` is regular at `x`
and `y`. -/
lemma regAt_diff {C : SchFT K} {s : C.X.Raw} {x y : C.ratPt}
    (hx : C.X.RegAt x.val.support s) (hy : C.X.RegAt y.val.support s) :
    (C.prod C).X.RegAt (SFT.pairPt x y).val.support (diff C s) := by
  have h1 := congrArg (fun z : C.ratPt => z.val.support) (SFT.fst_pairPt x y)
  have h2 := congrArg (fun z : C.ratPt => z.val.support) (SFT.snd_pairPt x y)
  refine .sub (.map _ _ ?_) (.map _ _ ?_)
  · exact (congrArg (C.X.RegAt · s) h1).mpr hx
  · exact (congrArg (C.X.RegAt · s) h2).mpr hy

/-- The value of `diff C s` at `(x, y)` is `s(x) - s(y)`. -/
lemma eval_diff {C : SchFT K} (s : C.X.Raw) (x y : C.ratPt) :
    (SFT.pairPt x y).val.eval (diff C s) = x.val.eval s - y.val.eval s := by
  have h1 := congrArg (fun z : C.ratPt => z.val.eval s) (SFT.fst_pairPt x y)
  have h2 := congrArg (fun z : C.ratPt => z.val.eval s) (SFT.snd_pairPt x y)
  rw [diff, map_sub, ← Scheme.pt.eval_pt, ← Scheme.pt.eval_pt]
  exact congrArg₂ (· - ·) h1 h2

/-- Two tangent vectors at `x` and `y` come from one at `(x, y)`, whose value on `diff C s` is the
difference of their values on `s`. -/
lemma exists_tangent {C : SchFT K} {x y : C.ratPt} (v : C.π.Tangent x.val)
    (w : C.π.Tangent y.val) :
    ∃ u : (C.prod C).π.Tangent (SFT.pairPt x y).val, ∀ s, u.raw (diff C s) = v.raw s - w.raw s := by
  obtain ⟨u, hu⟩ := (bijective_prod_relD (SFT.prod_pb C C) (SFT.fst C C).over (SFT.snd C C).over
    (congrArg Subtype.val (SFT.fst_pairPt x y)) (congrArg Subtype.val (SFT.snd_pairPt x y))).2
    (v, w)
  refine ⟨u, fun s => ?_⟩
  rw [diff, Tangent.raw_sub, ← relD_raw _ (SFT.fst C C).over
    (congrArg Subtype.val (SFT.fst_pairPt x y)), ← relD_raw _ (SFT.snd C C).over
    (congrArg Subtype.val (SFT.snd_pairPt x y))]
  exact congrArg₂ (fun a b => a.raw s - b.raw s) (congrArg Prod.fst hu) (congrArg Prod.snd hu)

/-- At a pair of points with independent derivative vectors the two differences are part of a
coordinate system of `C × C`. -/
lemma coord_diff {C : SchFT K} [Smooth C.π] {f g : C.X.Raw} {x y : C.ratPt}
    (v : C.π.Tangent x.val) (w : C.π.Tangent y.val)
    (h : v.raw f * w.raw g ≠ w.raw f * v.raw g) :
    (C.prod C).π.Coord (SFT.pairPt x y).val.support
      (fun i => (![diff C f, diff C g] i) (SFT.pairPt x y).val.support) := by
  refine SmoothAt.coord_of_surjective_raw _ (smoothAt _ _) _ fun t => ?_
  have hD : v.raw f * w.raw g - w.raw f * v.raw g ≠ 0 := sub_ne_zero.mpr h
  set D := v.raw f * w.raw g - w.raw f * v.raw g with hDdef
  obtain ⟨u, hu⟩ := exists_tangent (((w.raw g * t 0 - w.raw f * t 1) / D) • v)
    (((v.raw g * t 0 - v.raw f * t 1) / D) • w)
  refine ⟨u, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · refine (hu f).trans ?_
    rw [Tangent.smul_raw, Tangent.smul_raw]
    field_simp
    rw [hDdef]
    ring
  · refine (hu g).trans ?_
    rw [Tangent.smul_raw, Tangent.smul_raw]
    field_simp
    rw [hDdef]
    ring

/-- A transverse collision is a maximal point of `locus C f g`. -/
lemma maximal_pairPt {C : SchFT K} [Smooth C.π] (hd : ∀ p, C.π.rdim p = 1) {f g : C.X.Raw}
    {x y : C.ratPt} (hfx : C.X.RegAt x.val.support f) (hfy : C.X.RegAt y.val.support f)
    (hgx : C.X.RegAt x.val.support g) (hgy : C.X.RegAt y.val.support g)
    (v : C.π.Tangent x.val) (w : C.π.Tangent y.val)
    (h : v.raw f * w.raw g ≠ w.raw f * v.raw g)
    (ef : x.val.eval f = y.val.eval f) (eg : x.val.eval g = y.val.eval g) :
    Maximal (· ∈ locus C f g) (SFT.pairPt x y).val.support := by
  have rf := regAt_diff hfx hfy
  have rg := regAt_diff hgx hgy
  have not_unit (s : C.X.Raw) (e : x.val.eval s = y.val.eval s) :
      (SFT.pairPt x y).val.support ∉ (C.prod C).X.unitOpen (diff C s) := fun hu => by
    have := (Scheme.isUnit_of_mem_unitOpen hu).map (SFT.pairPt x y).val.evalOs
    rw [← Scheme.pt.eval_def, eval_diff, e, sub_self] at this
    exact not_isUnit_zero this
  refine ⟨fun hu => hu.elim (not_unit f ef) (not_unit g eg), fun q hq hpq => ?_⟩
  have hle : 𝓝 q ≤ 𝓝 (SFT.pairPt x y).val.support := (Scheme.le_iff_specializes.mp hpq).nhds_le_nhds
  have hs {P : (C.prod C).X → Prop} (hP : ∀ᶠ z in 𝓝 (SFT.pairPt x y).val.support, P z) : P q :=
    (hP.filter_mono hle).self_of_nhds
  have hr : ∀ i, (C.prod C).X.RegAt (SFT.pairPt x y).val.support (![diff C f, diff C g] i) :=
    Fin.forall_fin_two.mpr ⟨rf, rg⟩
  have hc := hs ((coord_diff v w h).eventually _ hr)
  have hle := hc.height_add_card_le (Fin.forall_fin_two.mpr
    ⟨fun hu => hq (Or.inl ((hs rf.eventually).mem_unitOpen.mpr hu)),
      fun hu => hq (Or.inr ((hs rg.eventually).mem_unitOpen.mpr hu))⟩)
  rw [SFT.rdim_prod, hd, hd, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  have h0 : Order.height q = 0 := by
    refine nonpos_iff_eq_zero.mp ((ENat.add_le_add_iff_right (ENat.natCast_ne_top 2)).mp ?_)
    simpa using hle
  exact Order.height_eq_zero.mp h0 hpq

end CollisionFinite

/-- If the two projected tangent vectors are independent at every collision
of distinct points, only finitely many ordered pairs collide on the chart. -/
theorem collision_finite {K : Type} [Field K] (C : SchFT K) [Smooth C.π]
    (hd : ∀ p, C.π.rdim p = 1) (U : C.X.Opens) (f g : C.X.Raw)
    (hf : C.X.RegOn U f) (hg : C.X.RegOn U g)
    (v : ∀ x : C.ratPt, C.π.Tangent x.val) (_hv : ∀ x, v x ≠ 0)
    (htrans : ∀ x y : C.ratPt, x.val.support ∈ U → y.val.support ∈ U → x ≠ y →
      x.val.eval f = y.val.eval f → x.val.eval g = y.val.eval g →
        (v x).raw f * (v y).raw g ≠ (v y).raw f * (v x).raw g) :
    Set.Finite {p : C.ratPt × C.ratPt |
      p.1.val.support ∈ U ∧ p.2.val.support ∈ U ∧ p.1 ≠ p.2 ∧
      p.1.val.eval f = p.2.val.eval f ∧ p.1.val.eval g = p.2.val.eval g} := by
  have hinj : Function.Injective
      fun p : C.ratPt × C.ratPt => (SFT.pairPt p.1 p.2).val.support :=
    (C.prod C).support_injective.comp (SFT.prodPtEquiv C C _).symm.injective
  refine ((SFT.finite_maximal_points (X := C.prod C)
    (CollisionFinite.locus C f g)).preimage hinj.injOn).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hxy, ef, eg⟩
  exact CollisionFinite.maximal_pairPt hd (hf _ hx) (hf _ hy) (hg _ hx) (hg _ hy) (v x) (v y)
    (htrans x y hx hy hxy ef eg) ef eg

end SectionConjecture.LogBound.PlaneAnchor.Projection
