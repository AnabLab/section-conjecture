import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Smooth.Difference
import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.AlgebraicGeometry.ZilberPink.AG.Spaces
import OAI.AlgebraicGeometry.ZilberPink.AG.RawEval
import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim

/-!
# A one-dimensional family of tangent data on a smooth curve

For a smooth curve `C` over `ℂ` and a finite tuple `s` of functions regular on an open `U`, we
choose a nonzero tangent vector at every rational point of `C` such that the pairs (values of `s`,
derivatives of `s` along the chosen vector), for the points of `U`, form a constructible set of
dimension at most one: `geometric_jets`. This is part C2.1 of the plan on issue #2721, stated as
issue #3234.

The curve is covered by finitely many opens `V i`, each with one étale coordinate `z i`. A point is
assigned to the first `V i` that contains it, and its tangent vector is the coordinate direction
of `z i`. On each of the resulting locally closed pieces the pairs are given by regular functions,
so the image of the piece is constructible and its dimension is at most that of the curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Projection

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Groups

namespace GeometricJets

open Filter
open OAI.AlgebraicGeometry.ZilberPink

/-- A smooth curve has a finite cover by opens, indexed by an initial segment of `ℕ`, on each of
which one regular function is an étale coordinate. -/
lemma exists_finite_charts (C : SchFT ℂ) [Smooth C.π] (hd : ∀ x, C.π.rdim x = 1) :
    ∃ (n : ℕ) (V : Fin n → Set C.X) (z : Fin n → Fin 1 → C.X.Raw), (∀ i, IsOpen (V i)) ∧
      (∀ x, ∃ i, x ∈ V i) ∧ (∀ i, ∀ x ∈ V i, ∀ j, C.X.RegAt x (z i j)) ∧
      ∀ i, ∀ x ∈ V i, C.π.Chart x (fun j => z i j x) := by
  have loc (x : C.X) : ∃ (W : Set C.X) (w : Fin 1 → C.X.Raw), IsOpen W ∧ x ∈ W ∧
      (∀ y ∈ W, ∀ j, C.X.RegAt y (w j)) ∧ ∀ y ∈ W, C.π.Chart y (fun j => w j y) := by
    obtain ⟨w, hw, c⟩ := hd x ▸ (C.π.smoothAt x).exists_chart_raw
    obtain ⟨W, hW, ho, hx⟩ := mem_nhds_iff.mp
      ((eventually_all.mpr fun j => (hw j).eventually).and (c.eventually w hw))
    exact ⟨W, w, ho, hx, fun y hy => (hW hy).1, fun y hy => (hW hy).2⟩
  choose W w ho hx hreg hc using loc
  have : CompactSpace C.X := QuasiCompact.compactSpace_of_compactSpace C.π
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W ho
    fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩
  let e := t.equivFin.symm
  refine ⟨t.card, fun i => W (e i), fun i => w (e i), fun i => ho _, fun x => ?_,
    fun i => hreg _, fun i => hc _⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨e.symm ⟨y, hy⟩, by simpa using hxy⟩

/-- The variety of rational points of a smooth curve has dimension at most one. -/
lemma dimZ_le_one (C : SchFT ℂ) [Smooth C.π] [IsReduced C.X] (hd : ∀ x, C.π.rdim x = 1)
    (s : Set (AG.Space C)) : AG.dimZ s ≤ 1 := by
  refine (AG.dimZ_le_iff 1).mpr fun x _ => ?_
  have h := (C.π.smoothAt x).height_le
  rwa [hd x] at h

/-- On a locally closed set `t` of points of a smooth curve on which the functions `s` and `r` are
regular, the pairs of values of `s` and `r` form a constructible set of dimension at most one. -/
lemma image_pair {ι : Type} [Finite ι] (C : SchFT ℂ) [Smooth C.π] [IsReduced C.X]
    (hd : ∀ x, C.π.rdim x = 1) (s r : ι → C.X.Raw) (t : Set (AG.Space C)) (ht : AG.ZLC t)
    (hs : ∀ x : C.ratPt, x ∈ t → ∀ i, C.X.RegAt x.val.support (s i))
    (hr : ∀ x : C.ratPt, x ∈ t → ∀ i, C.X.RegAt x.val.support (r i)) :
    let F : AG.Space C → (ι → ℂ) × (ι → ℂ) :=
      fun x : C.ratPt => (fun i => x.val.eval (s i), fun i => x.val.eval (r i))
    AG.ZK (F '' t) ∧ AG.dimZ (F '' t) ≤ 1 := by
  intro F
  have : Fact (AG.ZLC t) := ⟨ht⟩
  have hF : AG.Morph (t.domRestrict F) := AG.morph_restrict fun x hx =>
    (AG.MorphAt.pi fun i => AG.morphAt_rawVal (hs x hx i)).prodMk
      (AG.MorphAt.pi fun i => AG.morphAt_rawVal (hr x hx i))
  have e : F '' t = Set.range (t.domRestrict F) := (Set.range_domRestrict F t).symm
  constructor
  · rw [e]
    exact hF.zk_range
  · rw [e, ← Set.image_univ]
    exact (AG.dimZ_image_le hF _).trans (AG.dimZ_subtype.le.trans (dimZ_le_one C hd t))

end GeometricJets

variable {ι : Type} [Fintype ι]

open OAI.AlgebraicGeometry.ZilberPink in
/-- Choose one nonzero tangent at each point of a smooth curve so the values
and derivatives of a tuple regular on U form a constructible family on U. -/
theorem geometric_jets (C : SchFT ℂ) [Smooth C.π] (hd : ∀ x, C.π.rdim x = 1)
    (U : C.X.Opens) (s : ι → C.X.Raw) (hs : ∀ i, C.X.RegOn U (s i)) :
    ∃ v : ∀ x : C.ratPt, C.π.Tangent x.val, (∀ x, v x ≠ 0) ∧
      let Z := (fun x : C.ratPt =>
        (fun i => x.val.eval (s i), fun i => (v x).raw (s i))) ''
        {x : C.ratPt | x.val.support ∈ U}
      ZConstructible Z ∧ zdim Z ≤ 1 := by
  classical
  have : IsReduced C.X := Smooth.isReduced C.π
  obtain ⟨n, V, z, hV, hcov, hz, hc⟩ := GeometricJets.exists_finite_charts C hd
  -- the first chart that contains a point
  have hfirst (x : C.X) : ∃ i, x ∈ V i ∧ ∀ j < i, x ∉ V j := by
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {i | x ∈ V i}
      (hcov x)
    exact ⟨i, hi, fun j hj hx => hmin j hx hj⟩
  choose c hcV hcmin using hfirst
  let P (i : Fin n) : Set C.X := (U ∩ V i) ∩ (⋃ j : {j // j < i}, V j)ᶜ
  have hP {x : C.X} {i : Fin n} (hx : x ∈ P i) : c x = i := by
    obtain ⟨⟨-, hi⟩, hn⟩ := hx
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists, not_exists] at hn
    exact le_antisymm (not_lt.mp fun h => hcmin x i h hi) (not_lt.mp fun h => hn _ h (hcV x))
  have hPc {x : C.X} (hx : x ∈ U) : x ∈ P (c x) := by
    refine ⟨⟨hx, hcV x⟩, ?_⟩
    simpa only [Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists, not_exists] using
      fun j hj => hcmin x j hj
  let v (x : C.ratPt) : C.π.Tangent x.val := C.π.coordDir (z (c x.val.support)) x.val 0
  refine ⟨v, fun x h => ?_, ?_⟩
  · have h1 := (hc _ _ (hcV x.val.support)).coordDir_raw_coord (z (c x.val.support)) 0 0
    change (v x).raw _ = _ at h1
    rw [h] at h1
    simp at h1
  intro Z
  let G (i : Fin n) : AG.Space C → (ι → ℂ) × (ι → ℂ) := fun x : C.ratPt =>
    (fun k => x.val.eval (s k), fun k => x.val.eval (C.π.derivRaw (z i) 0 (s k)))
  let T (i : Fin n) : Set (AG.Space C) := AG.supp ⁻¹' P i
  have hZ : Z = ⋃ i, G i '' T i := by
    ext p
    simp only [Z, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c x.val.support, x, hPc hx, rfl⟩
    · rintro ⟨i, x, hx, rfl⟩
      obtain rfl := hP hx
      exact ⟨x, hx.1.1, rfl⟩
  have key (i : Fin n) : AG.ZK (G i '' T i) ∧ AG.dimZ (G i '' T i) ≤ 1 := by
    refine GeometricJets.image_pair C hd s (fun k => C.π.derivRaw (z i) 0 (s k)) (T i) ?_
      (fun x hx k => hs k _ hx.1.1) fun x hx k => ?_
    · have ho : AG.ZO (AG.supp ⁻¹' (U ∩ V i) : Set (AG.Space C)) :=
        ⟨_, U.isOpen.inter (hV i), rfl⟩
      have hj : AG.ZO (AG.supp ⁻¹' (⋃ j : {j // j < i}, V j) : Set (AG.Space C)) :=
        ⟨_, isOpen_iUnion fun j : {j // j < i} => hV j, rfl⟩
      exact ho.zlc.inter hj.compl.zlc
    · exact (hc i _ hx.1.2).regAt_derivRaw (z i) (hz i _ hx.1.2) (hs k _ hx.1.1) 0
  rw [← AG.zk_iff_zConstructible, ← AG.dimZ_eq_zdim, hZ]
  refine ⟨AG.zk_iUnion fun i => (key i).1, ?_⟩
  simpa using AG.dimZ_biUnion_le Set.finite_univ fun i _ => (key i).2

end SectionConjecture.LogBound.PlaneAnchor.Projection
