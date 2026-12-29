import SectionConjecture.LogBound.PlaneAnchor.NodeOrdinate

/-! # Tangent slopes in the vertical chart of the joined curve

At a joining point the ordinate is a local parameter on the curve, so its
slope differs from the zero slope of the joining line. At a self-intersection
we transport the transverse tangents from the chart of the original tests.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry RowSelection

variable {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ}
  {J : JoiningSection C P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → ℂ}
  (h : (J.L ^ n).Generates (J.planeTriple c d))
  (T : Tests J c d) (V : Vertical J c d)

private theorem change_row (b : (Fin n → J.ι) → ℂ) (x : C.ratPt)
    (hx : x.val.support ∈ J.chart) :
    (J.affineRow b * J.ordinate c) x.val.support = J.movingRatio c b x.val.support := by
  have eq : J.affineRow b = J.planeSection b * J.multiplier := by
    change C.π.linCombo b (fun i => J.numer i * J.multiplier) = _
    exact C.π.linCombo_mul _ _ _
  rw [eq, Pi.mul_apply, Pi.mul_apply, ordinate, Pi.mul_apply, movingRatio, Pi.mul_apply,
    ← mul_assoc, mul_assoc (J.planeSection b _), J.multiplier_mul hx, mul_one]

omit [Fintype J.ι] in
private theorem transversal {x : C.ratPt} (hx : x.val.eval J.coord = 0) :
    ∃ v : C.π.Tangent x.val, v.raw J.coord ≠ 0 := by
  let D : Option Empty → C.X.IdealSheafData := fun j => j.elim J.I Empty.elim
  let i : Scheme.Hom.active x.val.support D := ⟨none, (J.mem_support_iff _).mpr hx⟩
  obtain ⟨z, hz, he⟩ := (J.snc.sncAt x.val.support).coord
  obtain ⟨v, hv⟩ := hz.surjective_tangentEval (x := x.val) (fun _ => 1)
  have ei : v (z i) = 1 := congrFun hv i
  have mem : z i ∈ Ideal.span {J.coord x.val.support} := by
    rw [← J.stalk, show J.I.stalk x.val.support = _ from he i]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp mem
  refine ⟨v, fun h0 => ?_⟩
  change v (J.coord _) = 0 at h0
  change x.val.evalOs (J.coord _) = 0 at hx
  rw [ha, RingHom.Tangent.leibniz, hx, h0, zero_mul, mul_zero, add_zero] at ei
  exact zero_ne_one ei

include h T V

private theorem dx [Smooth C.π] (hd : ∀ z, C.π.rdim z = 1)
    (e : Label h) (x : C.ratPt) (he : (planeMap h).pt x = node h e)
    (v : C.π.Tangent x.val) (hv : v ≠ 0) : v.raw (J.movingRatio c d) ≠ 0 := by
  obtain ⟨hx, ex, _⟩ := at_value h T V e x he
  obtain ⟨w, hw⟩ := unramified h T V e ⟨x, hx, ex⟩
  have hc := ((C.π.smoothAt x.val.support).coord_unit_iff x.val (J.movingRatio c d)).mpr
    (fun hc => hw (hc w))
  have ch := hc.chart (by simp [hd])
  exact fun h0 => hv (ch.ext_tangent (fun _ : Unit => J.movingRatio c d)
    (p := x.val) (fun _ => h0))

/-- At a joining point the second branch is the original curve.
Its tangent has nonzero slope in the chart used for the vertical fibre test. -/
theorem joining_slope [Smooth C.π] (hd : ∀ z, C.π.rdim z = 1) (j : Join J) :
    ∃ v : C.π.Tangent j.val.val, v.raw (J.movingRatio c d) ≠ 0 ∧
      0 ≠ v.raw (J.ordinate c) / v.raw (J.movingRatio c d) := by
  obtain ⟨v, hv⟩ := transversal (J := J) (x := j.val) j.property
  have hx := dx h T V hd (.inl j) j.val rfl v (fun eq => hv (by rw [eq]; rfl))
  have hu := (at_value h T V (.inl j) j.val rfl).1
  have hy : v.raw (J.ordinate c) ≠ 0 := by
    rw [ordinate, Scheme.Hom.Tangent.raw_mul, j.property, zero_mul, zero_add]
    exact mul_ne_zero (isUnit_iff_ne_zero.mp ((J.scaled_unit c j.val hu).map j.val.val.evalOs)) hv
  exact ⟨v, hx, (div_ne_zero hy hx).symm⟩

omit h T V in
private theorem compare_row {x y : C.ratPt} (hx : x.val.support ∈ J.chart)
    (hy : y.val.support ∈ J.chart) (v : C.π.Tangent x.val) (w : C.π.Tangent y.val)
    (ls : x.val.eval (J.ordinate c) ≠ 0)
    (es : x.val.eval (J.ordinate c) = y.val.eval (J.ordinate c))
    (hs : v.raw (J.ordinate c) = w.raw (J.ordinate c))
    (b : (Fin n → J.ι) → ℂ) (hb : x.val.eval (J.affineRow b) = y.val.eval (J.affineRow b))
    (eq : v.raw (J.movingRatio c b) = w.raw (J.movingRatio c b)) :
    v.raw (J.affineRow b) = w.raw (J.affineRow b) := by
  have e : v.raw (J.affineRow b * J.ordinate c) = w.raw (J.affineRow b * J.ordinate c) := by
    exact (congrArg (fun t => v t) (change_row (c := c) b x hx)).trans
      (eq.trans (congrArg (fun t => w t) (change_row (c := c) b y hy)).symm)
  rw [v.raw_mul (J.affineRow b) (J.ordinate c), w.raw_mul (J.affineRow b) (J.ordinate c),
    ← hb, ← hs, ← es] at e
  exact mul_left_cancel₀ ls (add_left_cancel e)

omit h T V in
private theorem diagonal {x : C.ratPt} (hx : x.val.support ∈ J.movingChart c)
    (v : C.π.Tangent x.val) : v.raw (J.movingRatio c c) = 0 := by
  change v (J.planeSection c _ * C.X.rinv (J.planeSection c) _) = 0
  rw [Scheme.mul_rinv (Scheme.isUnit_of_mem_unitOpen hx), RingHom.Tangent.one]

/-- At a self-node the two derivatives remain transverse when we use the moving
denominator instead of the joining coordinate. The lifts are in branch order. -/
theorem double_slopes [Smooth C.π] (hd : ∀ z, C.π.rdim z = 1) (z : Double h) :
    ∃ (v : C.π.Tangent (first h z).val) (w : C.π.Tangent (second h z).val),
      v.raw (J.movingRatio c d) ≠ 0 ∧ w.raw (J.movingRatio c d) ≠ 0 ∧
      v.raw (J.ordinate c) / v.raw (J.movingRatio c d) ≠
        w.raw (J.ordinate c) / w.raw (J.movingRatio c d) := by
  obtain ⟨ne, ha, hb⟩ := double_spec h z
  let x := first h z
  let y := second h z
  have e := ha.trans hb.symm
  have hx := chart_of_collision h T ne e
  have hy := chart_of_collision h T ne.symm e.symm
  have ab := (same_iff_affine h hx hy).mp e
  obtain ⟨u, hu⟩ := T.away
  have tr := hu.double x hx y hy ne ab
  have tx := dx h T V hd (.inr z) x ha (u x) (hu.nonzero _)
  have ty := dx h T V hd (.inr z) y hb (u y) (hu.nonzero _)
  refine ⟨u x, u y, tx, ty, fun eq => tr ?_⟩
  obtain ⟨mx, _, sx⟩ := at_value h T V (.inr z) x ha
  obtain ⟨my, _, sy⟩ := at_value h T V (.inr z) y hb
  have nz : x.val.eval (J.ordinate c) ≠ 0 := by
    intro h0
    obtain ⟨j, hje⟩ := (ordinate_zero_iff h T V (.inr z)).mp (sx.symm.trans h0)
    cases hje
  let v := ((u x).raw (J.movingRatio c d))⁻¹ • u x
  let w := ((u y).raw (J.movingRatio c d))⁻¹ • u y
  have se : v.raw (J.ordinate c) = w.raw (J.ordinate c) := by
    simpa only [v, w, Scheme.Hom.Tangent.smul_raw, div_eq_inv_mul] using eq
  have xe : v.raw (J.movingRatio c d) = w.raw (J.movingRatio c d) := by
    simp only [v, w, Scheme.Hom.Tangent.smul_raw, inv_mul_cancel₀ tx, inv_mul_cancel₀ ty]
  have cmp := compare_row (x := x) (y := y) hx hy v w nz (sx.trans sy.symm) se
  have ec := cmp c (congrArg Prod.fst ab) ((diagonal mx v).trans (diagonal my w).symm)
  have ed := cmp d (congrArg Prod.snd ab) xe
  simp only [v, w, Scheme.Hom.Tangent.smul_raw] at ec ed
  change (u x).raw (J.affineRow c) * (u y).raw (J.affineRow d) =
    (u y).raw (J.affineRow c) * (u x).raw (J.affineRow d)
  apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero tx) (inv_ne_zero ty))
  linear_combination
    ((u y).raw (J.movingRatio c d))⁻¹ * (u y).raw (J.affineRow d) * ec -
    ((u y).raw (J.movingRatio c d))⁻¹ * (u y).raw (J.affineRow c) * ed

omit h T V in
/-- Off the joining line the moving coordinates detect a nonzero tangent on the curve.
The tangent map is injective, and its image cannot contain both coordinate directions. -/
theorem off_immersion [Smooth C.π] (hd : ∀ z, C.π.rdim z = 1)
    (H : Tests J c d) (x : C.ratPt) (hx : x.val.support ∈ J.movingChart c)
    (hy : x.val.eval (J.ordinate c) ≠ 0) :
    (∃ v : C.π.Tangent x.val, v.raw (J.movingRatio c d) ≠ 0 ∨ v.raw (J.ordinate c) ≠ 0) ∧
      (∀ v : C.π.Tangent x.val, v.raw (J.movingRatio c d) = 0 →
        v.raw (J.ordinate c) = 0 → v = 0) ∧
      ¬ ((∃ v : C.π.Tangent x.val, v.raw (J.movingRatio c d) = 1 ∧ v.raw (J.ordinate c) = 0) ∧
        (∃ v : C.π.Tangent x.val, v.raw (J.movingRatio c d) = 0 ∧ v.raw (J.ordinate c) = 1)) := by
  have hchart : x.val.support ∈ J.chart := by
    refine J.regular.mem_unitOpen.mpr ((isUnit_map_iff x.val.evalOs _).mp
      (isUnit_iff_ne_zero.mpr ?_))
    change x.val.eval J.coord ≠ 0
    intro hz
    apply hy
    rw [ordinate, map_mul, hz, zero_mul]
  obtain ⟨u, hu⟩ := H.away
  have cancel (b : (Fin n → J.ι) → ℂ) (hb : (u x).raw (J.movingRatio c b) = 0)
      (hs : (u x).raw (J.ordinate c) = 0) : (u x).raw (J.affineRow b) = 0 := by
    have e : (u x).raw (J.affineRow b * J.ordinate c) = 0 :=
      (congrArg (fun t => u x t) (change_row (c := c) b x hchart)).trans hb
    rw [(u x).raw_mul, hs, mul_zero, zero_add, mul_eq_zero] at e
    exact e.resolve_left hy
  have nonzero : (u x).raw (J.movingRatio c d) ≠ 0 ∨ (u x).raw (J.ordinate c) ≠ 0 := by
    by_cases hb : (u x).raw (J.movingRatio c d) = 0
    · exact Or.inr fun hs => hu.tangent x hchart
        (Prod.ext (cancel c (diagonal hx (u x)) hs) (cancel d hb hs))
    · exact Or.inl hb
  have ker (f : C.X.Raw) {v : C.π.Tangent x.val} (hv : v.raw f ≠ 0)
      (w : C.π.Tangent x.val) (hw : w.raw f = 0) : w = 0 := by
    have coord := ((C.π.smoothAt x.val.support).coord_unit_iff x.val f).mpr
      (fun hc => hv (hc v))
    exact (coord.chart (by simp [hd])).ext_tangent (fun _ : Unit => f) (p := x.val) (fun _ => hw)
  refine ⟨⟨u x, nonzero⟩, ?_, ?_⟩
  · rcases nonzero with hb | hs
    · exact fun v hv _ => ker _ hb v hv
    · exact fun v _ hv => ker _ hs v hv
  · rintro ⟨⟨v, hv, _⟩, ⟨w, hw, hs⟩⟩
    have e : w = 0 := ker _ (hv.trans_ne one_ne_zero) w hw
    simp [e] at hs

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
