import SectionConjecture.LogBound.LegendreBlock.Spanning

/-!
# Calibration before choosing the common marked lines

Use any one fibre with separated punctures for the estimate of the
pure variation. This fibre need not meet the window of centres and
does not prescribe the later marking on the common lines.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- At most nine ratios can cause a collision of the two triples. -/
theorem separate_fibre {k : ℂ} (hk : k ≠ 0) (hk' : k ^ 2 ≠ 1) :
    ∃ y : ℂ, y ≠ 0 ∧ Disjoint (punctures k y) (punctures k 1) := by
  let S := punctures k 1
  have fin : S.Finite := by unfold S; rw [triple one_ne_zero]; exact Set.toFinite _
  have n : k ∉ S := by simpa only [S, outside, inverseCoord_one] using And.intro hk hk'
  obtain ⟨y, hy⟩ := (((fin.prod fin).image
    (fun v => (v.1-k) / (v.2-k))).insert 0).exists_notMem
  have nz : y ≠ 0 := fun h => hy (.inl h)
  refine ⟨y, nz, Set.disjoint_left.mpr ?_⟩
  intro r h hr
  let t := inverseCoord k y r
  have ht : t ∈ S := by simpa only [S, punctures, Set.mem_ofPred_eq, inverseCoord_one, t] using h
  have nt : t - k ≠ 0 := sub_ne_zero.mpr fun e => n (e ▸ ht)
  apply hy
  refine .inr ⟨(r,t), ⟨hr,ht⟩, (div_eq_iff nt).mpr ?_⟩
  unfold t inverseCoord
  rw [add_sub_cancel_left, mul_div_cancel₀ _ nz]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}

namespace Pair

/-- The reciprocal chart on a line with fixed y. -/
def domain (c : E) (y : ℂ) :=
  punctures (c : ℂ)⁻¹ y ∪ punctures (c : ℂ)⁻¹ 1

variable (a : Pair c) {y : ℂ}

omit [FiniteDimensional ℚ E] in
theorem legal (hc : c ≠ 0) (hy : y ≠ 0) {r : ℂ} (hr : r ∉ domain c y) :
    splice (fun _ => y) ((c : ℂ)⁻¹ / r) ∈ (chart c).open.good := by
  have u : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have v : (c : ℂ)⁻¹ ≠ 0 := inv_ne_zero u
  have h := (outside.mp (show r ∉ punctures (c : ℂ)⁻¹ y from fun h => hr (.inl h)))
  have e := (outside.mp (show r ∉ punctures (c : ℂ)⁻¹ 1 from fun h => hr (.inr h)))
  rw [inverseCoord_one] at e
  have nr := e.1
  have nw := div_ne_zero v nr
  rw [BoundaryPair.good_open, good_chart]
  simp only [splice]
  have eq : 1 + (y-1)*((c : ℂ)⁻¹ / r) = inverseCoord (c : ℂ)⁻¹ y r * (y/r) := by
    rw [inverseCoord]
    field_simp
    ring
  rw [eq, show (c : ℂ) * y * ((c : ℂ)⁻¹ / r) = y/r by field_simp,
    show (c : ℂ) * ((c : ℂ)⁻¹ / r) = r⁻¹ by field_simp]
  have nz := div_ne_zero hy nr
  refine ⟨⟨hy, mul_ne_zero h.1 nz, ?_, ?_⟩, nw⟩
  · simpa [inv_pow] using e.2
  · rw [mul_pow]
    intro m
    exact h.2 (mul_right_cancel₀ (pow_ne_zero 2 nz) (m.symm.trans (one_mul _).symm))

def lineAt (hc : c ≠ 0) (hy : y ≠ 0) : C(↥(domain c y)ᶜ, (chart c).U.Pt) where
  toFun r := (chart c).open.point _ (legal hc hy r.property)
  continuous_toFun := by
    apply (chart c).open.continuous_of_coord
    simp only [Plain.coord_point]
    apply continuous_pi
    rintro (_|_)
    · exact continuous_const.div continuous_subtype_val (fun r =>
        by simpa only [inverseCoord_one] using (outside.mp
          (show r.val ∉ punctures (c : ℂ)⁻¹ 1 from fun h => r.property (.inr h))).1)
    · exact continuous_const

/-- In reciprocal coordinates the projections are the given
homeomorphisms on the two larger punctured planes. -/
theorem projected (hy : y ≠ 0) (r : ↥(domain c y)ᶜ) :
    (a.x₂.pt.prodMk a.x₁.pt) (lineAt a.nz hy r) =
      (inverseChart E (c : ℂ)⁻¹ y hy (Plane.forget Set.subset_union_left r),
       inverseChart E (c : ℂ)⁻¹ 1 one_ne_zero (Plane.forget Set.subset_union_right r)) := by
  let g := lineAt a.nz hy
  obtain ⟨x, hx⟩ := (chart c).U.surjective (g r)
  have place : (chart c).open.coord ((chart c).U.loc x) =
      splice (fun _ => y) ((c : ℂ)⁻¹ / r.val) := by
    rw [hx]
    exact (chart c).open.coord_point _ (legal a.nz hy r.property)
  have W : (chart c).U.eval x ((chart c).open.X none) = (c : ℂ)⁻¹ / r.val := congrFun place none
  have Y : (chart c).U.eval x ((chart c).open.X (some ())) = y := congrFun place (some ())
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast a.nz
  have hr : r.val ≠ 0 := by
    simpa only [inverseCoord_one] using (outside.mp
      (show r.val ∉ punctures (c : ℂ)⁻¹ 1 from fun h => r.property (.inr h))).1
  change (a.x₂.pt (g r), a.x₁.pt (g r)) = _
  rw [← hx, ← a.x₂.loc_lift, ← a.x₁.loc_lift]
  apply Prod.ext
  · apply (line E).injective_coord
    funext i
    cases i
    refine Eq.trans ?_ (inverseChart_coord E (c : ℂ)⁻¹ _ hy
      (Plane.forget Set.subset_union_left r)).symm
    change coord (a.x₂.lift x) = (inverseCoord (c : ℂ)⁻¹ y r.val)⁻¹
    apply inv_injective
    rw [a.coord₂, W, Y, inverseCoord, inv_inv, inv_div]
    field_simp
    ring
  · apply (line E).injective_coord
    funext i
    cases i
    refine Eq.trans ?_ (inverseChart_coord E (c : ℂ)⁻¹ 1 one_ne_zero
      (Plane.forget Set.subset_union_right r)).symm
    change coord (a.x₁.lift x) = (inverseCoord (c : ℂ)⁻¹ 1 r.val)⁻¹
    rw [a.coord₁, W, inverseCoord_one]
    field_simp

open FlagGeneration.CurveDetection

/-- The global algebra is full as soon as the common auxiliary point
is regular. The proof uses one separated fibre, chosen here. -/
theorem large (hc : (c : ℂ)^2 ≠ 1) : Rich a.variation.toArithmeticSystem := by
  let k := (c : ℂ)⁻¹
  have nz : k ≠ 0 := inv_ne_zero (by exact_mod_cast a.nz)
  obtain ⟨y,hy,disj⟩ := separate_fibre nz (by simpa only [k, inv_pow, ne_eq, inv_eq_one] using hc)
  have fin : (domain c y).Finite := by
    rw [domain, triple hy, triple one_ne_zero]
    exact Set.toFinite _
  obtain ⟨r,hr⟩ := fin.exists_notMem
  let u : ↥(domain c y)ᶜ := ⟨r,hr⟩
  let g := lineAt a.nz hy
  let f := a.x₂.pt.prodMk a.x₁.pt
  obtain ⟨x, hx⟩ := (chart c).U.surjective (g u)
  have span : MonodromySpan f a.variation.toArithmeticSystem x := by
    have h := rich a.model.crossed
    rw [a.system]
    exact (h.response a.x₂ _).tensor (h.dual.response a.x₁ _)
  obtain ⟨R,gen,val⟩ := span
  rw [rich_betti_iff _ x]
  refine top_unique (gen.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨p,rfl⟩
  have e := congrArg f hx
  obtain ⟨q,hq⟩ := Plane.in_charts fin disj Set.subset_union_left Set.subset_union_right
    (inverseChart E k y hy) (inverseChart E k 1 one_ne_zero) (f.comp g)
    (a.projected hy) u (p.cast e.symm e.symm)
  exact ⟨.mk ((q.map g.continuous).cast hx hx), val _ p (hq.pathCast e e)⟩

/-- The calibration uses w = y = 1. Only w = 1 is prescribed by
the auxiliary section. -/
theorem calibration (hc : (c : ℂ)^2 ≠ 1) :
    ∃ G : VariationBase (chart c), G.center none = 1 ∧
      G.Generates a.variation.toArithmeticSystem := by
  have good : (fun _ => (1 : ℂ)) ∈ (chart c).open.good := by
    rw [BoundaryPair.good_open, good_chart]
    simp [hc]
  obtain ⟨u,hu⟩ := (chart c).U.surjective ((chart c).open.point _ good)
  have place : (chart c).open.coord ((chart c).U.loc u) =
      (algebraMap E ℂ) ∘ (fun _ => (1 : E)) := by
    rw [hu, Plain.coord_point]
    funext i
    simp
  obtain ⟨G, -, hG, gen⟩ := generates (a.large hc) u (fun _ => 1) rfl place
  exact ⟨G,hG,gen⟩

end Pair
end
end SectionConjecture.LogBound.LegendreBlock
