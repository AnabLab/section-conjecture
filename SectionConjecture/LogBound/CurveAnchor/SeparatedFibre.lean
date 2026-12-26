import SectionConjecture.LogBound.LegendreBlock.RegularFibre

/-!
# A separated vertical fibre for the Kummer anchor

In the curve-detection step of the log bound, the multiplier is
prescribed on the base. First fix one of its values distinct from one.
Then choose the scale in the ground field so that the two triples of
punctures on this fibre are disjoint. Loops in this fibre suffice for
the monodromy of the pulled-back Hom coefficient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreTest

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems LegendreBlock

/-- Choose the reciprocal scale outside the finite set of collisions. -/
theorem choose_scale (E : IntermediateField ℚ ℂ) {y : ℂ} (hy : y ≠ 0) (h : y ≠ 1) :
    ∃ c : E, c ≠ 0 ∧ c^2 ≠ 1 ∧
      Disjoint (punctures (c : ℂ)⁻¹ y) (punctures (c : ℂ)⁻¹ 1) := by
  let S : Set ℂ := {r | r = 0 ∨ r ^ 2 = 1}
  have fin : S.Finite := by
    have : S = {0,1,-1} := by ext r; simp [S, sq_eq_one_iff]
    rw [this]
    exact Set.toFinite _
  have bad := fin.union ((fin.prod fin).image (fun p => (p.1 - y * p.2) / (1 - y)))
  obtain ⟨k,hk⟩ := (bad.preimage (Subtype.val_injective.injOn :
    Set.InjOn (fun t : E => (t : ℂ)) _)).exists_notMem
  change (k : ℂ) ∉ S ∪ _ at hk
  have nz : k ≠ 0 := fun e => hk (.inl (.inl (by rw [e]; rfl)))
  have reg : k^2 ≠ 1 := fun e => hk (.inl (.inr (by exact_mod_cast e)))
  refine ⟨k⁻¹, inv_ne_zero nz, by simpa only [inv_pow, ne_eq, inv_eq_one] using reg, ?_⟩
  rw [show ((k⁻¹ : E) : ℂ)⁻¹ = (k : ℂ) from inv_inv _]
  apply Set.disjoint_left.mpr
  intro r hu hv
  have hr : r ∈ S := by simpa [punctures, S] using hv
  apply hk
  refine .inr ⟨(r, inverseCoord k y r), ⟨hr, hu⟩, ?_⟩
  change (r - y * inverseCoord k y r) / (1 - y) = k
  rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm h)), inverseCoord]
  field_simp
  ring

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}

/-- Lift just the chosen fibre. Richness of a variation on the ambient
chart alone would give no control over its pullback. -/
theorem rich_of_fibre {S : Hall} (a : Pair c) (p : Pass S (chart c).U)
    {y : ℂ} (hy : y ≠ 0)
    (disj : Disjoint (punctures (c : ℂ)⁻¹ y) (punctures (c : ℂ)⁻¹ 1))
    (g : C(↥(Pair.domain c y)ᶜ, S.Pt)) (hg : ∀ r, p.pt (g r) = Pair.lineAt a.nz hy r) :
    Rich (hom a.model.L (a.x₁.comp p) (a.x₂.comp p)).toArithmeticSystem := by
  let f := (a.x₂.comp p).pt.prodMk (a.x₁.comp p).pt
  have fin : (Pair.domain c y).Finite := by
    rw [Pair.domain, triple hy, triple one_ne_zero]
    exact Set.toFinite _
  obtain ⟨r,hr⟩ := fin.exists_notMem
  let u : ↥(Pair.domain c y)ᶜ := ⟨r,hr⟩
  obtain ⟨x,hx⟩ := S.surjective (g u)
  have span : MonodromySpan f (hom a.model.L (a.x₁.comp p) (a.x₂.comp p)).toArithmeticSystem x := by
    have h := rich a.model.crossed
    rw [hom_system _ _ _ a.model.system]
    exact (h.response _ _).tensor (h.dual.response _ _)
  obtain ⟨R,gen,val⟩ := span
  rw [rich_betti_iff _ x]
  refine top_unique (gen.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨l,rfl⟩
  have e := congrArg f hx
  obtain ⟨q,hq⟩ := Plane.in_charts fin disj Set.subset_union_left Set.subset_union_right
    (inverseChart E (c : ℂ)⁻¹ y hy) (inverseChart E (c : ℂ)⁻¹ 1 one_ne_zero) (f.comp g)
    (fun t => (congrArg (a.x₂.pt.prodMk a.x₁.pt) (hg t)).trans (a.projected hy t))
    u (l.cast e.symm e.symm)
  exact ⟨.mk ((q.map g.continuous).cast hx hx), val _ l (hq.pathCast e e)⟩

end SectionConjecture.LogBound.LegendreTest
