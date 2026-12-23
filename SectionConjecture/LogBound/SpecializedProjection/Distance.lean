import SectionConjecture.LogBound.SpecializedProjection.Tests

/-!
# Proximity on a common affine open

For (11.1) and Proposition 12.1 (`prop:two`), estimate each of the
lifted coordinate differences by a constant times the original error.
The constant and the neighborhood depend only on the function, before
the graph, marking, and closed sample vary.
-/

open SAV Filter Topology

namespace SectionConjecture.LogBound.Counterexample

open AV Vertical Projection.Geometry Coordinates Equations

noncomputable section

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}

namespace Original.Charts.Multiple.Ring

open AV.Local MvPolynomial

variable (D : s.Ring c)

/-- Evaluation at the original local tuple in the completed field. -/
def localPoint : D.S →ₐ[k] ℂ_[p] := (completion k p).comp D.S.val

/-- Error on the input coordinates alone. -/
def gap (f : D.S →ₐ[k] ℂ_[p]) : ℝ := dist (f ∘ D.inputSlot) (c.input o.I.u)

/-- Approach the tuple by arbitrary points of the open with small input error. -/
def approaching := Filter.comap D.gap (𝓝 0)

theorem gap_zero : Tendsto D.gap D.approaching (𝓝 0) := tendsto_comap

private theorem polynomial (u : Algebra.adjoin k (Set.range (c.entries o))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ g in D.approaching,
      ‖g (Subalgebra.inclusion D.input u) - D.localPoint (Subalgebra.inclusion D.input u)‖ ≤
        K * D.gap g := by
  classical
  let B := Algebra.adjoin k (Set.range (c.entries o))
  let z := fun i => (⟨c.entries o i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : B)
  let w := Finset.univ.image z
  have h : Algebra.adjoin k (w : Set B) = ⊤ := by
    rw [show (w : Set B) = Set.range z by simp [w], Algebra.adjoin_range_eq_range_aeval,
      AlgHom.range_eq_top]
    intro a
    obtain ⟨v, rfl⟩ := Graph.poly_surjective a
    refine ⟨v, ?_⟩
    apply Subtype.ext
    change B.val (aeval z v) = aeval (c.entries o) v
    rw [comp_aeval_apply]
    rfl
  let i := Subalgebra.inclusion D.input
  obtain ⟨K, hK, h'⟩ := regular_bound (D.localPoint.comp i) h u
  refine ⟨K, hK, ?_⟩
  filter_upwards [D.gap_zero.eventually_le_const zero_lt_one] with g hg
  apply h' _ dist_nonneg hg (g.comp i)
  intro r hr
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
  rw [← dist_eq_norm]
  exact dist_le_pi_dist (g ∘ D.inputSlot) (c.input o.I.u) j

/-- Rational functions are Lipschitz at the local tuple. The estimate
holds for every sufficiently close evaluation, uniformly in the graph. -/
theorem bound (r : D.S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ g in D.approaching,
      ‖g r - D.localPoint r‖ ≤ K * D.gap g := by
  obtain ⟨d, hd, hd', hm⟩ := Equations.common k (a := c.entries o) {r.val} (by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    exact D.field r.property)
  let d' := Subalgebra.inclusion D.input ⟨d, hd⟩
  have hn : D.localPoint d' ≠ 0 := (map_ne_zero_iff (completion k p)
    (completion k p).injective).mpr hd'
  obtain ⟨H, hH, hv⟩ := D.polynomial ⟨d, hd⟩
  obtain ⟨K, hK, hu⟩ := D.polynomial ⟨r.val * d, hm _ (Finset.mem_singleton_self _)⟩
  let a := D.localPoint
  have hpos : 0 < ‖a d'‖ / 2 := half_pos (norm_pos_iff.mpr hn)
  have hh : Tendsto (fun g => H * D.gap g) D.approaching (𝓝 0) := by
    simpa only [mul_zero] using D.gap_zero.const_mul H
  refine ⟨(K + ‖a r‖ * H) / (‖a d'‖ / 2), by positivity, ?_⟩
  filter_upwards [hv, hu, hh.eventually_lt_const hpos] with g hg hu' ht
  change ‖g d' - a d'‖ ≤ H * D.gap g at hg
  change ‖g (r * d') - a (r * d')‖ ≤ K * D.gap g at hu'
  have hl : ‖a d'‖ / 2 ≤ ‖g d'‖ := by
    have h := norm_le_norm_sub_add (a d') (g d')
    rw [norm_sub_rev] at h
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  refine (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans ?_
  rw [← norm_mul]
  have he : (g r - a r) * g d' = (g (r * d') - a (r * d')) - a r * (g d' - a d') := by
    rw [map_mul, map_mul]
    ring
  rw [show D.localPoint = a from rfl, he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, add_mul, mul_assoc ‖a r‖]
  exact add_le_add hu' (mul_le_mul_of_nonneg_left hg (norm_nonneg _))

end Original.Charts.Multiple.Ring

end

end SectionConjecture.LogBound.Counterexample
