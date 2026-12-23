import SectionConjecture.LogBound.Equations.Chart
import SectionConjecture.LogBound.Equations.Specialize

/-!
# A common algebra for the abelian point and the projected tuple

The coordinates of (12.1) lie in the field fixed by the choice of
the initial lift, so we can work on a single affine open of the input
locus. The point identity specializes as an equality of scheme points.
The approximating logarithm entries are treated as algebraic variables.
-/

open SAV Filter Topology

namespace SectionConjecture.LogBound.Counterexample

open AV Vertical Projection.Geometry Coordinates Equations

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}

/-- The local input to §11 before the embedding into the completion. -/
def Coordinates.entries (c : x.Coordinates) (o : x.Original) :
    (c.s ⊕ c.t) ⊕ Fin (model G).dim → PadicAlgCl p := Sum.elim c.tuple o.I.u

theorem Coordinates.entries_field (c : x.Coordinates) (o : x.Original) :
    IntermediateField.adjoin k (Set.range (c.entries o)) =
      enlarged (jointField x.f x.z) o.I.u := by
  rw [entries, Set.Sum.elim_range, enlarged, ← c.field_eq, IntermediateField.adjoin_adjoin_left]

namespace Original.Charts.Multiple

/-- Common ring of definition on the pullback to the original locus. -/
structure Ring (s : l.Multiple) (c : x.Coordinates) where
  S : Subalgebra k (PadicAlgCl p)
  fg : S.FG
  input : Algebra.adjoin k (Set.range (c.entries o)) ≤ S
  field : S ≤ (IntermediateField.adjoin k (Set.range (c.entries o))).toSubalgebra
  point : ∀ r, s.q r ∈ S
  horizontal : ∀ r, s.J.z r ∈ S
  vertical : ∀ j, s.J.v j ∈ S

theorem ring_exists (s : l.Multiple) (c : x.Coordinates) : Nonempty (s.Ring c) := by
  obtain ⟨S, hf, hi, he, hq, hz, hv⟩ := finite_algebra (c.entries o) s.q s.J.log.base s.J.v
    (by rw [c.entries_field]; exact s.J.full)
  exact ⟨⟨S, hf, hi, he, hq, hz, hv⟩⟩

namespace Ring

private def generic {A : AbVar k} (C : Chart A) : A.Point C.R :=
  Additive.ofMul C.inclusion

variable (D : s.Ring c)

theorem source (r : x.chart.R) : x.f r ∈ D.S := by
  apply chart_range (C := x.chart) x.f c.gens _ r
  rintro _ ⟨a, ha, rfl⟩
  exact D.input (Algebra.subset_adjoin (Set.mem_range_self
    (f := c.entries o) (.inl (.inl ⟨a, ha⟩))))

def original : x.chart.R →ₐ[k] D.S := x.f.codRestrict D.S D.source

def projected : l.T.R →ₐ[k] D.S := s.q.codRestrict D.S D.point

def z (r : l.T.R) : D.S := ⟨s.J.z r, D.horizontal r⟩

def v (j : Fin P.a) : D.S := ⟨s.J.v j, D.vertical j⟩

/-- The equality of (12.1) holds over the ring even at points other
than the point used to define it. -/
theorem identity :
    (target P).map D.projected (generic l.T.toChart) =
      s.M • l.φ.hom.base D.S (G.map D.original (generic x.chart)) := by
  apply Equations.injective _ D.S
  rw [map_nsmul, l.φ.hom.base_map, ← G.map_comp, ← (target P).map_comp]
  change l.T.toChart.point s.q = s.M • l.φ.hom.base _ (x.chart.point x.f)
  rw [x.point, s.eq]

/-- Specialization to an arbitrary field-valued point of the open. -/
theorem point_eq {K : Type} [Field K] [Algebra k K] (g : D.S →ₐ[k] K) :
    l.T.toChart.point (g.comp D.projected) =
      s.M • l.φ.hom.base _ (x.chart.point (g.comp D.original)) := by
  have h := congrArg ((target P).map g) D.identity
  rw [map_nsmul, l.φ.hom.base_map, ← G.map_comp, ← (target P).map_comp] at h
  exact h

attribute [local instance] completedAlgebra

variable {b : c.Prepared o.I.u}

/-- The point in the original chart coincides with the one used to
define the arithmetic graph, by equality on the fixed generators. -/
theorem same {n : ℕ} {g : D.S →ₐ[k] b.model.graph n}
    (hg : Graph.Matches (e := completion k p) (a := c.entries o) b.model D.input g)
    {f : x.chart.R →ₐ[k] b.model.graph n}
    (hf : ∀ j : c.s, f j = b.model.coord n (.inl (.inl j))) : g.comp D.original = f := by
  apply AlgHom.ext_of_adjoin_eq_top c.gens
  intro r hr
  let j : c.s := ⟨r, hr⟩
  change g (D.original j) = f j
  rw [hf]
  exact Graph.Matches.input _ hg (.inl (.inl j)) (D.source j)

/-- The approximation on a single graph, with the fixed multiple and
projector of the local tuple. -/
structure Centre (D : s.Ring c) (b : c.Prepared o.I.u) (n : ℕ) where
  eval : D.S →ₐ[k] b.model.graph n
  matchInput : Graph.Matches (e := completion k p) (a := c.entries o) b.model D.input eval
  source_eq : x.chart.point (eval.comp D.original) = b.abelian n

/-- The same graph point serves all equations, with arbitrary open
conditions on the finitely many entries in use. -/
theorem centres (b : c.Prepared o.I.u) {W : Set (D.S → ℂ_[p])}
    (hW : W ∈ 𝓝 (completion k p ∘ D.S.val)) :
    ∀ᶠ n in atTop, ∃ E : D.Centre b n, (b.model.graph n).val ∘ E.eval ∈ W := by
  filter_upwards [b.valid, Graph.near (e := completion k p) (a := c.entries o)
    b.model D.fg D.input D.field hW] with n hn he
  obtain ⟨g, hg, hg'⟩ := he
  obtain ⟨f, hf, _, hf'⟩ := hn.2
  refine ⟨⟨g, hg, ?_⟩, hg'⟩
  rw [D.same (b := b) hg hf', hf]

namespace Centre

variable {D : s.Ring c} {n : ℕ} (E : D.Centre b n)

/-- Compare with the value of the projection used by the Kummer tower. -/
theorem projected_point :
    down P ((target P).map (b.model.graph n).val
      (l.T.toChart.point (E.eval.comp D.projected))) =
      s.M • P.point (G.map (b.model.graph n).val (b.abelian n)) := by
  rw [D.point_eq, E.source_eq, map_nsmul, l.φ.hom.base_map, map_nsmul, l.φ.project]

/-- All polynomial identities at the actual tuple, with no dependence
of the threshold for n on the equation. -/
theorem equations {σ : Type} (w : σ → D.S) (F : MvPolynomial σ k)
    (h : MvPolynomial.aeval (D.S.val ∘ w) F = 0) :
    MvPolynomial.aeval (E.eval ∘ w) F = 0 := by
  rw [Function.comp_def, ← MvPolynomial.comp_aeval_apply,
    map_eq_zero_iff D.S.val Subtype.val_injective] at h
  rw [Function.comp_def, ← MvPolynomial.comp_aeval_apply, h, map_zero]

end Centre

end Ring
end Original.Charts.Multiple
end
end SectionConjecture.LogBound.Counterexample
