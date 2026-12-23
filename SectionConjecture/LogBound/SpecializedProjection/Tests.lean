import SectionConjecture.LogBound.SpecializedProjection.Coefficients
import SectionConjecture.LogBound.SpecializedProjection.Compatibility
import SectionConjecture.LogBound.Equations.Ring

/-!
# Fixed tests on the input model

Proposition 12.1 (`prop:two`). Enlarge the ring of (12.1) once and
choose finite lists of functions and constants. These choices precede
the stages, the marked graph and all receiver embeddings.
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

theorem with_chart (s : l.Multiple) (c : x.Coordinates) :
    ∃ D : s.Ring c, Nonempty (Arithmetic P l.T.toChart D.projected) := by
  obtain ⟨D⟩ := s.ring_exists c
  obtain ⟨W, hW, hw, h⟩ := arithmetic_chart P _ D.field l.T.toChart D.projected
  let V := D.S ⊔ Algebra.adjoin k W
  have hv : D.S ≤ V := le_sup_left
  have hv' : W ⊆ V := fun _ ha =>
    (show Algebra.adjoin k W ≤ V from le_sup_right) (Algebra.subset_adjoin ha)
  let D' : s.Ring c := {
    S := V
    fg := D.fg.sup (Subalgebra.fg_def.mpr ⟨W, hW, rfl⟩)
    input := D.input.trans hv
    field := sup_le D.field (Algebra.adjoin_le hw)
    point := fun r => hv (D.point r)
    horizontal := fun r => hv (D.horizontal r)
    vertical := fun r => hv (D.vertical r) }
  exact ⟨D', h V hv hv'⟩

variable (D : s.Ring c)

/-- The original entries in the enlarged algebra, with repetitions allowed. -/
def inputSlot (i : (c.s ⊕ c.t) ⊕ Fin (model G).dim) : D.S :=
  ⟨c.entries o i, D.input (Algebra.subset_adjoin (Set.mem_range_self i))⟩

/-- Data for passing from arithmetic to geometric evaluations. -/
structure Tests where
  values : Finset D.S
  coeff : Finset k
  apply : ∀ (V : Subalgebra P.F ℂ_[p]) (ψ : V →ₐ[P.F] ℂ_[p]),
    SpecializedProjection.Fixed coeff V.val.toRingHom ψ.toRingHom →
    ∀ (g : D.S →ₐ[k] ℂ_[p]), g '' (values : Set D.S) ⊆ V →
      ∀ z : P.A.Point V, P.A.map V.val z = down P (l.T.toChart.point (g.comp D.projected)) →
        ∃ f : D.S →ₐ[k] ℂ_[p],
          (∀ i, ∀ a : V, V.val a = g (D.inputSlot i) → f (D.inputSlot i) = ψ a) ∧
          P.A.map ψ z = down P (l.T.toChart.point (f.comp D.projected))

theorem tests (A : Arithmetic P l.T.toChart D.projected) : Nonempty D.Tests := by
  classical
  have : Algebra.FiniteType k D.S := (Subalgebra.fg_iff_finiteType D.S).mp D.fg
  let t := Set.range D.inputSlot ∪ A.tests
  have ht : t.Finite := (Set.finite_range _).union A.finite
  obtain ⟨u, W, hu, h⟩ := SpecializedProjection.transfer k ht.toFinset
  refine ⟨⟨u, W, ?_⟩⟩
  intro V ψ hψ g hg z hz
  obtain ⟨f, hf⟩ := h V.val.toRingHom ψ.toRingHom Subtype.val_injective hψ g
    (fun v hv => ⟨⟨g v, hg ⟨v, hv, rfl⟩⟩, rfl⟩)
  refine ⟨f, fun i => hf _ (ht.mem_toFinset.mpr (.inl (Set.mem_range_self i))), ?_⟩
  apply A.compatible V ψ g f _ _ z hz
  · exact (Set.image_mono (fun _ hv => hu (ht.mem_toFinset.mpr (.inr hv)))).trans hg
  · exact fun v hv => hf _ (ht.mem_toFinset.mpr (.inr hv))

end Original.Charts.Multiple.Ring

end

end SectionConjecture.LogBound.Counterexample
