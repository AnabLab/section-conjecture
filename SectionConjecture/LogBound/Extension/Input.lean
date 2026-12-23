import SectionConjecture.LogBound.Extension.Transport
import SectionConjecture.LogBound.Preparation

/-!
# The input tuple of §11 and the fields of its projected coordinates

The lift of the original point is evaluated in its own chart. The
normalization at zero is used only to specify the logarithm coordinates.
After projection an arbitrary multiple can be lifted by the section at
zero. Its correction is defined over the original point field.
-/

open SAV IntermediateField

namespace SectionConjecture.LogBound

open AV Vertical

noncomputable section

namespace Vertical

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]
  {G : AbVar k} {C : Chart G} {n : ℕ}

/-- Adjoin the vertical entries and view the resulting field over k. -/
def enlarged (E : IntermediateField k L) (u : Fin n → L) : IntermediateField k L :=
  (adjoin E (Set.range u)).restrictScalars k

theorem enlarged_base (E : IntermediateField k L) (u : Fin n → L) : E ≤ enlarged E u := by
  intro a ha
  exact (adjoin E (Set.range u)).algebraMap_mem (⟨a, ha⟩ : E)

theorem enlarged_coord (E : IntermediateField k L) (u : Fin n → L) (i : Fin n) :
    u i ∈ enlarged E u := subset_adjoin E _ (Set.mem_range_self i)

/-- Descend the chart coordinates of a point already defined over E. -/
theorem chart_over (E : IntermediateField k L) (q : C.R →ₐ[k] L) (P : G.Point E)
    (h : C.point q = G.map E.val P) :
    ∃ g : C.R →ₐ[k] E, C.point g = P ∧ E.val.comp g = q := by
  have hp : AV.image P ∈ Set.range C.inclusion.left := by
    rw [← AV.image_map E.val P, ← h]
    exact ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := SAV.lift_spec_patch C.inclusion (Additive.toMul P) (by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum E) w default]
    exact hp)
  have he : C.point g = P := congrArg Additive.ofMul hg
  refine ⟨g, he, C.point_injective ?_⟩
  rw [← C.map_point, he, h]

end Vertical

namespace Counterexample

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G A : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {n a : ℕ} {x : Counterexample G U m y}

/-- The two sections and the extra n entries used in the approximation
of §11. The lift via the point section needs no more coordinates. -/
structure Lift (x : Counterexample G U m y) (V : Family G n) where
  point : V.Section x.chart
  origin : V.Normalized x.origin
  u : Fin n → PadicAlgCl p
  log : origin.Logged (V.map x.f point.val) x.z u

theorem lift_exists (x : Counterexample G U m y) (V : Family G n) : Nonempty (x.Lift V) := by
  obtain ⟨s⟩ := V.exists_section x.chart
  obtain ⟨l⟩ := V.normalized x.origin
  obtain ⟨u, h⟩ := l.exists_vertical (X := V.map x.f s.val) (z₀ := x.z)
    (by rw [s.at_point, x.point]; exact x.log)
  exact ⟨⟨s, l, u, h⟩⟩

namespace Lift

attribute [local instance] Coordinates.completedAlgebra

variable {V : Family G n} {W : Family A a} {T : OriginChart A}
  (I : x.Lift V) (F : V.Hom W) (t : W.Normalized T)

def Y := V.map x.f I.point.val

theorem projection : V.π _ I.Y = y := (I.point.at_point x.f).trans x.point

/-- Use the same lift at every centre in the fixed affine chart. -/
theorem at_centres (c : x.Coordinates) (b : c.Prepared I.u) :
    ∀ᶠ j in Filter.atTop, ∃ g : x.chart.R →ₐ[k] b.model.graph j,
      V.π _ (V.map g I.point.val) = b.abelian j ∧
      RingHom.ker x.f ≤ RingHom.ker g ∧ ∀ i : c.s, g i = b.model.coord j (.inl (.inl i)) := by
  filter_upwards [b.valid] with j hj
  obtain ⟨g, hg, ht⟩ := hj.2
  exact ⟨g, (I.point.at_point g).trans hg, ht⟩

/-- The point and change-of-lift correction for (12.1) are defined
over any field of definition of the original point coordinates. -/
theorem correction (M : ℕ) (q : T.R →ₐ[k] PadicAlgCl p)
    (hq : T.toChart.point q = M • F.base _ y) (E : IntermediateField k (PadicAlgCl p))
    (hf : ∀ r, x.f r ∈ E) :
    (∀ r, q r ∈ E) ∧
      ∀ i, t.values (W.map q t.val - M • F.total _ I.Y) i ∈ E := by
  let g := x.f.codRestrict E.toSubalgebra hf
  have he : E.val.comp g = x.f := rfl
  let P := M • F.base E (x.chart.point g)
  have hp : T.toChart.point q = A.map E.val P := by
    unfold P
    rw [map_nsmul, F.base_map, x.chart.map_point, he, x.point, hq]
  obtain ⟨r, hr, hr'⟩ := chart_over E q P hp
  refine ⟨fun i => ?_, ?_⟩
  · rw [← hr']
    exact (r i).property
  let Q := W.map r t.val - M • F.total E (V.map g I.point.val)
  have hQ : W.π _ Q = 0 := by
    unfold Q
    rw [map_sub, map_nsmul, F.commute, I.point.at_point, t.at_point, hr]
    exact sub_self _
  obtain ⟨v, hv⟩ := (W.kernel Q).mp hQ
  have hm : W.map q t.val - M • F.total _ I.Y = W.ι _ (E.val ∘ v) := by
    rw [← W.vector, hv]
    unfold Q Y
    rw [map_sub, map_nsmul, F.total_map, V.comp, he, W.comp, hr']
  intro i
  rw [hm, t.on_kernel]
  exact (v i).property

end Lift
end Counterexample
end
end SectionConjecture.LogBound
