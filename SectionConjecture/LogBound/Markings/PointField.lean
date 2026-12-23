import SectionConjecture.AbelianVarieties.ChartMap
import SectionConjecture.LogBound.Extension.Input
import SectionConjecture.LogBound.Markings.Generic

/-!
# Finite coordinate lists for a marking

The relative degree in Proposition 12.1 is over the arithmetic graph
field, which need not be algebraically closed. Record an actual list of
chart generators for each division point. Two embeddings agree on this
list precisely when they agree on the point.
-/

open SAV

namespace SectionConjecture.LogBound.Marking

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L : IntermediateField F K} {h n : ℕ}

open AV IntermediateField

/-- Finite affine coordinates of one point of the marked fiber. -/
structure Coordinates (P : A.Point K) where
  C : Chart A
  s : Finset C.R
  spans : Algebra.adjoin F (s : Set C.R) = ⊤
  f : C.R →ₐ[F] K
  point : C.point f = P

namespace Coordinates

theorem exists_for (P : A.Point K) : Nonempty (Coordinates P) := by
  obtain ⟨C, f, h⟩ := exists_chart P
  obtain ⟨s, hs⟩ := C.generators
  exact ⟨⟨C, s, hs, f, h⟩⟩

variable {P : A.Point K} (c : Coordinates P)

def entries := c.f '' (c.s : Set c.C.R)

theorem finite : c.entries.Finite := c.s.finite_toSet.image _

theorem agrees {M : Type} [Field M] [Algebra F M] (g g' : K →ₐ[F] M) :
    A.map g P = A.map g' P ↔ Set.EqOn g g' c.entries := by
  conv_lhs => rw [← c.point, c.C.map_point, c.C.map_point]
  rw [c.C.point_injective.eq_iff]
  constructor
  · rintro e _ ⟨x, _, rfl⟩
    exact DFunLike.congr_fun e x
  · intro h
    exact AlgHom.ext_of_adjoin_eq_top c.spans fun a ha => h ⟨a, ha, rfl⟩

theorem descends (E : IntermediateField F K) (h : c.entries ⊆ E) :
    ∃ y, A.map E.val y = P := by
  obtain ⟨y, hy⟩ := Chart.descend c.f c.spans E (fun i => h ⟨i, i.property, rfl⟩)
  exact ⟨_, hy.trans c.point⟩

theorem algebraic [CharZero F] [IsAlgClosed K] (Q : A.Point L)
    (hn : 0 < n) (he : n • P = A.map L.val Q) :
    ∀ z ∈ c.entries, IsAlgebraic L z := by
  let E := (algebraicClosure L K).restrictScalars F
  have : IsAlgClosed E := show IsAlgClosed (algebraicClosure L K) from
    IsAlgClosure.isAlgClosed L
  have hl : L ≤ E := fun x hx =>
    (algebraicClosure L K).algebraMap_mem (⟨x, hx⟩ : L)
  let i := inclusion hl
  have hi : E.val.comp i = L.val := rfl
  obtain ⟨y, hy⟩ := PowAPI.surj A E hn (A.map i Q)
  change n • y = A.map i Q at hy
  have ht : n • (P - A.map E.val y) = 0 := by
    rw [smul_sub, he, ← map_nsmul, hy, ← A.map_comp, hi, sub_self]
  obtain ⟨w, _, hw⟩ := PowAPI.desc A hn E.val _ ht
  have hp : c.C.point c.f = A.map E.val (w + y) := by
    rw [map_add, hw, sub_add_cancel, c.point]
  obtain ⟨f, _, hf⟩ := Vertical.chart_over E c.f _ hp
  rintro _ ⟨a, _, rfl⟩
  rw [← hf]
  exact mem_algebraicClosure_iff.mp (f a).property

end Coordinates

end
end SectionConjecture.LogBound.Marking
