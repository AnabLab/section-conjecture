import SectionConjecture.LogBound.MarkedCharts.Basic

/-!
# The generic tests for a punctured line

For the separated sections in trmark 175–206, install their values and all
required differences at the generic point before taking the finite spread.
The complex path interpolation imposes separate conditions at the vertices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {E L : Type} [CommRing E] [CommRing L]

/-- A finite list for the generic-unit conclusion of `Centre.choose`.
Keep the section values themselves as well as the separation tests. -/
def lineTests (P : Finset L) (a : L) : Set L :=
  let S : Set L := insert a (P : Set L)
  S ∪ {z | ∃ x ∈ S, ∃ y ∈ P, x ≠ y ∧ z = x - y}

theorem lineTests_finite (P : Finset L) (a : L) : (lineTests P a).Finite := by
  have hs := P.finite_toSet.insert a
  refine hs.union (Set.Finite.subset ((hs.prod P.finite_toSet).image
    (fun z : L × L => z.1 - z.2)) ?_)
  rintro z ⟨x, hx, y, hy, _, rfl⟩
  exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- The block for a list of nonzero tests. The zero section lifts by `map_zero`. -/
def lineUnits (P : Finset L) (a : L) : Set L := lineTests P a \ {0}

theorem lineUnits_finite (P : Finset L) (a : L) : (lineUnits P a).Finite :=
  (lineTests_finite P a).subset Set.sdiff_subset

theorem zero_notMem_lineUnits (P : Finset L) (a : L) : 0 ∉ lineUnits P a :=
  fun h => h.2 rfl

/-- If the auxiliary section is free, take a rational constant outside the finite set. -/
theorem exists_aux [CharZero L] (P : Finset L) : ∃ n : ℕ, (n : L) ∉ P :=
  (P.finite_toSet.preimage (Nat.cast_injective (R := L)).injOn).exists_notMem

private theorem pullLine (f : E →+* L) (hf : Function.Injective f)
    (P : Finset L) (a : L) (ha : a ∉ P)
    (inside : lineTests P a ⊆ Set.range f)
    (units : ∀ x ∈ insert a (P : Set L), ∀ y ∈ P, x ≠ y → ∃ u : Eˣ, f u = x - y) :
    ∃ C : PuncturedLineData E, f C.aux = a ∧ f '' (C.holes : Set E) = P := by
  classical
  obtain ⟨b, hb⟩ := inside (show a ∈ lineTests P a from .inl (.inl rfl))
  let Q := (P.finite_toSet.preimage hf.injOn).toFinset
  have hq (x : E) : x ∈ Q ↔ f x ∈ P := by simp [Q]
  have sep (x y : E) (hx : f x = a ∨ f x ∈ P) (hy : y ∈ Q) (hn : f x ≠ f y) :
      IsUnit (x - y) := by
    obtain ⟨u, hu⟩ := units _ hx _ ((hq y).mp hy) hn
    exact ⟨u, hf (hu.trans (map_sub f x y).symm)⟩
  refine ⟨⟨Q, b, fun x hx y hy hn => sep x y (.inr ((hq x).mp hx)) hy (hf.ne hn),
    fun y hy => sep b y (.inl hb) hy ?_⟩, hb, ?_⟩
  · intro he
    exact ha ((hb.symm.trans he).symm ▸ (hq y).mp hy)
  · ext y
    change (∃ x ∈ Q, f x = y) ↔ y ∈ P
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hq x).mp hx
    · intro hy
      obtain ⟨x, rfl⟩ := inside (show y ∈ lineTests P a from .inl (.inr hy))
      exact ⟨x, (hq x).mpr hy, rfl⟩

/-- Recover the original holes without duplicating any of them. -/
theorem liftLine (f : E →+* L) (hf : Function.Injective f)
    (P : Finset L) (a : L) (ha : a ∉ P)
    (inside : lineTests P a ⊆ Set.range f)
    (units : ∀ y ∈ lineTests P a, y ≠ 0 → ∃ u : Eˣ, f u = y) :
    ∃ C : PuncturedLineData E, f C.aux = a ∧ f '' (C.holes : Set E) = P := by
  refine pullLine f hf P a ha inside fun x hx y hy hxy => ?_
  exact units _ (.inr ⟨_, hx, _, hy, hxy, rfl⟩) (sub_ne_zero.mpr hxy)

/-- Install the line as one block of a larger finite list. -/
theorem liftLine_of_units (f : E →+* L) (hf : Function.Injective f)
    (P : Finset L) (a : L) (ha : a ∉ P) {s : Set L} (sub : lineUnits P a ⊆ s)
    (units : ∀ y ∈ s, y ≠ 0 → ∃ u : Eˣ, f u = y) :
    ∃ C : PuncturedLineData E, f C.aux = a ∧ f '' (C.holes : Set E) = P := by
  refine liftLine f hf P a ha ?_ fun y hy hn => units y (sub ⟨hy, hn⟩) hn
  intro y hy
  by_cases hn : y = 0
  · exact ⟨0, by rw [hn, map_zero]⟩
  · obtain ⟨u, hu⟩ := units y (sub ⟨hy, hn⟩) hn
    exact ⟨u, hu⟩

/-- One finite list suffices to descend an existing line. Inverse entries
are used only for the differences known to be units. -/
def lineEntries (C : PuncturedLineData L) : Set L :=
  let t := lineTests C.holes C.aux
  t ∪ Ring.inverse '' t

theorem lineEntries_finite (C : PuncturedLineData L) : (lineEntries C).Finite :=
  (lineTests_finite _ _).union ((lineTests_finite _ _).image _)

/-- Reconstruct separated sections in a subring containing the entries. -/
theorem descendLine [Nontrivial L] (f : E →+* L) (hf : Function.Injective f)
    (C : PuncturedLineData L) (h : lineEntries C ⊆ Set.range f) :
    ∃ D : PuncturedLineData E, f D.aux = C.aux ∧ f '' (D.holes : Set E) = C.holes := by
  have ha : C.aux ∉ C.holes := fun ha => (C.clear _ ha).ne_zero (sub_self _)
  refine pullLine f hf C.holes C.aux ha (fun _ hx => h (.inl hx)) ?_
  intro x hx y hy hxy
  have hm : x - y ∈ lineTests C.holes C.aux := .inr ⟨_, hx, _, hy, hxy, rfl⟩
  have hu : IsUnit (x - y) := by
    rcases hx with rfl | hx
    · exact C.clear _ hy
    · exact C.sep _ hx _ hy hxy
  obtain ⟨z, hz⟩ := h (.inl hm)
  obtain ⟨v, hv⟩ := h (.inr ⟨_, hm, rfl⟩)
  have hzv : z * v = 1 := hf (by rw [map_mul, hz, hv, Ring.mul_inverse_cancel _ hu, map_one])
  exact ⟨Units.mkOfMulEqOne z v hzv, hz⟩

end SectionConjecture.LogBound.MarkedCharts
