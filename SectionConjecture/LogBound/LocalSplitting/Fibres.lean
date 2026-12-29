import SectionConjecture.LogBound.FullRows.MatchedLeaves

/-!
# The physical permutation of the full marking lists

Proof-InternalSpecialization §1 and Proof-MarkedFibres ("Equality of germs and weights"): on the
split disk each section through the shifted point is the restriction of precisely one original
section, because those sections already exhaust its fibre. So the full lists of lifts and frames
at the two arguments are two enumerations of the same sections, which gives a bijection `ρ` of
the full lists. It does not depend on the remaining increment, the sampling parameter or the
common cusp root, and it is extended by the identity on the window index. The frozen units of the
arc row at `i` are those of the common row at `ρ i`, so the leaves of the common row reindexed by
`ρ` are matched with those of the arc row (`FullRows.Leaves.Matched`), and the two calculations
have the same leaf gates. Reindexing the full list first avoids any equivariance of a rule
choosing representatives.

* `listMatch`, `listMatch_spec`, `listMatch_unique`: the bijection of two full lists of the same
  sections; `windowMatch`: extended by the identity on the windows.
* `FullRows.Leaves.reindex`: the leaves of a calculation with the letters renamed;
  `reindex_unit`, `bounded_reindex`, `reindex_gates`.
* `matched_reindex`: arc leaves whose frozen units are those of the common leaves at `ρ` are
  matched with the reindexed common leaves.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation

namespace LocalSplitting

/-! ## Two full lists of the same sections -/

section Lists

variable {Sec La Lb : Type} {ea : La → Sec} {eb : Lb → Sec}

/-- **The physical permutation.** For two full lists of the sections over the split
neighbourhood (each list element gives a section, each section occurs exactly once), the element
of the second list with the same section as an element of the first. -/
def listMatch (ha : Function.Bijective ea) (hb : Function.Bijective eb) : La ≃ Lb :=
  (Equiv.ofBijective ea ha).trans (Equiv.ofBijective eb hb).symm

/-- The matched elements have the same section. -/
theorem listMatch_spec (ha : Function.Bijective ea) (hb : Function.Bijective eb) (l : La) :
    eb (listMatch ha hb l) = ea l :=
  (Equiv.ofBijective eb hb).apply_symm_apply (ea l)

/-- The physical permutation is the only map matching the sections. -/
theorem listMatch_unique (ha : Function.Bijective ea) (hb : Function.Bijective eb)
    {ρ : La → Lb} (h : ∀ l, eb (ρ l) = ea l) : ρ = listMatch ha hb :=
  funext fun l => hb.1 ((h l).trans (listMatch_spec ha hb l).symm)

/-- The physical permutation extended by the identity on the window index. -/
def windowMatch (P : ℕ) (ha : Function.Bijective ea) (hb : Function.Bijective eb) :
    La × Fin P ≃ Lb × Fin P :=
  (listMatch ha hb).prodCongr (Equiv.refl _)

@[simp]
theorem windowMatch_apply (P : ℕ) (ha : Function.Bijective ea) (hb : Function.Bijective eb)
    (l : La) (w : Fin P) : windowMatch P ha hb (l, w) = (listMatch ha hb l, w) :=
  rfl

end Lists

end LocalSplitting

/-! ## Reindexed leaves -/

namespace FullRows.Leaves

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {ι : Type} {W : ValuedEnvironment ι}
  {R : Reg ι} {α β : Type}

/-- The leaves of a calculation with the letters renamed by `ρ`: the letter `a` has the gates of
the letter `ρ a`. -/
def reindex (C : Leaves (p := p) R β) (ρ : α ≃ β) : Leaves (p := p) R α where
  K := C.K
  J := C.J
  P := C.P
  σ := C.σ
  y := C.y
  rel := C.rel
  G k a := C.G k (ρ a)
  good := C.good
  conv k hk a := C.conv k hk (ρ a)
  conv' k hk a := C.conv' k hk (ρ a)

variable (E : ι → LocalPriceExtension p)

/-- The frozen units of the reindexed leaves. -/
theorem reindex_unit (C : Leaves (p := p) R β) (ρ : α ≃ β) (k : ι) (hk : C.good k) (a : α) :
    (C.reindex ρ).unit E k hk a = C.unit E k hk (ρ a) :=
  rfl

/-- The evaluated units of the reindexed leaves. -/
theorem reindex_units (C : Leaves (p := p) R β) (ρ : α ≃ β) (a : α) :
    (C.reindex ρ).units E a = C.units E (ρ a) :=
  rfl

variable {E}

/-- The local bounds pass to the reindexed leaves. -/
theorem bounded_reindex {C : Leaves (p := p) R β} (hb : C.Bounded (W := W) E) (ρ : α ≃ β) :
    (C.reindex ρ).Bounded (W := W) E :=
  fun a => hb (ρ a)

/-- The leaf gates of the reindexed leaves are the leaf gates of the renamed letters, with the
renamed clipping letter. -/
theorem reindex_gates {C : Leaves (p := p) R β} (hb : C.Bounded (W := W) E) (ρ : α ≃ β)
    (o a : α) :
    (C.reindex ρ).gates E (bounded_reindex hb ρ) o a = C.gates E hb (ρ o) (ρ a) := by
  unfold gates
  by_cases ha : a = o
  · rw [ite_eq_left ha, ite_eq_left (congrArg ρ ha)]
  · rw [ite_eq_right ha, ite_eq_right (ρ.injective.ne ha)]
    exact unitGate_congr _ _ rfl fun k _ => rfl

end FullRows.Leaves

namespace LocalSplitting

open FullRows

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {ι : Type} {R : Reg ι} {α β : Type}
  {E : ι → LocalPriceExtension p}

/-- **The arc leaves are matched with the reindexed common leaves**: if the two calculations have
the same good windows and on them the frozen unit of the arc row at each letter `a` is the frozen
unit of the common row at `ρ a`. With `ρ = listMatch` or `windowMatch` and the units from
`frozenUnit_split`, this is `T⁻_{a,i}(t*, e*, z) = T⁻_{b,ρ(i)}(z)` of Proof-InternalSpecialization
§1. -/
theorem matched_reindex {A : Leaves (p := p) R α} {C : Leaves (p := p) R β} (ρ : α ≃ β)
    (hg : A.good = C.good)
    (h : ∀ k (hk : A.good k) a, A.unit E k hk a = C.unit E k (hg ▸ hk) (ρ a)) :
    A.Matched (C.reindex ρ) E :=
  ⟨hg, fun k hk a => h k hk a⟩

end LocalSplitting

end SectionConjecture.LogBound
