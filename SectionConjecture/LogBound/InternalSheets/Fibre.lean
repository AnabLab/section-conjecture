import SectionConjecture.LogBound.InternalSheets.Reindex
import SectionConjecture.LogBound.TraceRows.Grid

/-!
# Local branches through every point of a finite marked fibre

Lemma 22.4(a), trmean 239–323 and Proof-InternalTrace. Use the
space of all lifts with their joint markings and window labels.
It suffices to continue each marked point separately through a
neighbourhood. Shrinking once makes the continuations disjoint,
and constant degree then shows that they exhaust the fibre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open Filter Topology Trace TraceRows
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored Stack Pivot
open scoped Classical

variable {Y Z : Type} {n : ℕ}

/-- A list at one base point, counting every marked point exactly once. -/
def ListsFibre (π : Y → Z) (b : Z) (l : Fin n → Y) : Prop :=
  ∃ e : Fin n ≃ {y // π y = b}, ∀ i, (e i).val = l i

namespace ListsFibre

variable {π : Y → Z} {b : Z} {l l' : Fin n → Y}

/-- A list with no repetitions exhausts a fibre of the given degree. -/
theorem of_injective (h : Nonempty (Fin n ≃ {y // π y = b})) (hl : ∀ i, π (l i) = b)
    (hi : Function.Injective l) : ListsFibre π b l := by
  obtain ⟨e⟩ := h
  let f : Fin n → Fin n := fun i => e.symm ⟨l i, hl i⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact hi (congrArg Subtype.val (e.symm.injective hij))
  refine ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)).trans e, fun i => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨l i, hl i⟩)

/-- The permutation is taken on the whole list, even when two
different markings give identical matrices. -/
theorem match_list (hl : ListsFibre π b l) (hl' : ListsFibre π b l') :
    ∃ e : Equiv.Perm (Fin n), ∀ i, l i = l' (e i) := by
  obtain ⟨e, he⟩ := hl
  obtain ⟨e', he'⟩ := hl'
  refine ⟨e.trans e'.symm, fun i => ?_⟩
  rw [← he, ← he', Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Separate all of the continuations on a single neighbourhood.
Continuity is used only at the centre. -/
theorem disjoint_near {E : Type} [TopologicalSpace E] [TopologicalSpace Y] [T2Space Y]
    {x : E} {s : Fin n → E → Y} (hl : ListsFibre π b l)
    (hs : ∀ i, s i x = l i) (hc : ∀ i, ContinuousAt (s i) x) :
    ∀ᶠ z in 𝓝 x, Function.Injective (fun i => s i z) := by
  obtain ⟨e, he⟩ := hl
  have h : ∀ i j, ∀ᶠ z in 𝓝 x, s i z = s j z → i = j := by
    intro i j
    by_cases hij : i = j
    · exact .of_forall fun _ _ => hij
    have hne : s i x ≠ s j x := by
      rw [hs, hs, ← he, ← he]
      exact fun h => hij (e.injective (Subtype.ext h))
    filter_upwards [((hc i).ne_iff_eventually_ne (hc j)).mp hne] with z hz heq
    exact (hz heq).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with z hz
  exact fun i j => hz i j

end ListsFibre

variable {α X : Type} [Fintype X] [DecidableEq X] {B : Bank X} {t : ℝ} {A C : Branch α}
  {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}

/-- Restrict the entrywise holomorphy and the two floor identities. -/
theorem Regular.restrict {W : Space g → Window B t A C} {V U : Set (Space g)}
    (h : Regular W V) (hs : U ⊆ V) : Regular W U where
  gates l i j := (h.gates l i j).mono hs
  proj b i j := (h.proj b i j).mono hs
  floor x hx y hy := h.floor x (hs hx) y (hs hy)

/-- Data at the individual marked points. The index space includes
the marking itself, so a branch uses the same lift wherever that
moving point is repeated in the two operands. -/
structure Cover (Y : Type) [TopologicalSpace Y] (n : ℕ) (Λ : Trace.Basis g) (S : Set (Space g))
    (B : Bank X) (t : ℝ) (A C : Branch α) where
  π : Y → UnitAddTorus (Fin (2 * g))
  W : Y → Window B t A C
  openSet : IsOpen S
  degree : ∀ x ∈ S, Nonempty (Fin n ≃ {q // π q = project Λ x})
  through : ∀ x ∈ S, ∀ q, π q = project Λ x →
    ∃ V ∈ 𝓝 x, ∃ s : Space g → Y, s x = q ∧ ContinuousAt s x ∧
      (∀ z ∈ V, π (s z) = project Λ z) ∧ Regular (W ∘ s) V

namespace Cover

variable [TopologicalSpace Y] [T2Space Y] (F : Cover Y n Λ S B t A C)

/-- Simultaneous local trivialization. The neighbourhood works for
every lift, every frame at it and every window. -/
theorem trivialize (x : S) : ∃ V ∈ 𝓝 x.val, V ⊆ S ∧ ∃ s : Fin n → Space g → Y,
    (∀ i, Regular (F.W ∘ s i) V) ∧
    ∀ z ∈ V, ListsFibre F.π (project Λ z) (fun i => s i z) := by
  obtain ⟨e⟩ := F.degree x x.property
  choose U hU s hs hc hπ hr using fun i => F.through x x.property (e i) (e i).property
  have hl : ListsFibre F.π (project Λ x) (fun i => (e i).val) := ⟨e, fun _ => rfl⟩
  have hV : ∀ᶠ z in 𝓝 x.val, z ∈ S ∧ (∀ i, z ∈ U i) ∧
      Function.Injective (fun i => s i z) :=
    (show ∀ᶠ z in 𝓝 x.val, z ∈ S from F.openSet.mem_nhds x.property).and
      ((eventually_all.mpr fun i => show ∀ᶠ z in 𝓝 x.val, z ∈ U i from hU i).and
        (hl.disjoint_near hs hc))
  refine ⟨_, hV, fun z hz => hz.1, s, fun i => (hr i).restrict fun z hz => hz.2.1 i,
    fun z hz => ListsFibre.of_injective (F.degree z hz.1) (fun i => ?_) hz.2.2⟩
  exact hπ i z (hz.2.1 i)


/-- Period translations preserve the actual base point. -/
theorem project_period (Λ : Trace.Basis g) (x : Space g) (m : Fin (2 * g) → ℤ) :
    project Λ (x + period Λ m) = project Λ x := by
  ext1 j
  have h : (((m j : ℝ)) : AddCircle (1 : ℝ)) = 0 :=
    by rw [AddCircle.coe_eq_zero_iff]; exact ⟨m j, by simp⟩
  simp only [project, map_add, period, Λ.symm_apply_apply, Pi.add_apply, AddCircle.coe_add,
    h, add_zero]

/-- The same list of sheets gives holomorphic charts, with the
period law, and reads any enumeration of the fibre at a point. -/
theorem charts : ∃ T : Charts B t A C (Fin n) Λ S,
    ∀ a z, z ∈ T.V a → ∀ l, ListsFibre F.π (project Λ z) l →
      ∃ e : Equiv.Perm (Fin n), ∀ i, F.W (l i) = T.W a (e i) z := by
  choose V hV hs s hr he using F.trivialize
  have hmatch (a : S) (z : Space g) (hz : z ∈ V a) (l : Fin n → Y)
      (hl : ListsFibre F.π (project Λ z) l) :
      ∃ e : Equiv.Perm (Fin n), ∀ i, F.W (l i) = F.W (s a (e i) z) := by
    obtain ⟨e, h⟩ := hl.match_list (he a z hz)
    exact ⟨e, fun i => congrArg F.W (h i)⟩
  refine ⟨⟨V, hV, hs, fun a i => F.W ∘ s a i, hr, ?_⟩, hmatch⟩
  intro a b z m hz hy
  obtain ⟨e, h⟩ := hmatch b _ hy (fun i => s a i z) (by
    rw [project_period]
    exact he a z hz)
  refine ⟨e, fun i => ?_⟩
  simp only [Function.comp_apply, h i]
  exact ⟨rfl, rfl, rfl⟩

end Cover
end
end SectionConjecture.LogBound.InternalSheets
