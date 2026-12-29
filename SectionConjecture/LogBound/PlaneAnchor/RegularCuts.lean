import Mathlib.Data.Nat.Find
import Mathlib.Topology.UnitInterval

/-!
# Subdivision with regular interior cuts

At a singular point of the arc the only available chart is the box of
that node. A shortest subordinate subdivision cannot cut there, since
its two adjacent pieces could then be read in the same box.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Set
open scoped unitInterval

variable {α : Type*}

private def SubdivisionLength (U : α → Set I) (n : ℕ) : Prop :=
  ∃ f : ℕ → I, f 0 = 0 ∧ f n = 1 ∧ Monotone f ∧
    ∀ k < n, ∃ i, Icc (f k) (f (k + 1)) ⊆ U i

private lemma delete_cut {U : α → Set I} {n r : ℕ} {f : ℕ → I}
    (h₀ : f 0 = 0) (h₁ : f n = 1) (hm : Monotone f)
    (hc : ∀ k < n, ∃ i, Icc (f k) (f (k + 1)) ⊆ U i)
    (hr : 0 < r) (hr' : r < n)
    (hunique : ∀ i j, f r ∈ U i → f r ∈ U j → i = j) :
    SubdivisionLength U (n - 1) := by
  let omitCut := fun k : ℕ => if k < r then k else k + 1
  have mono : Monotone omitCut := by
    intro a b h
    dsimp only [omitCut]
    split_ifs <;> omega
  have last : omitCut (n - 1) = n := by
    dsimp only [omitCut]
    split <;> omega
  refine ⟨f ∘ omitCut, ?_, ?_, hm.comp mono, ?_⟩
  · simpa only [Function.comp_apply, omitCut, ite_eq_left hr] using h₀
  · rw [Function.comp_apply, last, h₁]
  intro k hk
  dsimp only [Function.comp_apply, omitCut]
  by_cases hleft : k + 1 < r
  · rw [ite_eq_left (show k < r by omega), ite_eq_left hleft]
    exact hc k (by omega)
  by_cases hright : r ≤ k
  · rw [ite_eq_right (not_lt.mpr hright), ite_eq_right hleft]
    exact hc (k + 1) (by omega)
  rw [ite_eq_left (not_le.mp hright), ite_eq_right hleft]
  have mid : k + 1 = r := by omega
  obtain ⟨i, hi⟩ := hc k (by omega)
  obtain ⟨j, hj⟩ := hc (k + 1) (by omega)
  have eq : i = j := by
    apply hunique
    · rw [← mid]
      exact hi ⟨hm (Nat.le_succ k), le_rfl⟩
    · rw [← mid]
      exact hj ⟨le_rfl, hm (Nat.le_succ (k + 1))⟩
  subst j
  exact ⟨i, Subset.trans Icc_subset_Icc_union_Icc (union_subset hi hj)⟩

/-- For an open cover in which every nonregular point belongs to just
one chart, the interior cuts of a subordinate subdivision can all be
taken regular. No condition on the endpoints is needed. -/
theorem regular_subdivision (U : α → Set I) (regular : I → Prop)
    (hU : ∀ i, IsOpen (U i)) (cover : ∀ t, ∃ i, t ∈ U i)
    (hunique : ∀ t, ¬ regular t → ∀ i j, t ∈ U i → t ∈ U j → i = j) :
    ∃ n : ℕ, ∃ (cut : Fin (n + 1) → I) (chart : Fin n → α),
      cut 0 = 0 ∧ cut (Fin.last n) = 1 ∧ Monotone cut ∧
      (∀ j : Fin n, Icc (cut j.castSucc) (cut j.succ) ⊆ U (chart j)) ∧
      ∀ j : Fin (n + 1), 0 < j → j < Fin.last n → regular (cut j) := by
  classical
  obtain ⟨u, hu, mono, ⟨m, last⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hU
      (fun t _ => mem_iUnion.mpr (cover t))
  have ex : ∃ n, SubdivisionLength U n :=
    ⟨m, u, hu, last m le_rfl, mono, fun k _ => sub k⟩
  let n := Nat.find ex
  obtain ⟨f, h₀, h₁, hm, hc⟩ := Nat.find_spec ex
  choose chart hchart using fun j : Fin n => hc j.val j.isLt
  refine ⟨n, fun j => f j.val, chart, h₀, h₁, fun _ _ h => hm h, hchart, ?_⟩
  intro j hj hj'
  change 0 < j.val at hj
  change j.val < n at hj'
  by_contra h
  exact Nat.find_min ex (show n - 1 < n by omega)
    (delete_cut h₀ h₁ hm hc hj hj' (hunique (f j.val) h))

/-- Cover the complement of the labelled nodes by one exterior domain.
A box can meet another box, but on the given arc it need only retain
its own node. Thus the two sides of every interior cut have an ordinary
endpoint in common. -/
theorem cuts_near_nodes {X : Type*} [TopologicalSpace X] [T1Space X] [Finite α]
    {γ : I → X} (hγ : Continuous γ) (a : α → X) (inj : Function.Injective a)
    (O : α → Set X) (ho : ∀ i, IsOpen (O i)) (ha : ∀ i, a i ∈ O i) :
    ∃ n : ℕ, ∃ cut : Fin (n + 1) → I,
      cut 0 = 0 ∧ cut (Fin.last n) = 1 ∧ Monotone cut ∧
      (∀ j : Fin n, (∀ t ∈ Icc (cut j.castSucc) (cut j.succ), γ t ∉ range a) ∨
        ∃ i, ∀ t ∈ Icc (cut j.castSucc) (cut j.succ), γ t ∈ O i ∧
          ∀ k, a k = γ t → k = i) ∧
      ∀ j : Fin (n + 1), 0 < j → j < Fin.last n → γ (cut j) ∉ range a := by
  let U : Option α → Set I
    | none => γ ⁻¹' (range a)ᶜ
    | some i => γ ⁻¹' (O i \ (a '' {k | k ≠ i}))
  have op : ∀ i, IsOpen (U i) := by
    rintro (_ | i)
    · exact (finite_range a).isClosed.isOpen_compl.preimage hγ
    · exact ((ho i).sdiff ((toFinite _).image a).isClosed).preimage hγ
  have node {t : I} {i : α} (e : a i = γ t) (j : Option α) (h : t ∈ U j) :
      j = some i := by
    cases j with
    | none => exact ((show γ t ∉ range a from h) ⟨i, e⟩).elim
    | some k =>
      have h' : γ t ∉ a '' {l | l ≠ k} := h.2
      by_contra ne
      exact h' ⟨i, fun eq => ne (congrArg some eq.symm), e⟩
  have cover (t : I) : ∃ i, t ∈ U i := by
    by_cases h : γ t ∈ range a
    · obtain ⟨i, e⟩ := h
      refine ⟨some i, e ▸ ha i, ?_⟩
      rintro ⟨k, hk, he⟩
      exact hk (inj (he.trans e.symm))
    · exact ⟨none, h⟩
  obtain ⟨n, cut, chart, h₀, h₁, mono, pieces, reg⟩ :=
    regular_subdivision U (fun t => γ t ∉ range a) op cover (by
      intro t h i j hi hj
      obtain ⟨k, e⟩ := not_not.mp h
      exact (node e i hi).trans (node e j hj).symm)
  refine ⟨n, cut, h₀, h₁, mono, ?_, reg⟩
  intro j
  have sub := pieces j
  generalize chart j = k at sub
  cases k with
  | none => exact Or.inl (fun _ ht => sub ht)
  | some i =>
    refine Or.inr ⟨i, fun t ht => ⟨(sub ht).1, fun k e => ?_⟩⟩
    exact (Option.some.inj (node e (some i) (sub ht))).symm

end SectionConjecture.LogBound.PlaneAnchor.Arc
