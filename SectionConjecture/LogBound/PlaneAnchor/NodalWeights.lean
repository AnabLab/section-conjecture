import SectionConjecture.LogBound.PlaneAnchor.NodalTurn
import SectionConjecture.LogBound.PlaneAnchor.WeightInMarking
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Weights of a nodal turn in the continued marking

Use the crossing rank from the integral return coefficients. After extending
scalars the image is the graph summand and the kernel consists of the vectors
with no waist coordinates (C2.13 of #2721, input II of #3672).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

/-- Transport of the three weight steps to the continued rational marking. -/
theorem LimitWeight.in_marking {n : Type} [Fintype n] [DecidableEq n]
    (A N : Matrix n n ℚ) (g : GL n ℚ) (h : g.val * A * g.inv = N) (i : ℤ) :
    (LimitWeight.weight (A.map (algebraMap ℚ ℂ)).mulVecLin i).map
        (g.val.map (algebraMap ℚ ℂ)).mulVecLin =
      LimitWeight.weight (N.map (algebraMap ℚ ℂ)).mulVecLin i := by
  exact LimitWeight.weight_in_marking A N g h i

/-- An injective list of coordinates cuts out as many independent equations
as its length, including when the list or the ambient space is empty. -/
private theorem coordinate_codimension {α β : Type} [Fintype α] [Fintype β]
    (P : Submodule ℂ (α → ℂ)) (f : β → α) (hf : Function.Injective f)
    (test : ∀ x, x ∈ P ↔ ∀ b, x (f b) = 0) :
    Fintype.card β + Module.finrank ℂ P = Fintype.card α := by
  let L := LinearMap.funLeft ℂ ℂ f
  have onto : Function.Surjective L := LinearMap.funLeft_surjective_of_injective ℂ ℂ f hf
  have ker : P = LinearMap.ker L := by
    ext x
    rw [test, LinearMap.mem_ker]
    exact ⟨fun h => funext h, fun h b => congrFun h b⟩
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, ← ker] at dim
  simpa only [Module.finrank_pi] using dim

/-- In the order waist, component, graph, the weights are two, one, zero.
The crossing block includes every signed return on the tree edge. -/
theorem Smoothing.logRows_weight {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (p : I → ℤ) (i : ℤ) :
    let w : I ⊕ J ⊕ I → ℤ := Sum.elim (fun _ => 2) (Sum.elim (fun _ => 1) (fun _ => 0))
    LimitWeight.weight ((Smoothing.logRows J p).map (algebraMap ℚ ℂ)).mulVecLin i =
      std (-w) (-i) := by
  intro w
  let N := ((Smoothing.logRows J p).map (algebraMap ℚ ℂ)).mulVecLin
  have rank : Module.finrank ℂ (LinearMap.range N) = Fintype.card I :=
    (Matrix.rank_map (Smoothing.logRows J p) (algebraMap ℚ ℂ)).trans
      (Smoothing.logRows_spec (J := J) p).2.1
  have bounds (z) : 0 ≤ w z ∧ w z ≤ 2 := by
    rcases z with a | b | a <;> simp only [w, Sum.elim_inl, Sum.elim_inr] <;> omega
  have mem (x : I ⊕ J ⊕ I → ℂ) :
      x ∈ std (-w) (-i) ↔ ∀ z, i < w z → x z = 0 := by
    simp [std]
  change LimitWeight.weight N i = _
  unfold LimitWeight.weight
  split_ifs with hneg hz hone
  · apply le_antisymm bot_le
    intro x hx
    exact Submodule.mem_bot.mpr (funext fun z => (mem x).mp hx z (hneg.trans_le (bounds z).1))
  · subst i
    let f : I ⊕ J → I ⊕ J ⊕ I := Sum.elim Sum.inl (fun b => .inr (.inl b))
    have hf : Function.Injective f := by
      rintro (a | b) (a' | b') <;> simp [f]
    have graph (x : I ⊕ J ⊕ I → ℂ) :
        x ∈ std (-w) (-(0 : ℤ)) ↔ ∀ z, x (f z) = 0 := by
      rw [mem]
      simp [w, f, Sum.forall]
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      apply (graph _).mpr
      rintro (a | b) <;> simp [N, f, Smoothing.logRows, mulVec, dotProduct]
    · have dim := coordinate_codimension _ f hf graph
      simp only [Fintype.card_sum] at dim
      rw [rank]
      omega
  · subst i
    have waist (x : I ⊕ J ⊕ I → ℂ) :
        x ∈ std (-w) (-1) ↔ ∀ a, x (.inl a) = 0 := by
      rw [mem]
      simp [w, Sum.forall]
    symm
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · intro x hx
      have zero := (waist x).mp hx
      rw [LinearMap.mem_ker]
      funext z
      rcases z with a | b | a <;>
        simp [N, Smoothing.logRows, mulVec, dotProduct, Fintype.sum_sum_type, zero]
    · have dim := coordinate_codimension _ (Sum.inl : I → I ⊕ J ⊕ I) Sum.inl_injective waist
      have total := N.finrank_range_add_finrank_ker
      rw [rank, Module.finrank_pi] at total
      exact Nat.add_left_cancel (dim.trans total.symm)
  · symm
    apply top_unique
    intro x _
    apply (mem x).mpr
    intro z hz'
    have := (bounds z).2
    omega

end SectionConjecture.LogBound.PlaneAnchor
