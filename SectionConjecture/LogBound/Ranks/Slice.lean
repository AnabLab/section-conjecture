import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# One jet order of Lemmas 12.2 and 17.1

Identify the point and parameter jet spaces with their images in
the joint space, after removing the invertible common multiplier.
All spaces are at one order i. The map to parameter jets can have a
different kernel at different arc centres. Only its dimension bound
is used in the rank calculation.
-/

namespace SectionConjecture.LogBound.Ranks

open Module

noncomputable section

/-- Input spaces of Lemma 17.1 (`lem:table`). `point` and `time`
represent Jᵢ(x) and Jᵢ(t), and `eqs` is the span of the jets of I.
Restricting an equation modulo a smooth locus of dimension ≤ h−1
gives the map `reduce`, using one slot for each exponent box entry.
Extending by zero on a complement is allowed. -/
structure Slice (h i : ℕ) where
  V : Type
  [add : AddCommGroup V]
  [space : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  point : Submodule ℂ V
  time : Submodule ℂ V
  eqs : Submodule ℂ V
  eqs_le : eqs ≤ point
  one : finrank ℂ (point ⊓ time : Submodule ℂ V) = 1
  time_dim : finrank ℂ time = i
  reduce : V →ₗ[ℂ] (Fin (i ^ (h - 1)) → ℂ)
  vanishing : point ⊓ LinearMap.ker reduce ≤ eqs
  arc : V →ₗ[ℂ] V
  retract : ∀ v ∈ time, arc v = v
  maps : ∀ v ∈ point, arc v ∈ time

attribute [instance] Slice.add Slice.space Slice.finite

namespace Slice

variable {h i : ℕ} (s : Slice h i)

def x := finrank ℂ s.point

def c := finrank ℂ s.eqs

def both := s.point ⊔ s.time

def vanish := s.both ⊓ LinearMap.ker s.arc

/-- Lemma 12.2 (`lem:equations`), the jet deficit. Apply
rank-nullity to the restriction of `reduce` to the point jets.
The kernel inside `point` lies in `eqs` and the codomain is the
box of size i^(h−1). -/
theorem deficit : s.x ≤ s.c + i ^ (h - 1) := by
  unfold x c
  rw [← s.reduce.finrank_map_add_finrank_inf_ker s.point, add_comm]
  refine Nat.add_le_add (Submodule.finrank_mono s.vanishing) ?_
  simpa only [finrank_pi, Fintype.card_fin] using (s.point.map s.reduce).finrank_le

/-- Lemma 17.1 (`lem:table`), CX. The intersection of the two
summands consists precisely of the constants. -/
theorem both_dim : finrank ℂ s.both + 1 = s.x + i := by
  have h := s.point.finrank_sup_add_finrank_inf_eq s.time
  rw [s.one, s.time_dim] at h
  exact h

/-- Lemma 17.1 (`lem:table`), G. The space of effects vanishing on
the arc has codimension i in Jᵢ(x) + Jᵢ(t) since restriction to the
second summand is the identity. Use `both_dim` and rank-nullity. -/
theorem vanish_dim : finrank ℂ s.vanish + 1 = s.x := by
  have him : s.both.map s.arc = s.time := by
    refine le_antisymm ?_ fun v hv => ⟨v, Submodule.mem_sup_right hv, s.retract v hv⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, s.retract t ht]
    exact s.time.add_mem (s.maps x hx) ht
  have h := s.arc.finrank_map_add_finrank_inf_ker s.both
  rw [him, s.time_dim] at h
  have hb := s.both_dim
  rw [← h, add_assoc, add_comm s.x i] at hb
  exact Nat.add_left_cancel hb

end Slice

end
end SectionConjecture.LogBound.Ranks
