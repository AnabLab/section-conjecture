import SectionConjecture.LogBound.Ranks.Slice
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Restriction of point jets to a smooth locus

Lemma 12.2 (`lem:equations`) uses at most h−1 local parameters.
We retain coefficients explicitly to fill the slots of `Slice.reduce`.
The hypothesis on the equations concerns the kernel of restriction
to the completed local ring modulo terms of total degree at least i.
-/

namespace SectionConjecture.LogBound.Ranks

open Module

noncomputable section

variable {r h i : ℕ}

/-- Pad the parameter list to h−1 entries, then enumerate the box. -/
def exponent (hr : r ≤ h - 1) (j : Fin (i ^ (h - 1))) : Fin r →₀ ℕ :=
  let e : (Fin (h-1) → Fin i) ≃ Fin (i ^ (h - 1)) :=
    Fintype.equivFinOfCardEq (by simp)
  Finsupp.equivFunOnFinite.symm (fun a => (e.symm j (Fin.castLE hr a)).val)

/-- Every monomial of total degree below i occurs among these slots.
Duplicates caused by the padding are harmless. -/
theorem exponent_covers (hr : r ≤ h - 1) (u : Fin r →₀ ℕ) (hu : u.degree < i) :
    ∃ j : Fin (i ^ (h - 1)), exponent hr j = u := by
  let e : (Fin (h-1) → Fin i) ≃ Fin (i ^ (h - 1)) :=
    Fintype.equivFinOfCardEq (by simp)
  let v : Fin r → Fin i := fun a => ⟨u a, (Finsupp.le_degree a u).trans_lt hu⟩
  let w := Function.extend (Fin.castLE hr) v (fun _ => (⟨0, (Nat.zero_le _).trans_lt hu⟩ : Fin i))
  refine ⟨e w, ?_⟩
  apply Finsupp.equivFunOnFinite.injective
  rw [exponent, Equiv.apply_symm_apply]
  funext a
  change (e.symm (e w) (Fin.castLE hr a)).val = u a
  rw [Equiv.symm_apply_apply, show w (Fin.castLE hr a) = v a from
    (Fin.castLE_injective hr).extend_apply v _ a]

/-- Slots of `Slice.reduce`, before restriction to the smooth locus. -/
def record (hr : r ≤ h - 1) (i : ℕ) :
    MvPowerSeries (Fin r) ℂ →ₗ[ℂ] (Fin (i ^ (h - 1)) → ℂ) :=
  LinearMap.pi fun j => (MvPolynomial.lcoeff ℂ (exponent hr j)).comp (MvPowerSeries.truncTotal i)

/-- Zero in all slots means zero as a truncated series. -/
theorem trunc_zero (hr : r ≤ h - 1) {f : MvPowerSeries (Fin r) ℂ}
    (hf : record hr i f = 0) : MvPowerSeries.truncTotal i f = 0 := by
  apply MvPolynomial.ext
  intro u
  rw [AddMonoidAlgebra.coeff_zero]
  by_cases hu : u.degree < i
  · obtain ⟨j, rfl⟩ := exponent_covers hr u hu
    exact congrFun hf j
  · exact MvPowerSeries.coeff_truncTotal_eq_zero f (not_lt.mp hu)

/-- Local data at one jet order of Lemmas 12.2 and 17.1. Representatives
for the restricted jets are chosen linearly. Only their truncations
matter. The last two fields describe substitution of the arc in the
joint jet space. -/
structure Smooth (h i : ℕ) where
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
  r : ℕ
  parameters : r ≤ h - 1
  restrict : point →ₗ[ℂ] MvPowerSeries (Fin r) ℂ
  equations : ∀ x : point, MvPowerSeries.truncTotal i (restrict x) = 0 → x.val ∈ eqs
  substitute : V →ₗ[ℂ] time
  fixed : ∀ x : time, substitute x = x

attribute [instance] Smooth.add Smooth.space Smooth.finite

namespace Smooth

variable (s : Smooth h i)

/-- Lemma 12.2 (`lem:equations`). Extend the coefficient map off
the point jets. Vanishing on the point jets is tested in the
completed local ring and hence accounted for by the equations. -/
theorem reduction :
    ∃ f : s.V →ₗ[ℂ] (Fin (i ^ (h - 1)) → ℂ), s.point ⊓ LinearMap.ker f ≤ s.eqs := by
  obtain ⟨f, hf⟩ := ((record s.parameters i).comp s.restrict).exists_extend
  refine ⟨f, ?_⟩
  intro v hv
  let x : s.point := ⟨v, hv.1⟩
  apply s.equations x
  apply trunc_zero s.parameters
  change ((record s.parameters i).comp s.restrict) x = 0
  rw [← hf]
  exact LinearMap.mem_ker.mp hv.2

/-- The space used for one order of the rank calculation in §17. -/
def slice : Slice h i where
  V := s.V
  point := s.point
  time := s.time
  eqs := s.eqs
  eqs_le := s.eqs_le
  one := s.one
  time_dim := s.time_dim
  reduce := s.reduction.choose
  vanishing := s.reduction.choose_spec
  arc := s.time.subtype.comp s.substitute
  retract _ hx := congrArg Subtype.val (s.fixed ⟨_, hx⟩)
  maps v _ := (s.substitute v).property

end Smooth
end
end SectionConjecture.LogBound.Ranks
