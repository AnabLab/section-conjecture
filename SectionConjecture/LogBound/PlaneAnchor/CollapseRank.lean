import SectionConjecture.LogBound.PlaneAnchor.ProjectiveFiltration

/-!
# The holomorphic columns of a collapsed plane curve
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitWeight

open Module OAI.NumberTheory.Transcendence.Groups

variable {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]

/-- A weight-zero graph and a weight-one normalization. Count the latter's
holomorphic half without splitting the mixed Hodge structure. -/
theorem graph_finrank (X : MHS c) (wb : X.W (-1) = ⊥) (wt : X.W 1 = ⊤)
    (ft : X.F 0 = ⊤) :
    2 * finrank ℂ (X.F 1) + finrank ℂ (X.W 0) = Fintype.card c := by
  have d₀ := X.opposed.disjoint 0 1 0 rfl
  have d₁ := X.opposed.disjoint 0 0 1 rfl
  have dis := X.opposed.disjoint 1 1 1 rfl
  have spa := X.opposed.spanning 1 1 1 rfl
  simp only [zero_sub, sub_self, wb, wt, ft, map_top, bot_sup_eq, top_inf_eq, inf_top_eq,
    le_bot_iff] at d₀ d₁ dis spa
  rw [inf_right_comm, inf_idem] at d₀
  rw [← inf_assoc, inf_idem] at d₁
  have meet : (X.W 0 ⊔ X.F 1) ⊓ (X.W 0 ⊔ conjSub (X.F 1)) = X.W 0 :=
    le_antisymm dis (le_inf le_sup_left le_sup_left)
  have join : (X.W 0 ⊔ X.F 1) ⊔ (X.W 0 ⊔ conjSub (X.F 1)) = ⊤ :=
    top_le_iff.mp (spa.trans (sup_le_sup_left le_sup_right _))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (X.W 0 ⊔ X.F 1) (X.W 0 ⊔ conjSub (X.F 1))
  have h₀ := Submodule.finrank_sup_add_finrank_inf_eq (X.W 0) (X.F 1)
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (X.W 0) (conjSub (X.F 1))
  rw [join, meet, finrank_top, finrank_fintype_fun_eq_card] at h
  rw [d₀, finrank_bot] at h₀
  rw [d₁, finrank_bot,
    OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.dim_conj] at h₁
  omega

/-- If the regular half of the measured frame covers the waist quotient
and contains the holomorphic image, it induces precisely the given filtration
step on the kernel of the logarithm. -/
theorem collapse_rank (X : MHS c) (wb : X.W (-1) = ⊥) (wt : X.W 1 = ⊤)
    (ft : X.F 0 = ⊤)
    (A : Module.End ℂ (n → ℂ)) (B : (c → ℂ) →ₗ[ℂ] (n → ℂ))
    (inj : Function.Injective B) (im : LinearMap.range B = LinearMap.ker A)
    (graph : (X.W 0).map B = LinearMap.range A)
    (U : Submodule ℂ (n → ℂ)) (half : 2 * finrank ℂ U = Fintype.card n)
    (cover : LinearMap.ker A ⊔ U = ⊤) (hol : (X.F 1).map B ≤ U) :
    (X.F 1).map B = LinearMap.ker A ⊓ U := by
  have g := graph_finrank X wb wt ft
  have rn := LinearMap.finrank_range_add_finrank_ker A
  have hB := LinearMap.finrank_range_of_inj inj
  have hW := (Submodule.equivMapOfInjective B inj (X.W 0)).finrank_eq
  have hP := (Submodule.equivMapOfInjective B inj (X.F 1)).finrank_eq
  have hc := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A) U
  rw [im, finrank_fintype_fun_eq_card] at hB
  rw [graph] at hW
  rw [cover, finrank_top, finrank_fintype_fun_eq_card] at hc
  rw [finrank_fintype_fun_eq_card] at rn
  refine Submodule.eq_of_le_of_finrank_eq (le_inf ?_ hol) (by omega)
  rw [← im]
  exact LinearMap.map_le_range

end SectionConjecture.LogBound.PlaneAnchor.LimitWeight
