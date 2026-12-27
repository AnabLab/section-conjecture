import SectionConjecture.LogBound.LegendreBlock.Variation

/-!
# Integral changes between two sets of markings

The original period matrices recover the changes on overlaps.
In particular the integral changes are locally constant even on a
parameter space with no local connectivity assumption.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix Filter
open scoped Topology Kronecker

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {L : Coeff H n} (h : L.Good)

/-- Integral change from the first to the second mark. -/
def changeZ (x y : H.Mark) (e : H.loc x = H.loc y) : GL n ℤ :=
  (h.bettiIntegral x y e).choose

theorem changeQ (x y : H.Mark) (e : H.loc x = H.loc y) :
    GeneralLinearGroup.map (algebraMap ℤ ℚ) (changeZ h x y e) = L.shift x y e :=
  (h.bettiIntegral x y e).choose_spec

theorem changeC (x y : H.Mark) (e : H.loc x = H.loc y) :
    GeneralLinearGroup.map (algebraMap ℤ ℂ) (changeZ h x y e) = L.P y * (L.P x)⁻¹ := by
  rw [h.P_eq x y e, mul_inv_cancel_right, ← changeQ h]
  apply Units.ext
  ext i j
  change algebraMap ℤ ℂ _ = algebraMap ℚ ℂ (algebraMap ℤ ℚ _)
  simp

theorem injectiveQ :
    Function.Injective (GeneralLinearGroup.map (n := n) (algebraMap ℤ ℚ)) :=
  Units.map_injective (Matrix.map_injective (algebraMap ℤ ℚ).injective_int)

theorem change_same (x : H.Mark) : changeZ h x x rfl = 1 := by
  apply injectiveQ
  rw [changeQ, ArithmeticSystem.shift_rfl, map_one]

theorem change_trans (x y z : H.Mark) (e : H.loc x = H.loc y) (d : H.loc y = H.loc z) :
    changeZ h x z (e.trans d) = changeZ h y z d * changeZ h x y e := by
  apply injectiveQ
  rw [changeQ, map_mul, changeQ, changeQ, ArithmeticSystem.shift_trans]

theorem change_local {T : Type} [TopologicalSpace T] (u v : C(T, H.Mark))
    (s : Set T) (eq : ∀ x ∈ s, H.loc (u x) = H.loc (v x))
    (x : T) (hx : x ∈ s) :
    ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ s,
      changeZ h (u z) (v z) (eq z hz) = changeZ h (u x) (v x) (eq x hx) := by
  let M (z : s) := changeZ h (u z) (v z) (eq z z.property)
  have co (i j : n) : Continuous fun z : s => (M z).val i j := by
    apply Complex.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
    have f : Continuous fun z : s => L.P (v z) * (L.P (u z))⁻¹ :=
      (h.cont.comp (v.continuous.comp continuous_subtype_val)).mul
        (h.cont.comp (u.continuous.comp continuous_subtype_val)).inv
    change Continuous fun z : s =>
      (GeneralLinearGroup.map (algebraMap ℤ ℂ) (M z)).val i j
    simp only [M, changeC]
    exact (show Continuous (fun A : GL n ℂ => A.val i j) by fun_prop).comp f
  have all (i j : n) : ∀ᶠ z in 𝓝 (⟨x,hx⟩ : s), (M z).val i j = (M ⟨x,hx⟩).val i j :=
    (co i j).continuousAt.eventually (show ∀ᶠ w in 𝓝 ((M ⟨x,hx⟩).val i j),
      w = (M ⟨x,hx⟩).val i j by simp [nhds_discrete])
  suffices hs : ∀ᶠ z in 𝓝[s] x, ∀ hz : z ∈ s, M ⟨z,hz⟩ = M ⟨x,hx⟩ from
    (eventually_nhdsWithin_iff.mp hs).mono fun _ h hz => h hz hz
  apply (eventually_nhds_subtype_iff s ⟨x,hx⟩ _).mp
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (all i)] with z hz
  intro _
  exact Units.ext (Matrix.ext hz)

/-- The tensor of the two changes acts on a matrix by left and
inverse right multiplication. -/
theorem acting {R : Type} [CommRing R] (A B C : GL n R) :
    (glTens (A, glDual B)).val *ᵥ (fun i => C.val i.1 i.2) =
      fun i => (A * C * B⁻¹).val i.1 i.2 := by
  funext ⟨i,j⟩
  rw [glTens_val, glDual_val]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    transpose_apply, Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end
end SectionConjecture.LogBound.LegendreBlock
