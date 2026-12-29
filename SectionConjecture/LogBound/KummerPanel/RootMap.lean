import SectionConjecture.LogBound.KummerPanel.ChangeRoot
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-!
# A comparison varying over the full root cover

Work over the product of the first zero fibre and the Kummer cover.
Specialization along any joint point gives both marks on a common
Laurent point of the original frame cover, with relative parameter β X u.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open PowerSeries LaurentSeries
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

variable {A B F S : Type} [CommRing A] [CommRing B] [CommRing F] [Algebra B F]
  [CommRing S] (D : Tab A) (f : B →+* D.L) (E : Tab A) (g : B →+* E.L)

/-- The precise relation on two specializations above a chosen root. -/
def Related (x : A →+* S) (Q : EtRoot A) (β : S)
    (s : Fibre D f F →+* S) (t : Fibre E g F →+* S) : Prop :=
  ∃ (l : F →+* S⸨X⸩) (p : D.R →+* S⟦X⟧) (u : S⟦X⟧),
    constantCoeff u = 1 ∧ u ^ Q.n * denominator (x Q.t) Q.n = 1 ∧
    (∀ a, p (algebraMap A _ a) = C (x a)) ∧ p D.w = C β * X * u ∧
    Specializes D f p s l ∧ Specializes E g (E.jet x 1) t l

variable {D f E g} {Q : EtRoot A}

theorem Related.map {x : A →+* S} {β : S}
    {s : Fibre D f F →+* S} {t : Fibre E g F →+* S}
    (h : Related D f E g x Q β s t) {T : Type} [CommRing T] (σ : S →+* T) :
    Related D f E g (σ.comp x) Q (σ β) (σ.comp s) (σ.comp t) := by
  obtain ⟨l, p, u, hu, he, ha, hw, hs, ht⟩ := h
  let j := (algebraMap T⟦X⟧ T⸨X⸩).comp (PowerSeries.map σ)
  have hv : IsUnit (j X) := by
    rw [RingHom.comp_apply, map_X]
    exact IsLocalization.Away.algebraMap_isUnit X
  let τ : S⸨X⸩ →+* T⸨X⸩ := IsLocalization.Away.lift X hv
  have hτ (a : S⟦X⟧) : τ (algebraMap S⟦X⟧ S⸨X⸩ a) = j a :=
    IsLocalization.Away.lift_eq X hv _
  have hj : (PowerSeries.map σ).comp (E.jet x 1) = E.jet (σ.comp x) 1 := by
    apply E.extR <;> simp
  refine ⟨τ.comp l, (PowerSeries.map σ).comp p, PowerSeries.map σ u, ?_, ?_, ?_, ?_,
    hs.map D f σ τ hτ, hj ▸ ht.map E g σ τ hτ⟩
  · rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hu, map_one]
  · simpa [denominator] using congrArg (PowerSeries.map σ) he
  · intro a
    simp [ha]
  · simp [hw]

variable [Algebra ℚ A] [Algebra.Smooth ℚ A] [Module.Finite B F]

/-- The comparison map exists over the whole root cover. -/
theorem Pulls.rootMap {c : A} (h : Pulls D f E g c Q.t Q.n) (hh : D.Healed f F) :
    ∃ φ : Fibre E g F →ₐ[A] Q.Alg ⊗[A] Fibre D f F,
      Related D f E g (algebraMap A _) Q
        (includeLeft (S := A) (R := A) Q.root)
        includeRight.toRingHom φ.toRingHom := by
  have : Algebra.Etale A (Fibre D f F) := Fibre.etale D f F hh
  let S := Q.Alg ⊗[A] Fibre D f F
  have : Algebra.Etale A S := .comp _ Q.Alg _
  have : Algebra.Smooth ℚ S := Algebra.Smooth.comp ℚ A S
  have : IsReduced S := isReduced_of_smooth ℚ S
  let β : S := includeLeft (S := A) (R := A) Q.root
  have hβ : β ^ Q.n = algebraMap A S Q.t := by
    rw [show β = includeLeft (S := A) (R := A) Q.root from rfl, ← map_pow, Q.root_pow]
    exact AlgHom.commutes _ _
  have hb : IsUnit β := (isUnit_pow_iff Q.ne).mp (by rw [hβ]; exact Q.t_unit.map _)
  exact h.compare hh Q.ne (by simpa using Q.n_unit.map (algebraMap A S)) β hb hβ includeRight

end SectionConjecture.LogBound.KummerPanel
