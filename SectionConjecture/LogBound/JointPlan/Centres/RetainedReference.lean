import SectionConjecture.LogBound.Equations.JetDimension
import SectionConjecture.LogBound.JointPlan.Centres.Lift

/-!
# A reference lift before sampling

Trrank 8–40, 235–268 and Lemma 17.1. At each retained index all
representatives use the same ordinary jets and formal arc. The two
period markings can depend on the representative. In the arc marking
the holomorphic generators have zero constant at the torsion splitting.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence.Groups Filter
open Equations.Jet Module

/-- D3 and D7. One actual representative supplies the reference chart,
ranks and omitted step for almost every index and every lift there.
Only the indices in the given large set need have charts. -/
theorem exists_retained_reference :
  ∀ {S : MarkedWires.Shape} {h R : ℕ} {e : Even h} (d : ℕ)
    (L : Ultrafilter ℕ) (ok : ℕ → Prop) (_ : ∀ᶠ i in L.toFilter, ok i)
    (Γ : ℕ → Type) (_ : ∀ i, ok i → Nonempty (Γ i))
    (v : ℕ → Place) (g : ∀ i, ok i → Γ i → LiftGeometry S e R (v i))
    (m : ℕ)
    (_ : ∀ i hi x, Nat.card (g i hi x).chart.pointVariables.α = m)
    (_ : ∀ i hi x y, (g i hi x).chart = (g i hi y).chart)
    (_ : ∀ i hi x (j : Fin h), j.val < h / 2 →
      MvPolynomial.constantCoeff (((g i hi x).marking true).coord (MvPolynomial.X j)) = 0),
  ∃ i hi x, let ref := g i hi x
    ref.omitted d = 0 ∧
    ∀ᶠ k in L.toFilter, ∀ hk y, ref.chart.SameRanks (g k hk y).chart ∧
      (g k hk y).omitted d = ref.omitted d := by
  intro S h R e d L ok hok Γ hΓ v g m hm hchart hzero
  let dim (j : Fin R) := finrank ℂ (Ambient.Space ℂ (Fin m) (j.val + 1))
  let Table := ∀ j : Fin R, Fin (dim j + 1) × Fin (j.val + 1)
  let fits (t : Table) (i : ℕ) := ∀ hi x (j : Fin R),
    finrank ℂ ((g i hi x).chart.eqSpace j) = (t j).1.val ∧
    finrank ℂ (LinearMap.range ((g i hi x).chart.subst j)) = (t j).2.val
  have point (i) (hi : ok i) (x : Γ i) (j : Fin R) :
      finrank ℂ (Ambient.Space ℂ (g i hi x).chart.pointVariables.α (j.val + 1)) = dim j :=
    Ambient.finrank_eq_fin _ (hm i hi x) _
  have supply : ∀ᶠ i in L.toFilter, ∃ t : Table, fits t i := by
    filter_upwards [hok] with i hi
    obtain ⟨x⟩ := hΓ i hi
    let a := (g i hi x).chart
    have eqBound (j : Fin R) : finrank ℂ (a.eqSpace j) ≤ dim j := by
      have := Ambient.finite a.pointVariables.α (j.val + 1)
      exact (a.eqSpace j).finrank_le.trans (point i hi x j).le
    have arcBound (j : Fin R) : finrank ℂ (LinearMap.range (a.subst j)) ≤ j.val := by
      simpa using (LinearMap.range (a.subst j)).finrank_le
    refine ⟨fun j => (⟨_, Nat.lt_succ_of_le (eqBound j)⟩,
      ⟨_, Nat.lt_succ_of_le (arcBound j)⟩), ?_⟩
    intro hi' y j
    rw [hchart i hi' y x]
    exact ⟨rfl, rfl⟩
  obtain ⟨t, ht⟩ := Ultrafilter.eventually_exists_iff.mp supply
  obtain ⟨i, hi, hit⟩ := (hok.and ht).exists
  obtain ⟨x⟩ := hΓ i hi
  have omitted (k) (hk : ok k) (y : Γ k) : (g k hk y).omitted d = 0 :=
    ((g k hk y).marking true).omittedIndex_eq_zero_of_zero_constant d (hzero k hk y)
  refine ⟨i, hi, x, omitted i hi x, ?_⟩
  filter_upwards [ht] with k hkt hk y
  exact ⟨⟨fun j => (point i hi x j).trans (point k hk y j).symm,
    fun j => (hit hi x j).1.trans (hkt hk y j).1.symm,
    fun j => (hit hi x j).2.trans (hkt hk y j).2.symm⟩,
    (omitted k hk y).trans (omitted i hi x).symm⟩

end SectionConjecture.LogBound.JointPlan.Centres
