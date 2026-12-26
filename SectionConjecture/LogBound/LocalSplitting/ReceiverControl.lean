import SectionConjecture.LogBound.LocalSplitting.ReceiverGenerators
import SectionConjecture.LogBound.LocalSplitting.ReceiverSlope
import SectionConjecture.LogBound.LocalSplitting.ReceiverLift
import SectionConjecture.LogBound.LocalSplitting.CentredSeries

/-!
# A common radius on the chart ring

Include the requested functions among the generators. It suffices
to prove absolute convergence on this finite family of centred series
because substitution is a ring map on series with nonnegative support.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds HodgeBounds CompositeHeights
open MvPowerSeries MarkedCharts MovingGates Specialize Real OnChart
open scoped Classical

variable {Z R L : Type} [CommRing R] [Fintype Z] {f : R →+* MvPowerSeries Z qbar}

/-- Simultaneous choice of field and slope on a generating family
which also includes the requested functions. -/
structure Control (f : R →+* MvPowerSeries Z qbar) (a : L → R) where
  T : Type
  w : T → MvPowerSeries Z qbar
  zero : ∀ i, constantCoeff (w i) = 0
  generates : ∀ x, f x ∈ Algebra.adjoin qbar (Set.range w)
  includes : ∀ j, ∃ i, w i = f (a j) - C (constantCoeff (f (a j)))
  field : IntermediateField ℚ qbar
  finite : FiniteDimensional ℚ field
  slope : Airy qbar
  mem : ∀ i d, coeff d (w i) ∈ field
  bound : ∀ (v : Emb qbar) i d, v.abv (coeff d (w i)) ≤ exp (slope v * d.degree)

theorem OnChart.control {k I : Type} [CommRing k] [Algebra (MvPolynomial I k) R]
    [Algebra.Etale (MvPolynomial I k) R] (h : OnChart k I f) [Fintype L] (a : L → R) :
    Nonempty (Control f a) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := MvPolynomial I k) (A := R)
  let u : s ⊕ L → R := Sum.elim Subtype.val a
  have hu : Algebra.adjoin (MvPolynomial I k) (Set.range u) = ⊤ := by
    refine top_unique (hs ▸ Algebra.adjoin_le ?_)
    exact fun x hx => Algebra.subset_adjoin ⟨.inl ⟨x, hx⟩, rfl⟩
  obtain ⟨S, hS⟩ := h.system u hu
  let w := centred (tuple f u)
  obtain ⟨K, D, hK, hm, hb⟩ := system_bound hS (centred_zero _)
  refine ⟨⟨_, w, centred_zero _, fun x => ?_, fun j => ⟨.inr (.inr j), rfl⟩, K, hK, D, hm, hb⟩⟩
  have he : Algebra.adjoin qbar (Set.range (tuple f u)) ≤ Algebra.adjoin qbar (Set.range w) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    let A := Algebra.adjoin qbar (Set.range w)
    have hw : w i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
    have hc : C (constantCoeff (tuple f u i)) ∈ A := A.algebraMap_mem _
    exact (sub_add_cancel _ _ : w i + _ = tuple f u i) ▸ A.add_mem hw hc
  exact he (h.mem u hu x)

namespace Control

variable {a : L → R} (D : Control f a)

theorem in_field (i : D.T) (d : Z → ℤ) : (sew Z qbar (D.w i)).coeff d ∈ D.field := by
  by_cases h : 0 ≤ d
  · obtain ⟨m, rfl⟩ := (Sew.mem_range_extend d).mpr h
    rw [coeff_sew]
    exact D.mem _ _
  · rw [coeff_sew_of_not_nonneg _ h]
    exact D.field.zero_mem

theorem estimate (v : Emb qbar) (i : D.T) (d : Z → ℤ) :
    v.abv ((sew Z qbar (D.w i)).coeff d) ≤ exp (D.slope v * ∑ j, (d j : ℝ)) := by
  by_cases h : 0 ≤ d
  · obtain ⟨m, rfl⟩ := (Sew.mem_range_extend d).mpr h
    rw [coeff_sew]
    have hd : (m.degree : ℝ) = ∑ j, (Sew.extend Z m j : ℝ) := by
      rw [Finsupp.degree_eq_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl (fun j _ => (Int.cast_natCast _).symm)
    rw [← hd]
    exact D.bound _ _ _
  · rw [coeff_sew_of_not_nonneg _ h, map_zero]
    exact (exp_pos _).le

variable {J : Type} [Fintype J] (s : Subst Z J qbar)
  (v : Emb qbar) (z : J → completedAt v.base)

theorem absolute [DecidableEq Z] [DecidableEq J] (hu : ∀ j ∈ s.moved, Absolute v.cHom z (s.U j))
    (hr : ∀ j, majPt s v.cHom z j ≤ exp (-chartDepth Z (D.slope v) 0)) (x : R) :
    Absolute v.cHom z (s.run (sew Z qbar (f x))) := by
  let F := fun p : MvPowerSeries Z qbar => s.run (sew Z qbar p)
  have hp (p : MvPowerSeries Z qbar) : ∀ i ∈ (sew Z qbar p).support, 0 ≤ i := by
    intro i hi
    by_contra hn
    exact hi (coeff_sew_of_not_nonneg _ hn)
  refine Algebra.adjoin_induction (p := fun p _ => F p ∈ absoluteRing v.cHom z)
    ?_ ?_ ?_ ?_ (D.generates x)
  · rintro _ ⟨i, rfl⟩
    have hc := runConv_centred (C := D.slope v) le_rfl (hp (D.w i))
      ((coeff_zero_sew _).trans (D.zero i))
      (fun d _ => by rw [Emb.norm_cHom]; exact D.estimate v i d) hu hr
    exact (hc.1.value (fun d hd j _ => hp _ d hd j)).1
  · intro c
    change s.run (sew Z qbar (C c)) ∈ _
    rw [sew_C, Subst.run_C]
    exact absolute_C c
  · intro p q _ _ h₁ h₂
    unfold F
    rw [map_add, Subst.run_add]
    exact (absoluteRing v.cHom z).add_mem h₁ h₂
  · intro p q _ _ h₁ h₂
    unfold F
    rw [map_mul, Subst.run_mul s (fun d hd j _ => hp _ d hd j) (fun d hd j _ => hp _ d hd j)]
    exact (absoluteRing v.cHom z).mul_mem h₁ h₂

end Control
end SectionConjecture.LogBound.LocalSplitting.Receiver
