import SectionConjecture.LogBound.MovingGates.ChartChange

/-!
# Powered arguments for chart increments

Trperiod 982–1013. The common arguments are powers of the independent
increment roots. Each designated arc coordinate uses a truncation in the
same time root and its own additive error, with the centre subtracted.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open MarkedCharts
open CompositeHeights (Airy)

namespace Axes

open scoped Classical
open HahnSeries

variable {J : Type} [Fintype J] (d : Axes J) (E : IntermediateField ℚ qbar)

/-- An argument is a series over the specified field without constant term,
supported on the new coordinates. -/
structure Input (f : Puiseux J qbar) : Prop where
  supp : ∀ a ∈ f.support, 0 ≤ a ∧ a ≠ 0 ∧ ∀ x ∉ d.free, a x = 0
  field : f ∈ coeffIn E.toSubring

variable {d E}

theorem Input.add {f g : Puiseux J qbar} (hf : d.Input E f) (hg : d.Input E g) :
    d.Input E (f + g) where
  supp a ha := (support_add_subset _ _ ha).elim (hf.supp a) (hg.supp a)
  field := (coeffIn E.toSubring).add_mem hf.field hg.field

theorem Input.sum (s : Finset ℕ) (f : ℕ → Puiseux J qbar) (hf : ∀ i, d.Input E (f i)) :
    d.Input E (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i).add ih

private theorem input_monomial {b : J} (hb : b ∈ d.free) (m : ℕ)
    {u : qbar} (hu : u ∈ E) (hz : m = 0 → u = 0) :
    d.Input E (sew J qbar (MvPowerSeries.monomial (Finsupp.single b m) u)) := by
  rw [sew_monomial]
  refine ⟨fun a ha => ?_, single_mem_coeffIn _ hu⟩
  have eq := eq_of_mem_support_single ha
  subst a
  refine ⟨Sew.extend_nonneg _, fun h => ?_, fun x hx => ?_⟩
  · have h₀ := congrFun h b
    change ((Finsupp.single b m b : ℕ) : ℤ) = 0 at h₀
    simp only [Finsupp.single_eq_same, Nat.cast_eq_zero] at h₀
    simp [hz h₀] at ha
  · change ((Finsupp.single b m x : ℕ) : ℤ) = 0
    rw [Finsupp.single_eq_of_ne (show x ≠ b from fun h => hx (h.symm ▸ hb)), Nat.cast_zero]

variable (e : J → ℕ+)

/-- The ordinary variable in root coordinates. -/
def power (b : J) : Puiseux J qbar := sew J qbar (MvPowerSeries.X b ^ (e b : ℕ))

/-- A time polynomial and an additive error in root coordinates. -/
def corrected (t b : J) (n : ℕ) (c : ℕ → qbar) : Puiseux J qbar :=
  sew J qbar ((∑ m ∈ Finset.range (n + 1), MvPowerSeries.C (c m) *
    (MvPowerSeries.X t ^ (e t : ℕ)) ^ m) + MvPowerSeries.X b ^ (e b : ℕ))

theorem input_power {b : J} (hb : b ∈ d.free) : d.Input E (power e b) := by
  rw [power, MvPowerSeries.X_pow_eq]
  exact input_monomial hb _ E.one_mem (fun h => absurd h (e b).ne_zero)

theorem input_corrected {t b : J} (ht : t ∈ d.free) (hb : b ∈ d.free)
    (n : ℕ) {c : ℕ → qbar} (hm : ∀ i, c i ∈ E) (h₀ : c 0 = 0) :
    d.Input E (corrected e t b n c) := by
  rw [corrected, map_add, map_sum]
  refine Input.add (Input.sum _ _ fun i => ?_) (input_power e hb)
  rw [arc_term]
  exact input_monomial ht _ (hm i) fun h => by
    rw [(mul_eq_zero.mp h).resolve_left (e t).ne_zero, h₀]

variable {I : Type} [Fintype I] {S : Bottom} {W : Coords S}

/-- An ordinary tuple to put into the unrooted chart series. -/
structure Inputs (d : Axes J) (E : IntermediateField ℚ qbar) (I : Type) where
  val : I → Puiseux J qbar
  valid : ∀ i, d.Input E (val i)

namespace Inputs

variable (u : Inputs d E I) (f : Increments W I)

/-- Replace *all* the ordinary arguments of the chart increments. -/
def subst : Subst I J qbar where
  moved := Finset.univ
  ι _ := d.cusp
  ι_inj := by simp
  new := d.free
  new_ι := by simp
  U := u.val
  U_supp i _ := (u.valid i).supp

/-- The substitution on the full marking. -/
def plug : Subst W.Var J qbar := d.change f u.subst rfl (Finset.Subset.refl _)

theorem plug_U (j : W.Var) : (u.plug f).U j = u.subst.run (f.val j) := rfl

theorem plug_field (hf : ∀ j ∈ moved W, ∀ i, (f.val j).coeff i ∈ E) :
    ∀ j ∈ (u.plug f).moved, ∀ i, ((u.plug f).U j).coeff i ∈ E :=
  d.change_field f u.subst rfl (Finset.Subset.refl _) E hf
    (fun i _ => mem_coeffIn.mp (u.valid i).field)

theorem plug_numberField [FiniteDimensional ℚ E]
    (hf : ∀ j ∈ moved W, ∀ i, (f.val j).coeff i ∈ E) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧
      ∀ j ∈ (u.plug f).moved, ∀ i, ((u.plug f).U j).coeff i ∈ K :=
  ⟨E, inferInstance, u.plug_field f hf⟩

end Inputs

end Axes
end SectionConjecture.LogBound.MovingGates
