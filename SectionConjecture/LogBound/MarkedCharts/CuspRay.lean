import SectionConjecture.LogBound.TateSeeds.Gate
import SectionConjecture.LogBound.LocalSplitting.TwoCentres

/-!
# Restricting the issued substitution to the cusp root

Trmark 190–218 and 397–425. At the starting argument all variables
except the moving cusp are zero. The corresponding subseries is the
same before and after substitution, also for a Laurent pole at the
cusp. In particular all functions on the horizontal base are constant.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds MarkedCharts MovingGates LocalSplitting
open scoped Classical

namespace MovingGates.Subst

variable {A J : Type} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    (s : Subst A J qbar) {k : A} (hk : k ∉ s.moved)
include hk

/-- Read an arbitrary signed exponent on one retained axis. -/
theorem coeff_kept (f : Puiseux A qbar) (n : ℤ) :
    (s.run f).coeff (Pi.single (s.ι k) n) = f.coeff (Pi.single k n) := by
  have hm (a : A) (ha : a ∈ s.moved) : (Pi.single k n : A → ℤ) a = 0 :=
    Pi.single_eq_of_ne (fun (e : a = k) => hk (e ▸ ha)) _
  have hs : s.rename (Pi.single k n) = Pi.single (s.ι k) n := by
    funext x
    by_cases hx : x = s.ι k
    · subst x
      rw [s.rename_ι hk, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hx, rename_apply]
      refine Finset.sum_eq_zero fun i hi => Pi.single_eq_of_ne (fun (e : i = k) => hx ?_) _
      exact e ▸ (Finset.mem_filter.mp hi).2.symm
  rw [run, HahnSeries.SummableFamily.coeff_hsum, finsum_eq_single _ (Pi.single k n)]
  · change (s.term f _).coeff _ = _
    rw [term, ite_eq_left (fun a h => (hm a h).ge), hs, prodU,
      Finset.prod_eq_one (fun a h => by rw [hm a h]; simp), mul_one, HahnSeries.coeff_single_same]
  · intro i hi
    change (s.term f i).coeff _ = 0
    by_contra h
    obtain ⟨h₀, h₁⟩ := s.mem_box (HahnSeries.mem_support _ _ |>.mpr h)
    refine hi (funext fun a => ?_)
    by_cases ha : a ∈ s.moved
    · have hsum : (∑ x ∈ s.new, (Pi.single (s.ι k) n : J → ℤ) x) = 0 :=
        Finset.sum_eq_zero fun x hx =>
          Pi.single_eq_of_ne (fun (e : x = s.ι k) => s.new_ι k hk (e ▸ hx)) _
      rw [hm a ha]
      exact le_antisymm ((h₁ a ha).2.trans_eq hsum) (h₁ a ha).1
    · rw [h₀ a ha]
      by_cases he : a = k
      · simp [he]
      · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne (fun e => he (s.ι_inj a k ha hk e))]

end MovingGates.Subst

namespace TateSeeds

variable {S : Bottom} (U : Coords S)

theorem fibre_coeff (f : Puiseux U.Var qbar) (a : Unit → ℤ) :
    ((fibre U).run f).coeff a = f.coeff (Pi.single none (a ())) := by
  have h : a = Pi.single ((fibre U).ι none) (a ()) := by funext x; cases x; simp [fibre]
  exact (congrArg (((fibre U).run f).coeff) h).trans
    ((fibre U).coeff_kept (k := none) (by simp) f (a ()))

/-- The whole horizontal algebra is fixed along this one-root ray. -/
theorem fibre_base (q : S.A →+* qbar) (x : S.A) :
    (fibre U).run (U.baseSeries q x) = HahnSeries.C (q x) := by
  apply HahnSeries.ext
  funext a
  by_cases h : a = 0
  · subst a
    rw [coeff_run_zero, baseSeries_coeff_zero, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  · rw [fibre_coeff, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h]
    by_contra ne
    have hy := (baseSeries_support U q x _ (HahnSeries.mem_support _ _ |>.mpr ne)).2
    apply h
    funext b
    cases b
    simpa using hy

variable {U} {J : Type} [Fintype J] [DecidableEq J]
    (s : Subst U.Var J qbar) (hk : none ∉ s.moved)
    {v : Option Nat.Primes} (ω : qbar →+* completedAt v) (w : J → completedAt v)
    (hw : ∀ j, j ≠ s.ι none → w j = 0) (hne : w (s.ι none) ≠ 0)

include hk hw hne in
/-- At the nonzero cusp start the actual wire and the one-root
series converge to the same value. -/
theorem fibre_at_start (f : Puiseux U.Var qbar) (ha : Absolute ω w (s.run f)) :
    let z : Unit → completedAt v := fun _ => w (s.ι none)
    Absolute ω z ((fibre U).run f) ∧
      eval ω z ((fibre U).run f) = eval ω w (s.run f) := by
  let ι : Unit ↪ J := ⟨fun _ => s.ι none, Function.injective_of_subsingleton _⟩
  let g := (fibre U).run f
  have he (i : J → ℤ) : term ω w (rename ι g) i = term ω w (s.run f) i := by
    by_cases hi : ∀ j, j ≠ s.ι none → i j = 0
    · let a : Unit → ℤ := fun _ => i (s.ι none)
      have h₀ : i = Pi.single (s.ι none) (a ()) := by
        funext j
        by_cases e : j = s.ι none
        · subst j; rw [Pi.single_eq_same]
        · rw [hi j e, Pi.single_eq_of_ne e]
      have h₁ : i = pad ι a := by
        funext j
        by_cases e : j = s.ι none
        · subst j; exact (pad_apply ι a ()).symm
        · rw [hi j e, pad_off ι a (fun ⟨_, h⟩ => e h.symm)]
      have hh : (rename ι g).coeff i = (s.run f).coeff i :=
        (congrArg (rename ι g).coeff h₁).trans ((coeff_rename ι g a).trans
          ((fibre_coeff U f a).trans
            ((s.coeff_kept hk f (a ())).symm.trans (congrArg (s.run f).coeff h₀.symm))))
      simp only [term, hh]
    · push Not at hi
      obtain ⟨j, hj, hn⟩ := hi
      have hm : mon w i = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [hw j hj, zero_zpow _ hn])
      simp only [term, hm, mul_zero]
  refine ⟨⟨fun _ _ _ h => (hne h).elim, ?_⟩, ?_⟩
  · have h : Summable (fun i => ‖term ω w (rename ι g) i‖) :=
      ha.summable.congr fun i => congrArg norm (he i).symm
    have t := h.comp_injective (pad_injective ι)
    exact t.congr fun i => congrArg norm (term_rename ι g ω w i)
  · rw [← show eval ω w (rename ι g) = eval ω (fun _ : Unit => w (s.ι none)) g from
      eval_rename ι g ω w]
    exact tsum_congr he

end TateSeeds
end SectionConjecture.LogBound
