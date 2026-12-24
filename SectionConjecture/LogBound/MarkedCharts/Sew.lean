import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Basic
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Power series in several variables as Puiseux series, and lines

For the mixed estimate (20.1) (`trmark.tex` l.222–256), a marking in the
étale coordinates `u`, the movement `σ` and a root `z^{1/e}` is built from a
power series and then restricted to the lines `u = q + (1, ξ) t` through the
centre. This file provides:
* `sew`: power series in finitely many variables as Puiseux series (all
  exponents nonnegative), following the (module-private) `sew` of
  openai/math's `PuiseuxBounds/FormalBranches.lean`, written there for `Bool`;
* `rest ξ`: the substitution `u_0 ↦ t`, `u_{j+1} ↦ ξ_j t`, `z ↦ z` from series
  in `Option (Fin (g+1))` (`none` is `z`) to series in `Bool` (`true` is `t`,
  `false` is `z`, as in openai/math's `PuiseuxBounds.pair`);
* `coeff_rest`: the coefficient of `t^k z^l` is `Σ_{|I| = k} a_{I,l} ξ^{I′}`.
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison MvPowerSeries

namespace Sew

variable (J : Type*) [Finite J]

/-- Exponents of a power series as exponents of a Puiseux series. -/
def extend : (J →₀ ℕ) →+ (J → ℤ) where
  toFun i j := i j
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

variable {J}

omit [Finite J] in
theorem extend_injective : Function.Injective (extend J) := fun _ _ h =>
  Finsupp.ext fun b => Int.ofNat_inj.mp (congrFun h b)

omit [Finite J] in
theorem extend_le_iff (i j : J →₀ ℕ) : extend J i ≤ extend J j ↔ i ≤ j :=
  forall_congr' fun _ => Int.ofNat_le

theorem mem_range_extend (i : J → ℤ) : i ∈ Set.range (extend J) ↔ 0 ≤ i :=
  ⟨by rintro ⟨j, rfl⟩ s; exact Int.natCast_nonneg _, fun h =>
    ⟨Finsupp.equivFunOnFinite.symm (fun j => (i j).toNat),
      funext fun j => Int.toNat_of_nonneg (h j)⟩⟩

end Sew

open Sew

variable (J : Type*) [Finite J] (K : Type*) [Field K]

/-- Power series in finitely many variables as Puiseux series. -/
def sew : MvPowerSeries J K →+* Puiseux J K :=
  (HahnSeries.embDomainRingHom (extend J) extend_injective extend_le_iff).comp
    HahnSeries.toMvPowerSeries.symm.toRingHom

variable {J K}

theorem coeff_sew (f : MvPowerSeries J K) (i : J →₀ ℕ) :
    (sew J K f).coeff (extend J i) = coeff i f :=
  (HahnSeries.embDomain_mk_coeff extend_injective extend_le_iff).trans
    HahnSeries.coeff_toMvPowerSeries_symm

theorem coeff_sew_of_not_nonneg (f : MvPowerSeries J K) {i : J → ℤ} (h : ¬ 0 ≤ i) :
    (sew J K f).coeff i = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  exact mt (mem_range_extend i).mp h

theorem sew_injective : Function.Injective (sew J K) := fun f g e => by
  ext i
  rw [← coeff_sew, ← coeff_sew, e]

/-- A Puiseux series with nonnegative exponents comes from a power series. -/
theorem exists_sew (g : Puiseux J K) (h : ∀ i ∈ g.support, 0 ≤ i) : ∃ f, sew J K f = g := by
  refine ⟨(fun j => g.coeff (extend J j) : MvPowerSeries J K), HahnSeries.ext (funext fun i => ?_)⟩
  by_cases k : 0 ≤ i
  · obtain ⟨j, rfl⟩ := (mem_range_extend i).mpr k
    exact coeff_sew _ _
  · exact (coeff_sew_of_not_nonneg _ k).trans (not_not.mp (mt (h _) k)).symm

/-! ### Restriction to the lines -/

variable {g : ℕ}

/-- The weights of the substitution: `1` on `z` and `u_0`, `ξ_j` on `u_{j+1}`. -/
def lineWeight (ξ : Fin g → K) : Option (Fin (g + 1)) → K
  | none => 1
  | some i => Fin.cases 1 ξ i

/-- The substitution `u_0 ↦ t`, `u_{j+1} ↦ ξ_j t`, `z ↦ z` (`true` is `t`,
`false` is `z`). -/
def rest (ξ : Fin g → K) : MvPowerSeries (Option (Fin (g + 1))) K →+* MvPowerSeries Bool K :=
  (rename (R := K) Option.isSome).toRingHom.comp (rescale (lineWeight ξ))

/-- The coefficients of the restriction to a line: the coefficient of
`t^k z^l` is the sum of `ξ^{I′} a_{I,l}` over the exponents `I` of total
degree `k` in `u` (here grouped as the exponents `m` lying over `n`). -/
theorem coeff_rest (ξ : Fin g → K) (f : MvPowerSeries (Option (Fin (g + 1))) K)
    (n : Bool →₀ ℕ) :
    coeff n (rest ξ f) =
      (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain Option.isSome) n).toFinset.sum
        fun m => (m.prod fun s e => lineWeight ξ s ^ e) * coeff m f := by
  rw [rest, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coeff_rename]
  exact Finset.sum_congr rfl fun m _ => coeff_rescale _ _ _

end

end SectionConjecture.LogBound.MarkedCharts
