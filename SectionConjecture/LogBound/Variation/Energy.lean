import SectionConjecture.LogBound.Variation.Inputs

/-!
# Uniform energy on a fixed Hodge grid

[A, Theorem G.12, lines 13471–13490] and erratum A-1,
step 1. A finite sum suffices for every pure variation
whose Hodge indices belong to this grid.
-/

namespace SectionConjecture.LogBound.Variation

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec Schanuel Schanuel.MovingFlags Schanuel.CAT LimitStates
open SurfaceMetric MumfordTate.Spec MumfordTate.H.VHS
open Filter Topology
open scoped UpperHalfPlane

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {P : PairGauge}
  {K : LogScale B.U} {N : ℕ} {W : Square B t} {T : Filter α}

/-- The nodes whose Maxwell and speed estimates are used. -/
abbrev Node (N : ℕ) := {i : ℤ × ℤ // Grid.In N i}

omit [Digit] in
/-- Each of the two integer coordinates lies in a finite interval. -/
theorem node_finite (N : ℕ) : Finite (Node N) := by
  let h := Set.finite_Icc (-(N : ℤ)) (N : ℤ)
  exact (h.prod h).to_subtype

attribute [local instance] node_finite

/-- All the ordered steps along the antidiagonals. -/
abbrev Step (N : ℕ) := {p : Node N × Node N // Grid.Diag N p.1 p.2}

local instance (N : ℕ) : Fintype (Step N) := Fintype.ofFinite _

/-- One common energy coefficient for the entire grid.
Absolute values avoid any sign convention on the gauge H. -/
def energy (P : PairGauge) (N : ℕ) (W : Square B t) (k : α) : ℝ :=
  ∑ p : Step N, |P.H (W.raw p.val.1 k) (W.raw p.val.2 k)|

/-- No dependence on the rank or on the variation in this bound. -/
theorem energy_nonneg (P : PairGauge) (N : ℕ) (W : Square B t) (k : α) :
    0 ≤ energy P N W k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Every relevant adjacent pair occurs in the finite sum. -/
theorem energy_le (P : PairGauge) (W : Square B t) (k : α)
    {i j : ℤ × ℤ} (h : Grid.Diag N i j) :
    P.H (W.raw i k) (W.raw j k) ≤ energy P N W k := by
  let p : Step N := ⟨(⟨i, h.1⟩, ⟨j, h.2.1⟩), h⟩
  exact (le_abs_self _).trans <| Finset.single_le_sum
    (f := fun x : Step N => |P.H (W.raw x.val.1 k) (W.raw x.val.2 k)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ p)

/-- Sum the finitely many small quantities on the original
ultrafilter. The pointwise Maxwell or speed filter may differ. -/
theorem energy_small (h : LineBudget P K N W T) :
    Tendsto (fun k => energy P N W k / (Real.log (K.height k) / K.height k))
      B.U (𝓝 0) := by
  let f := fun (p : Step N) k => |P.H (W.raw p.val.1 k) (W.raw p.val.2 k)| /
    (Real.log (K.height k) / K.height k)
  have ht (p : Step N) : Tendsto (f p) B.U (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := tendsto_zero_iff_norm_tendsto_zero.mp (h.low _ _ p.property)
    refine hh.congr fun k => ?_
    simp only [f, norm_mul, norm_div, Real.norm_eq_abs, abs_abs, div_div_eq_mul_div]
    ring
  simp only [energy, Finset.sum_div]
  simpa using tendsto_finsetSum (Finset.univ : Finset (Step N)) fun p _ => ht p

end
end SectionConjecture.LogBound.Variation
