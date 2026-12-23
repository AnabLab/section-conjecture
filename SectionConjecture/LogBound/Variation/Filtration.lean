import SectionConjecture.LogBound.Variation.Speed

/-!
# Field estimates in every occurring Hodge frame

[A, Theorem G.12, lines 13471–13490], erratum A-1, step 1.
Use the pinned estimates for integral polarized pure variations
only. The relative homology at the cusp is a separate limit.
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

local instance : Vec.Variations := Vec.Variations.holds

variable [∀ i, (B.arena i).FlagInterpolation] [∀ i, (B.arena i).Fold]
  {n : Type} [Fintype n] [DecidableEq n] {w : ℤ}
  {d : ℕ} {k : α} {R : ℝ}

/-- Actual adjacent Hodge indices of a pure variation form an
antidiagonal edge. Missing indices impose no condition. -/
theorem rated (P : PairGauge) (a : AtIndex N W k R) (hd : Fintype.card n ≤ d)
    {Q : Pairing n} {F : ℂ → Filtration n}
    (hw : ∀ (z : ℍ) i, Occurs (F z) i → Grid.In N (i, w - i)) :
    Rated P (line W k w) Q F ((d : ℝ) ^ 2 * R) (energy P N W k) := by
  refine ⟨mul_nonneg (sq_nonneg _) a.nonneg, energy_nonneg ..,
    fun z i hi => a.Maxwell ⟨_, hw z i hi⟩, ?_, ?_⟩
  · intro z i hi hj
    apply energy_le P W k
    refine ⟨hw z i hi, hw z (i + 1) hj, ?_⟩
    ext <;> simp
    ring
  · intro z q g hq
    apply product a hd (fun i => (q i, w - q i))
    exact fun i => hw z (q i) ((Variations.occurs hq _).mpr ⟨i, rfl⟩)

/-- A single change of Lipschitz allowance works for the
whole field and every finite digit band. -/
theorem weaken {A : Arena} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [MeasurableSpace S] {p : ℍ → S} {g : ConformalMetric S} {ρ : deck p → Matrix n n ℤ}
    {y : ℍ → ComplexState A t n} {b e : ℝ}
    (h : Bill g ρ y b e) (le : b ≤ R) : Bill g ρ y R e :=
  ⟨h.house, h.equivariant, h.L0.trans le, h.lipschitz.weaken (Real.toNNReal_mono le), h.energy,
    fun J => ⟨(h.finite J).1.weaken (Real.toNNReal_mono le), (h.finite J).2⟩⟩

variable [∀ i, (B.arena i).Spry]

/-- The estimate applies to every bounded-rank polarized pure
period family in the grid, with the same constants. It also
identifies the field in each adapted orthonormal frame. -/
theorem budget (a : AtIndex N W k R) {C L : ℝ} (law : Vec.Estimates C d)
    (hP : Vec.Matches P) (hl : C * ((d : ℝ) ^ 2 * R) ≤ L) :
    FieldBudget N W d k L (C * energy P N W k) := by
  intro n _ _ hn S _ _ _ _ _ p g hp hg ρ Q F hF w hw
  have h := rated P a (Q := Q) hn hw
  refine ⟨weaken (law hP hn hp hg hF h) hl, fun z q M hq => ?_⟩
  exact Variations.assignment.choice (hF.positive z z.im_pos) (h.node z) hq

end
end SectionConjecture.LogBound.Variation
