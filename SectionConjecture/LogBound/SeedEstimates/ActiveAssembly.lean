import SectionConjecture.LogBound.SeedEstimates.PairReading
import SectionConjecture.LogBound.SeedEstimates.ChartUnit
import SectionConjecture.LogBound.SeedEstimates.ChartDual
import SectionConjecture.LogBound.SeedEstimates.ChartTensor

/-!
# Active flags in the ordinary assembly

For #2721 and #3672, trperiod 1148–1155. Use the chart of each
actual input. The marked period acts before passing to the dual.
The frame bound on a neighbourhood ensures that its inverse exists.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagInterpolation
open scoped LaurentSeries Kronecker

universe z v

variable [Tangent.Current]

section
variable {R P : Type} [CommRing R] {s t : Input R P} {φ : P → R →+* ℂ}
    {windows : Set P → Prop} {F : P → ℂ → ModuleFlag ℂ s.n} {G : P → ℂ → ModuleFlag ℂ t.n}

/-- On the smaller of the two discs both the reading and the inverse are valid. -/
theorem Input.Presents.dual (h : s.Presents φ windows F) :
    s.dual.Presents φ windows (fun p z => dualF (F p z)) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨l, deg, dual⟩ := a.dual_exists
  refine ⟨l, fun W hw => ?_⟩
  obtain ⟨U, ρ, hρ, hb, read⟩ := ha W hw
  have bound := dual φ W U hb
  obtain ⟨_, r, _, hr, _, hu⟩ := hb
  refine ⟨_, min ρ r, lt_min hρ hr, bound, ?_⟩
  intro p hp z hz hsmall
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hsmall
  have u : IsUnit (U p z) :=
    (isUnit_submatrix_equiv a.order a.order).mp (hu p hp z h₂).2.1
  have unit := (s.shot p).P.isUnit.mul u
  have e := dual_framed unit.unit a.deg
  rw [glDual_val, GeneralLinearGroup.coe_inv, unit.unit_spec, Matrix.mul_inv_rev,
    transpose_mul] at e
  have hd : l.deg = -a.deg := funext deg
  rw [hd]
  change framed (((s.shot p).P⁻¹).valᵀ * ((U p z)⁻¹)ᵀ) (-a.deg) = dualF (F p z)
  rw [GeneralLinearGroup.coe_inv]
  exact e.symm.trans (congrArg dualF (read p hp z hz h₁))

/-- Tensor both active flags in their given order on a common disc. -/
theorem Input.Presents.tensor (h : s.Presents φ windows F) (g : t.Presents φ windows G) :
    (s.tensor t).Presents φ windows (fun p z => (F p z).tensor (G p z)) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  obtain ⟨l, deg, tens⟩ := a.tensor_exists b
  refine ⟨l, fun W hw => ?_⟩
  obtain ⟨U, ρ, hρ, hU, ru⟩ := ha W hw
  obtain ⟨V, σ, hσ, hV, rv⟩ := hb W hw
  refine ⟨_, min ρ σ, lt_min hρ hσ, tens φ W U V hU hV, ?_⟩
  intro p hp z hz hsmall
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hsmall
  have hd : l.deg = fun i : s.n.α × t.n.α => a.deg i.1 + b.deg i.2 :=
    funext fun ⟨i,j⟩ => deg i j
  rw [hd]
  change _ = (F p z).tensor (G p z)
  rw [← ru p hp z hz h₁, ← rv p hp z hz h₂]
  change framed (((s.shot p).P.val ⊗ₖ (t.shot p).P.val) * (U p z ⊗ₖ V p z)) _ =
    (framed ((s.shot p).P.val * U p z) a.deg).tensor
      (framed ((t.shot p).P.val * V p z) b.deg)
  rw [← mul_kronecker_mul, tensor_frame]

end

namespace Ordinary

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}
    {windows : Set (EmbeddingReturn E.1) → Prop}

/-- The selected chart realizes the walk of each actual ordered request. -/
theorem Requests.Assembly.presents [HodgeMetric.Rules]
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}
    {a : q.Emission} (f : Requests.Assembly q a)
    (compact : ∀ V, windows V → ∃ U : Set E.1.Mark, IsCompact U ∧ ∀ p ∈ V, p.y ∈ U) :
    s.Presents (Plan.evaluations E.1) windows f.walk := by
  induction f with
  | pair x =>
    apply x.presents_compact _ compact
    intro S hS
    obtain ⟨k, m, good, _⟩ := x.good_window hS
    exact ⟨k, m, good⟩
  | unit =>
    obtain ⟨l, deg, bound⟩ := unit_chart E
    refine ⟨l, fun W _ => ⟨_, 1, one_pos, bound W, ?_⟩⟩
    intro p _ z _ _
    have hd : l.deg = fun _ => 0 := funext deg
    rw [hd]
    change framed ((1 : Matrix (unitInput E).n (unitInput E).n ℂ) * 1) _ = ModuleFlag.jump 0
    rw [one_mul]
    exact (jump_framed 0).symm
  | dual _ ih => exact ih.dual
  | tensor _ _ ih jh => exact ih.tensor jh

open OrdinaryTree

/-- The comparison needed at each occurrence by the displaced calculation.
All the chart choices precede the compact set of terminal marks. -/
theorem Requests.walk_charts [HodgeMetric.Rules]
    {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s) :
    ∃ l : p.Charts, ∀ W : Set E.1.Mark, IsCompact W →
      ∃ (u : p.Curves) (ρ : ℝ), 0 < ρ ∧ p.covered l u {y | y.y ∈ W} ∧
        ∀ x (y : EmbeddingReturn E.1), y.y ∈ W → ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
          p.fuelRead l u x y z =
            ⟨(p.tree.input x).2.n, (Requests.at_code.{z,v} p h x).2.walk y z⟩ := by
  let win := fun V : Set (EmbeddingReturn E.1) =>
    ∃ W : Set E.1.Mark, IsCompact W ∧ ∀ y ∈ V, y.y ∈ W
  obtain ⟨l, hl⟩ := p.charts_of_occurrences win
    (fun x => (Requests.at_code.{z,v} p h x).2.walk)
    (fun x => (Requests.at_code.{z,v} p h x).2.presents fun _ hV => hV)
  exact ⟨l, fun W hc => hl {y | y.y ∈ W} ⟨W, hc, fun _ hy => hy⟩⟩

end Ordinary
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
