import SectionConjecture.LogBound.SeedEstimates.TourAt
import SectionConjecture.LogBound.SeedEstimates.InteriorStops
import SectionConjecture.LogBound.SeedEstimates.ShiftedNote

/-!
# Read the selected horizontal state on a reserved marked walk

Trmark 164–182 and trcal 207–312. The positions and arithmetic samples
supply the vertical and horizontal readings. All affine bounds come
from the issued data and the same reserved reference walks.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open scoped Grid Alphabet UpperHalfPlane

namespace Wire.Letters

open Real Matrix Filter Topology

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} (u : Letters w) (wet : w.Wet)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {B : MarkedBlock P b.n} {Z : Type} {c : ShearRoutes B.gen Z}
    {y : P.Y} {x : Circle} {f : Z → ℂ}
    {o : ExcursionOrder (fun i => (c.line i).n) w.r.n} {τ : Equiv.Perm b.X}
    {Ddet : ℕ} {D₀ D r : ℝ}

/-- At each tip use a single translated sample. Each translation acts
on both the point and the corresponding row of the issued wire. -/
def AtTips (s : HyperbolicMarking P (P.base y)) (m : MarkedLine w.M s.p b)
    (τ : Equiv.Perm b.X) (o : ExcursionOrder (fun i => (c.line i).n) w.r.n) (x : Circle) :
    Prop :=
  ∀ i, ∃ z : ℍ, ∃ g : w.M.G, w.M.F.push g (m.β z) = lift wet x 1 (o.pos i).succ ∧
    (left b (u.main g))⁻¹ * u.row (o.pos i).succ * left b (u.main g) =
      (left b τ)⁻¹ * (flick b false i (B.gen.note (c.name i) (s.loft.mark z)))⁻¹ * left b τ

/-- Obtain the row identity at every landing on the reference walk
from the one sample on the corresponding sheet. -/
theorem AtTips.readings (s : HyperbolicMarking P (P.base y)) (m : MarkedLine w.M s.p b)
    (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B))
    (action : ∀ g, u.main g = τ⁻¹ * m.action g * τ)
    (h : u.AtTips wet s m τ o x) :
    u.TipReadings wet x s B m τ o.pos c.name := by
  intro i z lands
  obtain ⟨a, g, sample, hit⟩ := h i
  exact Reads.of_shifted_sample s B m u.main τ rep action i (c.name i) lands g sample hit

variable {J : Type} [Finite J] {T : J → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) b.n}
    {Z : J → Type} {c : ∀ j, ShearRoutes (B j).gen (Z j)}
    {k width H H₀ u₀ t₀ C M : ℝ} {L N n n₀ C₀ : ℕ}
    (E : ∀ j, ArchChart (B j)) (v : Spin → Smooth b.n) (τ : Spin → Equiv.Perm b.X)
    (initial : Spin → TopologicalSpace.Opens ℂ → ℂ → Prop)

/-- Only identities of the issued positions, lifts and rows are tested
at the selected angles. The determinant, separation, size, and frame
bound are common to the fixed finite family. -/
def OnReserved (V : ∀ j, Set (T j)) (Ddet : ℕ) (D₀ r : ℝ) : Prop :=
  ∀ x θ : Circle,
    let ψ := pair x θ
    ∃ (j : J) (y : (P j).Y) (f : Z j → ℂ)
      (o : ExcursionOrder (fun i => ((c j).line i).n) w.r.n)
      (s : HyperbolicMarking (P j) ((P j).base y)) (m : MarkedLine w.M s.p b),
      o.AtStops w.S (foot wet x) f y Ddet D₀ r ∧
      (∀ z : ℂ, z ∈ (P j).U ((P j).base y) ↔ ∀ h ∈ w.S.C.holes, z ≠ foot wet x h) ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last w.r.n →
        foot wet x (w.r.centre i) = o.coord ((P j).z y) ((P j).aux ((P j).base y)) f i) ∧
      (∀ i, i ∉ Set.range o.pos → u.row i.succ = 1) ∧
      m.base = foot wet x ∧
      m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon (B j)) ∧
      (∀ g, u.main g = (τ ψ)⁻¹ * m.action g * τ ψ) ∧
      u.AtTips wet s m (τ ψ) o x ∧ w.C = m.C ∧ m.β s.start = lift wet x θ 0 ∧
      (v ψ).B = (E j).B s.atMark ∧ (v ψ).F = (E j).F s.atMark ∧
      (P j).base y ∈ V j

/-- The auxiliary-column estimate needed on one fixed compact piece
for the specified finite list of names. -/
def Columns (K : ∀ j, Set (T j)) : Prop :=
  ∀ j, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝ˢ (K j), ∀ z ∈ (P j).landing, (P j).base z = t →
    ∀ i, FrameBound ((E j).B z) ((E j).F z) ((B j).gen.note ((c j).name i) z) M

/-- Take one bound over the finite family before choosing the wire
or the horizontal and vertical phases. Any smaller neighbourhood may
be used when taking the intersection with the grid test. -/
theorem reserve_columns (K : ∀ j, Set (T j)) (columns : Columns (c := c) E K) :
    ∃ (M : ℝ) (V : ∀ j, Set (T j)), 0 ≤ M ∧ (∀ j, V j ∈ 𝓝ˢ (K j)) ∧
      ∀ j z, z ∈ (P j).landing → (P j).base z ∈ V j →
        ∀ i, FrameBound ((E j).B z) ((E j).F z) ((B j).gen.note ((c j).name i) z) M := by
  choose M _ good using columns
  obtain ⟨L, le⟩ := (Set.finite_range M).bddAbove
  refine ⟨max 0 L, fun j => {t | ∀ z ∈ (P j).landing, (P j).base z = t →
    ∀ i, FrameBound ((E j).B z) ((E j).F z) ((B j).gen.note ((c j).name i) z) (M j)},
    le_max_left _ _, good, ?_⟩
  intro j z hz mem i
  obtain ⟨q, g, v, pol, vec, support, size⟩ := mem z hz rfl i
  exact ⟨q, g, v, pol, vec, support,
    fun k => (size k).trans ((le ⟨j, rfl⟩).trans (le_max_right _ _))⟩

omit [Finite J] in
/-- Apply the two bounds of the same issued cusp at every phase.
The horizontal trip and the vertical reference use the very same
lifts, including the two ends of the original wire. -/
theorem tour_of_reserved
    (issued : w.Issued k H H₀ u₀ t₀ C n n₀ C₀)
    (cut : 0 ≤ k ∧ 4 * exp (-(u₀ * k)) ≤ r)
    (charge : C ≤ D) (large : D₀ ≤ D) (jets : 1 ≤ w.C)
    (size : (C₀ : ℝ) ≤ D) (len : 2 * n₀ + 1 ≤ L)
    (first : u.row 0 = 1) (start : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (middle : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1)
    (punctured : ∀ j, (P j).Punctured) (plays : ∀ j, (E j).Plays N)
    (bound : radius b.I width M ≤ D)
    (V : ∀ j, Set (T j))
    (columns : ∀ j z, z ∈ (P j).landing → (P j).base z ∈ V j →
      ∀ i, FrameBound ((E j).B z) ((E j).F z) ((B j).gen.note ((c j).name i) z) M)
    (read : ∀ ψ j y, (P j).base y ∈ V j →
      (v ψ).B = (E j).B y → (v ψ).F = (E j).F y →
      initial ψ ((P j).U ((P j).base y)) ((P j).z y))
    (onWalk : u.OnReserved wet (c := c) E v τ V Ddet D₀ r) :
    u.TourAt wet k width D L Ddet N v τ initial := by
  have depth := (issued.cusp_clearance charge cut).1
  refine ⟨jets, (Nat.cast_le.mpr issued.jets).trans size,
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ issued.steps) 1).trans len, first,
    start, arc, middle, closed, M, bound, ?_⟩
  intro x θ
  obtain ⟨j, y, f, o, s, m, stops, holes, centres, skip, base, rep, action,
    tips, C, mark, hB, hF, mem⟩ := onWalk x θ
  let a : u.Excursion wet x Ddet :=
    { T := T j, P := P j, B := B j, Z := Z j, c := c j, f := f, y := y
      sings := stops.sings, cost := stops.det, r := r, margin := stops.margin
      depth := depth, origin := stops.origin, order := o, centres := centres
      skip := skip, s := s, m := m, base := base, τ := τ (pair x θ), rep := rep
      action := action, samples := AtTips.readings u wet s m rep action tips }
  have hb : (P j).base s.atMark = (P j).base y := s.loft.base _
  have init := read (pair x θ) j s.atMark (hb.symm ▸ mem) hB hF
  rw [hb] at init
  refine ⟨a, E j, ?_, punctured j, plays j, hB, hF, rfl, C, mark, ?_, ?_⟩
  · have atStart : lift wet x θ 0 (Jet.coord w.S.C w.M.F) = (P j).z s.atMark := by
      rw [← mark, m.coord, HyperbolicMarking.atMark, s.loft.coord]
    rw [atStart]
    exact init
  · exact stops.edges issued large charge cut holes start arc closed middle centres θ
  · intro z hz hz'
    exact columns j z hz (hz'.symm ▸ mem)

end Wire.Letters
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
