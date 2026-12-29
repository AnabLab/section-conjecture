import SectionConjecture.LogBound.TateSeeds.TateClearance
import SectionConjecture.LogBound.TateSeeds.TateTour

/-!
# Two readings of the issued scalar stops

Trcal 114–124 and 194–232. The analytic trip on the grid starts at
the actual restricted marking. The annular comparison uses the
auxiliary point one unit from the puncture. Both use the same row,
page actions and restricted arithmetic markings.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open BoundaryCosts.Physical ShearCalibration
open scoped Grid Alphabet UpperHalfPlane Classical

variable {b : TensorBand} {w : CuspRoute Unit}
    {σ : qbar →+* ℂ} {Q : Pool} {S : Bool → ℝ}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
    {B : MarkedBlock P b.n} {E : ArchChart B} {N : ℕ}
    {k : ℝ} {a : ThermalData k} {temp : Therm} {W : GridW a temp} {D ε M : ℝ}
    {L h : ℕ}

/-- The registration before the phase is known. The same action
and the same row occur on the left and right pages of every copy. -/
structure Rows (b : TensorBand) (w : CuspRoute Unit) where
  main : w.M.G →* Equiv.Perm b.X
  row : Fin (w.r.n + 1) → Token b
  ρ : ∀ l i, w.M.G →* Equiv.Perm (b.area l i)
  pages : ∀ l i g, ρ l i g = pageBoth l (left b (main g)) i
  pos : b.n ↪ Fin w.r.n
  first : row 0 = 1
  last : row (Fin.last w.r.n) = 1
  inside : ∀ i, (pos i).succ ≠ Fin.last w.r.n
  skip : ∀ j : Fin w.r.n, j ∉ Set.range pos → row j.succ = 1

variable (r : Rows b w)
    (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))

abbrev Rows.shear (l : ℕ → ℕ) (i : ℕ) (j : Fin (w.r.n + 1)) :=
  pageBoth l (r.row j) i

/-- The column data on the fixed reference crossing. The interiors
are read only at phase one. -/
structure Reference (d : ℕ) where
  A : Matrix b.n b.n ℤ
  τ : Equiv.Perm b.X
  det : A.det ≠ 0
  bound : ℕ
  size : A.det.natAbs ≤ bound
  rows : Reduces b.n bound d
  U : TopologicalSpace.Opens ℂ
  p : ℍ → U
  m : MarkedLine w.M p b
  base : m.base = σ.comp w.M.q
  y : Fin (w.r.n + 1) → ℍ
  back : y (Fin.last w.r.n) = y 0
  start : (p (y 0)).val = σ (w.M.q w.S.c) + 1
  short : ∀ j : Fin w.r.n,
    Jump p (y j.castSucc) (y j.succ) ∨ Jump p (y j.succ) (y j.castSucc)
  coords : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → σ (w.M.q (w.r.centre j)) = (p (y j)).val
  read : ∀ i, Reads m r.main τ (y (r.pos i).succ) (markedAt wet 1 (r.pos i).succ)
    (r.row (r.pos i).succ) i (A.col i)

/-- The measured line through one issued endpoint. The intervening
lifts are constrained by their coordinates and the letters. They
need not carry the arithmetic marking of every intervening point. -/
structure Visit (E : ArchChart B) (s : HyperbolicMarking P t)
    (τ : Equiv.Perm b.X) (θ : Circle) where
  m : MarkedLine w.M s.p b
  rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B)
  action : ∀ g, r.main g = τ⁻¹ * m.action g * τ
  count : w.C = m.C
  initial : m.β s.start = markedAt wet θ 0
  y : Fin (w.r.n + 1) → ℍ
  coords : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → σ (w.M.q (w.r.centre j)) = (s.p (y j)).val
  name : b.n → B.gen.Name
  lands : ∀ i, s.loft.mark (y (r.pos i).succ) ∈ P.landing
  read : ∀ i, Reads m r.main τ (y (r.pos i).succ) (markedAt wet 1 (r.pos i).succ)
    (r.row (r.pos i).succ) i (B.gen.note (name i) (s.loft.mark (y (r.pos i).succ)))

variable {r wet} {τ : Equiv.Perm b.X} {s : HyperbolicMarking P t}

/-- The measured scalar trip.
Trcal 114–124 and 194–232. Put the lift at the prescribed start at both ends and retain
the given interior lifts. Use the vanishing of the interior arcs
to read the issued letters at this phase. Transfer the clearance
to the very same points using the coordinate identity on the
marked line, and apply `closed_trip`. This gives the input of
`ArchSlice.shifted_traversals` with no assumption about a common
analytic lift through all the frames. -/
theorem Visit.shifted {θ : Circle} (v : Visit r wet E s τ θ)
    (st : w.Stops) (cl : Cleared wet k D)
    (punctured : P.Punctured) (plays : E.Plays N)
    (cost : PairingBounds b (E.B s.atMark) W D ε h)
    (holes : w.S.C.holes.card ≤ h)
    (jets : 1 ≤ w.C) (size : (w.C : ℝ) ≤ D)
    (length : 2*w.r.n+1 ≤ L)
    (frames : ∀ x ∈ P.landing, P.base x = t →
      ∀ i, FrameBound (E.B x) (E.F x) (B.gen.note (v.name i) x) M)
    (large : radius b.I temp.width M ≤ D) :
    Nonempty (w.Shifted (b := b) (markedAt wet θ) r.ρ r.shear τ W
      (E.B s.atMark) (E.F s.atMark) D ε L) := by
  let y : Fin (w.r.n + 1) → ℍ := fun j =>
    if j = 0 ∨ j = Fin.last w.r.n then s.start else v.y j
  have ends : y 0 = s.start := ite_eq_left (Or.inl rfl)
  have back : y (Fin.last w.r.n) = s.start := ite_eq_left (Or.inr rfl)
  have same (i : b.n) : y (r.pos i).succ = v.y (r.pos i).succ :=
    ite_eq_right (not_or.mpr ⟨Fin.succ_ne_zero _, r.inside i⟩)
  have base : v.m.base = w.centre wet := by
    rw [← v.m.fixed s.start, v.initial]
    exact cl.first θ 0
  have point (j : Fin (w.r.n + 1)) :
      markedAt wet θ j (Jet.coord w.S.C w.M.F) = (s.p (y j)).val := by
    by_cases h : j = 0
    · rw [h, ends, ← v.initial, v.m.coord]
    by_cases h' : j = Fin.last w.r.n
    · rw [h', back, cl.closed θ, ← v.initial, v.m.coord]
    rw [cl.coord θ j h h', cl.base, show y j = v.y j from ite_eq_right (not_or.mpr ⟨h,h'⟩)]
    exact v.coords j h h'
  have holesAt : ∀ z : ℂ, z ∈ P.U t ↔ ∀ i ∈ w.S.C.holes, z ≠ w.centre wet i := by
    rw [← base]
    exact v.m.holes
  refine closed_trip r.main r.row r.ρ r.pages (markedAt wet θ) τ s v.m
    punctured plays cost holes v.rep v.action v.count jets size length y ends back
    v.initial (cl.closed θ) (fun j => (cl.first θ j).trans (cl.first θ 0).symm)
    point ?_ r.pos v.name r.first r.skip ?_ ?_ frames large
  · intro j
    rw [← point, ← point]
    exact cl.edges _ holesAt θ j
  · intro i
    rw [same]
    exact v.lands i
  · intro i
    rw [same, cl.fixed θ _ (st.mid _ (Fin.succ_ne_zero _) (r.inside i))]
    exact v.read i

/-- The two readings at the issued pitch. The threshold is uniform
in the orders, lifts, phases and the arithmetic pages. The program
uses the first conclusion in `ScalarBills.seated_scalar` and the
second in `ArchSlice.shifted_traversals`. -/
theorem calibrated_stops {δ R C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∀ᶠ k : ℝ in atTop, ∀ D ≥ max C R,
    ∀ {b : TensorBand} {w : CuspRoute Unit} {σ : qbar →+* ℂ},
    w.Stops → w.Separated σ δ R →
    ∀ {Q : Pool}, Q.e = w.M.e → ∀ {S : Bool → ℝ}, S false = C * k →
    ∀ (r : Rows b w) (wet : ∀ (θ : Circle) j f,
      Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f)),
    (∀ {d}, Reference r wet d → Nonempty (w.Rim Q S σ r.ρ r.shear d)) ∧
    ∀ {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
      {B : MarkedBlock P b.n} {E : ArchChart B} {N : ℕ}
      {a : ThermalData k} {temp : Therm} {W : GridW a temp} {ε M : ℝ} {L h : ℕ}
      {τ : Equiv.Perm b.X} {s : HyperbolicMarking P t} {θ : Circle}
      (v : Visit r wet E s τ θ),
      P.Punctured → E.Plays N → PairingBounds b (E.B s.atMark) W D ε h →
      w.S.C.holes.card ≤ h → 1 ≤ w.C → (w.C : ℝ) ≤ D → 2*w.r.n+1 ≤ L →
      (∀ x ∈ P.landing, P.base x = t →
        ∀ i, FrameBound (E.B x) (E.F x) (B.gen.note (v.name i) x) M) →
      radius b.I temp.width M ≤ D →
      Nonempty (w.Shifted (b := b) (markedAt wet θ) r.ρ r.shear τ W
        (E.B s.atMark) (E.F s.atMark) D ε L) := by
  filter_upwards [uniform_clearance (R := R) hδ hC] with k hk
  intro D hD b w σ st sep Q order S pitch r wet
  have cl := hk D hD w σ st sep Q order S pitch wet
  constructor
  · intro d t
    exact w.rim_of_stops wet (fun θ j => ⟨cl.first θ j, cl.fixed θ j⟩)
      (fun θ => w.first_radius st.start st.arc Q order S σ θ (wet θ))
      st.mid st.loop cl.small cl.clear cl.apart r.main r.row r.ρ r.pages
      t.A t.τ t.det t.size t.rows t.m (t.base.trans cl.base.symm) t.y r.pos st.long
      t.back (by rw [cl.base]; exact t.start) t.short
      (by rw [cl.base]; exact t.coords) r.first r.last r.inside r.skip t.read
  · intro T _ P t B E N a temp W ε M L h τ s θ v
    exact v.shifted st cl

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
