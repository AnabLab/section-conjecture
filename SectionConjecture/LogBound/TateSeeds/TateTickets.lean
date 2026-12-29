import SectionConjecture.LogBound.PlaneAnchor.CuspPage
import SectionConjecture.LogBound.LocalSplitting.TwoCentres
import SectionConjecture.LogBound.MarkedCharts.EdgeDiscrepancy
import SectionConjecture.LogBound.MarkedCharts.HallChosenFrames
import SectionConjecture.LogBound.MarkedCharts.TableLevel
import SectionConjecture.LogBound.SeedEstimates.IssuedTips
import SectionConjecture.LogBound.SeedEstimates.LetterTable
import SectionConjecture.LogBound.TateSeeds.BookedExcursion

/-!
# Booked sheets for the scalar quotient

Fxstart 33–44, trmark 155–220 and trcal 194–258. A single finite
letter table supplies the rows for the visit and for the annular test.
Changing either endpoint of the arithmetic path by a deck element
changes the corresponding label in the same table. For the auxiliary
insertions, one marked Betti comparison per column suffices.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open SeedEstimates SeedEstimates.ArchSlice
open ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open BoundaryCosts.Physical ShearCalibration
open scoped Grid Alphabet UpperHalfPlane Classical

namespace SeedEstimates.CuspRoute

variable {b : TensorBand} {w : CuspRoute Unit}
    (a : LetterTable b w.M.G w.r.n) (inside : ∀ i, (a.pos i).succ ≠ Fin.last w.r.n)

/-- The whole table, with the unused start and last positions. -/
def Rows.ofTable : Rows b w where
  main := a.main
  row := a.row
  ρ := a.action
  pages _ _ _ := rfl
  pos := a.pos
  first := a.first
  last := by
    suffices ∀ j, j = Fin.last w.r.n → a.row j = 1 from this _ rfl
    intro j eq
    cases j using Fin.cases with
    | zero => exact a.first
    | succ j =>
      apply a.skip
      rintro ⟨i, rfl⟩
      exact inside i eq
  inside := inside
  skip := a.skip

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
    {B : MarkedBlock P b.n} {s : HyperbolicMarking P t}
    (m : MarkedLine w.M s.p b) (τ : Equiv.Perm b.X)

/-- A sample can be on any sheet. The change from the sampled sheet
to the issued point is removed before applying the regularity argument. -/
private theorem from_sheet
    (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B))
    (action : ∀ g, a.main g = τ⁻¹ * m.action g * τ)
    {y z : ℍ} {δ : w.M.F.A →+* ℂ} (i : b.n) (u : B.gen.Name)
    (lands : s.loft.mark y ∈ P.landing) (g₀ : w.M.G) (sample : w.M.F.push g₀ (m.β z) = δ)
    (hit : left b (τ * (a.main g₀)⁻¹) * (a.row (a.pos i).succ)⁻¹ =
      flick b false i (B.gen.note u (s.loft.mark z)) * left b (τ * (a.main g₀)⁻¹)) :
    Reads m a.main τ y δ (a.row (a.pos i).succ) i (B.gen.note u (s.loft.mark y)) := by
  let row := (left b (a.main g₀))⁻¹ * a.row (a.pos i).succ * left b (a.main g₀)
  have read : Reads m a.main τ y (m.β z) row i (B.gen.note u (s.loft.mark y)) := by
    refine Reads.of_sample s B m a.main τ rep action i u lands rfl ?_
    have hf := (eq_mul_inv_iff_mul_eq.mpr hit.symm)
    rw [map_mul, map_inv] at hf
    unfold row
    rw [hf]
    group
  intro g hg
  have eq : w.M.F.push (g₀⁻¹ * g) (m.β y) = m.β z := by
    rw [MarkedSystems.Torsor.push_mul, hg, ← sample, ← MarkedSystems.Torsor.push_mul,
      inv_mul_cancel, MarkedSystems.Torsor.push_one]
  have aux := read _ eq
  unfold row at aux
  rw [map_mul a.main, map_inv a.main, _root_.mul_inv_rev, inv_inv, ← mul_assoc τ,
    map_mul (left b)] at aux
  apply mul_right_cancel (b := left b (a.main g₀))
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left] using aux

open ArithmeticLayout

/-- A comparison of finite columns after transport to just one sheet gives
the comparison at every landing used by the actual excursion. -/
theorem read_column (A : GL b.n (Word b.R))
    (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B))
    (action : ∀ g, a.main g = (DigitWindows.ccontra _ A)⁻¹ * m.action g *
        DigitWindows.ccontra _ A)
    (i : b.n) (u : B.gen.Name) (δ : w.M.F.A →+* ℂ)
    (witness : ∃ z g, w.M.F.push g (m.β z) = δ ∧
      (A * (a.down g)⁻¹).val *ᵥ a.col i =
        fun j => (B.gen.note u (s.loft.mark z) j : Word b.R)) :
    ∀ y, s.loft.mark y ∈ P.landing →
      Reads m a.main (DigitWindows.ccontra _ A) y δ (a.row (a.pos i).succ) i
        (B.gen.note u (s.loft.mark y)) := by
  obtain ⟨z, g, sample, col⟩ := witness
  intro y lands
  refine from_sheet (w := w) a m _ rep action i u lands g sample ?_
  have hit (v : b.n → ℤ) : flick b false i v = b.rack.hit false () false i v := by
    apply Equiv.ext
    intro q
    exact (solo_shearAt false () (tip false (pluck false i v)) q).symm
  have act : DigitWindows.ccontra (Word b.R) A * (a.main g)⁻¹ =
      DigitWindows.ccontra _ (A * (a.down g)⁻¹) := by
    rw [map_mul, map_inv]
    rfl
  rw [a.assigned, inv_inv, hit, ← b.rack.hit_cast (R := Word b.R) false () false i _, act]
  exact b.rack.perm_hit ((fun _ => DigitWindows.ccontra _ (A * (a.down g)⁻¹)), 1)
    false () false i _ _ (A * (a.down g)⁻¹) (ccontra_tip _) col.symm

variable {σ : qbar →+* ℂ} {Q : Pool} {S : Bool → ℝ} {θ : Circle} {Z : Type} {D d : ℕ}

private theorem fibre_at_tip {j : Fin (w.r.n + 1)} (zero : w.r.arc j = 0) (f : w.M.F.A) :
    w.fibre j f = HahnSeries.C (((w.γ j).1 f).coeff 0) := by
  have hv : IsVertex w.M w.U (w.r.centre j) 0 (w.γ j).1 := by
    rw [← zero]
    exact (w.γ j).2
  change (TateSeeds.fibre w.U).run ((w.γ j).1 f) = _
  refine HahnSeries.ext (funext fun i => ?_)
  by_cases hi : i = 0
  · subst i
    rw [LocalSplitting.coeff_run_zero, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  · have hn : i ∉ ((TateSeeds.fibre w.U).run ((w.γ j).1 f)).support := by
      intro hs
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (HahnSeries.SummableFamily.support_hsum_subset hs)
      have h := ((TateSeeds.fibre w.U).mem_box hk).1 none (by simp)
      apply hi
      funext u
      cases u
      exact h.symm.trans (hv.zero_arc_support f k ((TateSeeds.fibre w.U).support_term hk).1)
    rw [HahnSeries.mem_support, not_not] at hn
    rw [hn, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hi]

/-- The arithmetic point at a zero arc is already defined before choosing
a complex embedding or evaluating at a phase. -/
def auxPoint {j : Fin (w.r.n + 1)} (zero : w.r.arc j = 0) : w.M.F.A →+* qbar where
  toFun f := ((w.γ j).1 f).coeff 0
  map_one' := by simp
  map_zero' := by simp
  map_add' f g := by simp
  map_mul' f g := by
    apply HahnSeries.C_injective (Γ := Unit → ℤ)
    rw [map_mul HahnSeries.C, ← fibre_at_tip zero, ← fibre_at_tip zero,
      ← fibre_at_tip zero, map_mul]

/-- The issued sheet at a stop is obtained by extension of scalars. -/
theorem markedAt_aux
    (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))
    (θ : Circle) {j : Fin (w.r.n + 1)} (zero : w.r.arc j = 0) :
    markedAt wet θ j = σ.comp (auxPoint zero) := by
  apply RingHom.ext
  intro f
  rw [markedAt, evalMarkings_apply, fibre_at_tip zero, Puiseux.eval_C]
  rfl

/-- Build both readings with the given issued table. The sample used to
read each column may be chosen separately from the ordered excursion. -/
theorem booked_of_table (A : GL b.n (Word b.R))
    (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))
    (E : ArchChart B)
    (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B))
    (action : ∀ g, a.main g = (DigitWindows.ccontra _ A)⁻¹ * m.action g *
        DigitWindows.ccontra _ A)
    (count : w.C = m.C) (initial : m.β s.start = markedAt wet θ 0)
    (base : m.base = σ.comp w.M.q)
    (c : ShearRoutes B.gen Z) (f : Z → ℂ) (x : P.Y)
    (fibre : P.base x = t) (sings : c.Sings f x)
    (start : P.z x = σ (w.M.q w.S.c) + 1)
    (o : ExcursionOrder (fun i => (c.line i).n) w.r.n)
    (pos : o.pos = a.pos)
    (centres : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n →
      σ (w.M.q (w.r.centre j)) = o.coord (P.z x) (P.aux (P.base x)) f j)
    (size : c.mat.det.natAbs ≤ D) (rows : Reduces b.n D d)
    (zero : ∀ i, w.r.arc (a.pos i).succ = 0)
    (sample : ∀ i, ∃ z g, w.M.F.push g (m.β z) = σ.comp (auxPoint (zero i)) ∧
      (A * (a.down g)⁻¹).val *ᵥ a.col i =
        fun j => (B.gen.note (c.name i) (s.loft.mark z) j : Word b.R)) :
    let r := Rows.ofTable (w := w) a inside
    let τ := DigitWindows.ccontra (Word b.R) A
    ∃ v : Visit r wet E s τ θ, v.name = c.name ∧ v.m = m ∧
      ∃ ref : Reference r wet d, ref.τ = τ ∧ ref.y = v.y ∧
        ref.A.det.natAbs = c.mat.det.natAbs := by
  intro r τ
  exact booked_excursion r wet E m rep action count initial base c f x fibre sings start
    o pos centres size rows fun i =>
      read_column (w := w) a m A rep action i (c.name i) (markedAt wet 1 (a.pos i).succ) (by
        rw [markedAt_aux wet 1 (zero i)]
        exact sample i)

end SeedEstimates.CuspRoute

namespace SeedEstimates.CuspRoute

open MarkedSystems DigitWindows

variable {H : Hall} {C : Cage H} {b : TensorBand} {w : CuspRoute Unit}
    {X : ArithmeticSystem 2 C.W b.n} {I : X.Integral}
    (F : ArithmeticSystem.TorsorFrame I) {n : ℕ}
    (level : TableLevel w.M C (F.T n)) (size : b.R.len ≤ n)
    (pos : b.n ↪ Fin w.r.n) (col : b.n → b.n → Word b.R)

/-- Choose the reduction built into the issued chart. Its columns are
the ones used at the stops, before either of the two readings. -/
def sheetTable : LetterTable b w.M.G w.r.n where
  down := level.down size
  pos := pos
  col := col

variable {s t : C.W.Mark} (p : C.W.Route (C.W.loc s) (C.W.loc t)) (u v g : w.M.G)

/-- The two prescribed sheets can differ from the reference frame at
both ends. Only the equality of points on the issued chart is required. -/
def Carries : Prop :=
  w.M.F.push g ((p.sol ((F.T n).pushSol (level.deck.symm u) (F.frame n s))).toRingHom.comp
    level.read.toRingHom) =
      ((F.T n).pushSol (level.deck.symm v) (F.frame n t)).toRingHom.comp level.read.toRingHom

/-- Freeness gives the action on labels, without a matrix comparison
hypothesis on the ticket. The digit band may have length zero. -/
theorem main_on_sheet (carried : Carries (w := w) F level p u v g) (y : b.X) :
    let r := sheetTable (w := w) F level size pos col
    r.main g (r.main u y) =
      r.main v (ccontra (Word b.R) (ArithmeticSystem.toDigitRing b.R.len (I.trZ s t p)) y) := by
  intro r
  let A := ArithmeticSystem.toDigitRing n (I.trZ s t p)
  have eq : level.deck.symm g = level.deck.symm v * A * (level.deck.symm u)⁻¹ := by
    apply (LevelTorsors.edge_discrepancy (F.T n) p _ _ A _ _ _ (F.tr_frame n s t p)).mp
    have moved : (F.T n).push (level.deck.symm g)
        (p.sol ((F.T n).pushSol (level.deck.symm u) (F.frame n s))).toRingHom =
        ((F.T n).pushSol (level.deck.symm v) (F.frame n t)).toRingHom := by
      rw [← RingHom.cancel_right (f := level.read.toRingHom) level.read.surjective,
        ← level.push, level.deck.apply_symm_apply]
      exact carried
    exact Sol.ext (RingHom.congr_fun moved)
  have hg : g * u = v * level.deck A := by
    apply level.deck.symm.injective
    rw [map_mul, eq, inv_mul_cancel_right, map_mul, level.deck.symm_apply_apply]
  have hr : r.down (level.deck A) = ArithmeticSystem.toDigitRing b.R.len (I.trZ s t p) := by
    change ((level.down size).comp level.deck.toMonoidHom) A = _
    rw [level.reduce]
    exact ArithmeticSystem.toSpool_low size (I.trZ s t p)
  rw [← Equiv.Perm.mul_apply, ← map_mul, hg, map_mul, Equiv.Perm.mul_apply]
  change r.main v (ccontra (Word b.R) (r.down (level.deck A)) y) = _
  rw [hr]

end SeedEstimates.CuspRoute

namespace PlaneAnchor.PlaneChart.Cubic.IntegralCusp

open MarkedSystems DigitWindows Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily SeedEstimates.CuspRoute Groups Grid

variable [Current] {D H : Hall} {C : Cage H} {x : D.Pt} {e : Edge D.A C.W.A}
    {P : Corrected e Ix x} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Coeff (line E).H Ix} (spec : LegendreFamily.Spec V) (f : Pass C.W (line E).H)
    (S : IntegralCusp P (spec.good.integral.pull f))
    {J : FI} (a : J.α → ℕ) {K : J.α → Region} {L : Region}
    (len : ∀ j, (K j).len = L.len) {s t : J.α → C.W.Mark}
    (l : ∀ j, C.W.loc P.mark = C.W.loc (s j)) (h : ∀ j, C.W.loc P.mark = C.W.loc (t j))

/-- The actual paid tensor band, at its full rank. -/
abbrev fullBand (d : ℕ) (W : Region) : TensorBand := ⟨ScalarColumns.fullBlock d, W⟩

set_option maxHeartbeats 400000 in
/-- The chart action at one occurrence of the ordered scalar page. The
included label uses the transpose of the whole issued projection, and
the ticket may start and finish at arbitrary translates of the frames. -/
theorem booked_label (p : D.Route x x) (j : J.α)
    {w : CuspRoute Unit} (F : ArithmeticSystem.TorsorFrame (powerIntegral spec f (a j)))
    {n : ℕ} (level : TableLevel w.M C (F.T n)) (size : (K j).len ≤ n)
    (pos : Fin (2 * a j + 1) ↪ Fin w.r.n)
    (col : Fin (2 * a j + 1) → Fin (2 * a j + 1) → Word (K j))
    (inside : ∀ i, (pos i).succ ≠ Fin.last w.r.n)
    (u v g : w.M.G)
    (carried : Carries (b := fullBand (a j) (K j)) (w := w) F level
      (between (l j) (h j) (P.a.up P.a p)) u v g) :
    let table := sheetTable (b := fullBand (a j) (K j)) (w := w) F level size pos col
    let r := Rows.ofTable (w := w) table inside
    let inc := (PairedData.pi (family a K)).tr (Band.regionWire L J)
    ∀ y, r.main g (r.main u (inc (project spec f S a len l) y j)) =
      r.main v (inc (project spec f S a len h) (weights a (D.chi 2 p).val y) j) := by
  intro table r inc y
  refine (main_on_sheet (b := fullBand (a j) (K j)) (w := w) F level size pos col
    _ u v g carried (inc (project spec f S a len l) y j)).trans ?_
  exact congrArg (r.main v) ((project_up spec f S a len l h p).2 y j)

end PlaneAnchor.PlaneChart.Cubic.IntegralCusp
end SectionConjecture.LogBound
