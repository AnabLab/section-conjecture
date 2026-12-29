import SectionConjecture.LogBound.SeedBridge.WindowBand
import SectionConjecture.LogBound.SeedBridge.SectorGate
import SectionConjecture.LogBound.SeedEstimates.RegisteredWindow

/-!
# The actual reference windows of the prefix

Trmark 163–220 and trperiod 1233–1256. On the selected desk, issue a
window on the compact containing the reference and both of its path
legs. Retain its identification, including for the original marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge.SectorDisplay

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open SeedEstimates.CircleSeed.GeometricTree Ordinary PeriodFlags SeedCategory
open JointPlan.Centres MarkedWires FlagRealization Transport
open SAV AV Vertical TorusCharts Matrix
open FlagInterpolation (std)

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D : Desk K} {h d R : ℕ}
    {N : Generators (initialDesk D)} {B : Tests N} {S : MarkedSource D h}
    (A : SectorDisplay B S d R)
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {V : Vertical.Family G n} {O : OriginChart G}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {sec : V.Normalized O} {P : U.Pullback sec}
    {C : Type} [CommRing C] [Algebra (Localization.Away U.h) C]
    [Module.Finite (Localization.Away U.h) C] [Algebra.Etale (Localization.Away U.h) C]
    [Module.Free (Localization.Away P.d) (P.Cover C)]
    [Module.Finite (Localization.Away P.d) (P.Cover C)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover C)]
    {δ : A.Ed.1.A →+* C} {x : A.Ed.1.A}
    {closed : ∀ i j l, S.T.δ i (S.T.dlog (S.T.δ j) l) = S.T.δ j (S.T.dlog (S.T.δ i) l)}

/-- Both path legs, all basis changes, and the rank and log gate on the original window. -/
def AtOrigin (ref : PreparedTilt.Reference A.plan) (o : A.Ed.1.Mark)
    (tests : Set A.Ed.1.A) (w : A.IssuedWindow ref tests)
    (δ : A.Ed.1.A →+* C) (x : A.Ed.1.A) (closed : S.Closed) : Prop :=
  let a := ref.prepared
  let l := a.cols.cold.live
  (∃ (W : Set A.Ed.1.Mark) (m m' : l.root.n.α → ℤ),
    W.Nonempty ∧ IsCompact W ∧ JetChart.LegsOn (P := P) A.chart l A.π A.onto δ m m' W ∧
    w.W = insert o W ∧ ∀ y ∈ w.W, A.Ed.1.eval y x ≠ 0) ∧
  (∀ basis : GL l.root.n.α ℤ,
    l.root.weight.map (basis.val.map (Int.castRingHom ℚ)) = std (-a.wt) →
    LivePlan.IssuedOn.{0,0,0} (B := B) (Z := S.Z) l w.W
      { w.window with b := (GeneralLinearGroup.map (Int.castRingHom ℂ) basis :
        GL (l.table A.π A.onto).root.n.α ℂ) * w.window.b }
      a.wt w.cap w.mref (S.home.comp (Desk.arrow (show D ≤ A.Ed.1 from A.le))) w.base tests) ∧
  (∀ p ∈ w.window.W, A.Ed.1.eval p.y (A.chart.logGate closed) ≠ 0 ∧
    ref.plan.evaluate (A.Ed.1.eval p.y) = (A.chart.target (A.Ed.1.eval p.y)).shift (R : ℤ)) ∧
  ∀ (b : a.cols.u.Basis) {band : CentralBand}
    (forgotten : a.cols.u.forgotten.α → ℝ)
    (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)
    (v w' : EmbeddingReturn A.Ed.1), v ∈ w.window.W → w' ∈ w.window.W →
    Bare.Window.KernelRanks (a.cols.side b forgotten poly) w.window w.window v w'

set_option maxHeartbeats 400000 in
/-- Select the whole family before sizing the band. Each window contains
its own original mark, and exactly the same compactum supports both legs. -/
theorem registered_windows {ι : Type} (refs : ι → PreparedTilt.Reference A.plan)
    (o : Option ι → A.Ed.1.Mark)
    (ready : ∀ i, PreparedTilt.RegisteredAt.{0,0,0} (P := P) (B := B) (Z := S.Z)
      (A.prepared.withOriginal refs i).prepared δ A.chart closed A.π A.onto x (o i)
      (S.home.comp (Desk.arrow (show D ≤ A.Ed.1 from A.le))))
    (tests : Set A.Ed.1.A) (fin : tests.Finite) :
    ∃ win : ∀ i, A.IssuedWindow (A.prepared.withOriginal refs i) tests,
      ∀ i, A.AtOrigin (P := P) (A.prepared.withOriginal refs i) (o i) tests (win i) δ x closed := by
  refine Classical.axiomOfChoice (r := fun (i : Option ι) (b : A.IssuedWindow (A.prepared.withOriginal refs i) tests) =>
    A.AtOrigin (P := P) (A.prepared.withOriginal refs i) (o i) tests b δ x closed) ?_
  intro i
  obtain ⟨W, m, m', ne, comp, legs, reg, issue⟩ := (ready i).window
  obtain ⟨cap, mref, r, paid, inlet, home, win, marks, basis, sp, source, issued, bases, logs, ranks⟩ :=
    issue tests fin
  exact ⟨⟨insert (o i) W, win, cap, mref, r, paid, inlet, home, comp.insert _, marks, basis,
    sp, source, issued⟩, ⟨W, m, m', ne, comp, legs, rfl, reg⟩, bases, logs, ranks⟩

end SectionConjecture.LogBound.SeedBridge.SectorDisplay
end
