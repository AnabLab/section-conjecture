import SectionConjecture.LogBound.LegendreBlock.CMChartFrame

/-!
# The measured scalar register on a common logarithmic lift

Trmark 189–220 and trcal 194–258. The integral shift is fixed before
the pitch, the angle, the digit length of the columns or the shear
routes. Its reduction compares the first and last issued frames with
the chart. The reference crossing retains the measured permutation.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open BoundaryCosts.Physical ShearCalibration MarkedSystems DigitWindows ScalarFrame
open LegendreBlock LegendreBlock.FibreChart
open scoped Grid Alphabet UpperHalfPlane Classical

variable {b : TensorBand} {w : CuspRoute Unit}
    {H : Hall} {C : Cage H} {X : ArithmeticSystem 2 C.W b.n} {I : X.Integral}
    (F : ArithmeticSystem.TorsorFrame I) {n : ℕ} (level : TableLevel w.M C (F.T n))
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → H.Pt}
    (p : HallFrames.Placement C P (fun t => (π t).toRingHom))
    {t : T} {ρ : ℝ} {u : ℂ} {y : P.Y} (D : FibreChart P t ρ u y)
    (σ : qbar →+* ℂ)

local notation "deck" => onLevel (b := b) (w := w) F level

/-- A single formal marking and full integral lift, with no condition
on the order of the common cover. -/
structure ChartMatch where
  ticket : w.M.MixedMarking w.U
  shift : GL b.n ℤ_[2]
  first : w.M.F.push (deck shift) (w.γ 0).1 = ticket.1
  last : w.M.F.push (deck shift) (w.γ (Fin.last w.r.n)).1 = ticket.1
  zero : σ (w.M.q w.S.c) = 0
  read : ∀ τ, ‖MarkedSystems.Puiseux.q τ‖ < min 1 ρ →
    Converges w σ (τ / w.M.e.val) →
    ∀ f, eval σ (arg (τ / w.M.e.val)) ((TateSeeds.fibre w.U).run (ticket.1 f)) =
      F.frame n (p.mark (D.mark (logAt τ))) (level.read f)

variable {F level p D σ}

theorem chartMatch (A : D.Aligned p) (st : w.Stops)
    (base : (π t).toRingHom.comp level.base.toRingHom = σ.comp w.M.q)
    (cusp : level.base w.S.c = 0) :
    Nonempty (ChartMatch (b := b) (w := w) F level p D σ) := by
  have place : (H.loc A.x).toRingHom.comp level.base.toRingHom = σ.comp w.M.q := by
    rw [A.atLoc, base]
  obtain ⟨ticket, hit⟩ :=
    exists_ticket (L := b) (w := w) F level A.shaft A.x st place cusp
  obtain ⟨shift, first, last, -⟩ := ticket_shift (b := b) (w := w) F level st ticket
  refine ⟨⟨ticket, shift, first, last, ?_, ?_⟩⟩
  · have h : π t (level.base w.S.c) = σ (w.M.q w.S.c) := RingHom.congr_fun base w.S.c
    rw [cusp, map_zero] at h
    exact h.symm
  · intro τ small conv f
    have agree := congrArg (fun m : C.W.Mark => F.frame n m (level.read f)) (A.same τ small)
    exact (hit τ (D.good_of_room p A.shaft.cusp A.atLoc small) conv f).trans agree

variable (a : ChartMatch (b := b) (w := w) F level p D σ)
    {Q : Pool} {S S' : Bool → ℝ} {e r : ℕ+}
    (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S' (pair 1 θ) ∘ cuspSlot) (w.fibre j f))

/-- Use the projected private angle, without recomputing a logarithm
after projection. In particular no angle-dependent deck factor occurs. -/
theorem ChartMatch.at_private (order : Q.e = w.M.e) (share : e = Q.e * r)
    (depth : S' false = S false) (θ : Circle)
    (small : ‖MarkedSystems.Puiseux.q (samplePhase e S θ)‖ < min 1 ρ) :
    let z := logAt (samplePhase e S θ)
    w.M.F.push (deck a.shift) (markedAt wet (θ ^ r.val) 0) =
      (F.frame n (p.mark (D.mark z))).toRingHom.comp level.read.toRingHom := by
  intro z
  let τ := samplePhase e S θ
  have root : arg (τ / w.M.e.val) = Q.tint S' (pair 1 (θ ^ r.val)) ∘ cuspSlot := by
    funext j
    cases j
    change MarkedSystems.Puiseux.q (τ / w.M.e.val) = MovingGates.Vertical.vertical Q.e S' (θ ^ r.val)
    rw [← order]
    exact private_root (S := S) (S' := S') share depth θ
  have conv : Converges w σ (τ / w.M.e.val) := by
    intro f
    rw [root]
    exact wet (θ ^ r.val) 0 f
  refine RingHom.ext fun f => ?_
  have h := a.read τ small conv f
  rw [root, ← a.first] at h
  exact h

/-- On the issued board, only the private slot is wound. The
translation depending on the auxiliary phase is wound as well. -/
theorem ChartMatch.at_board (order : Q.e = w.M.e) (share : e = Q.e * r)
    (depth : S' false = S false) {d : ℕ} (φ : Phases d) (v : UnitAddTorus (Fin d))
    (small : Real.exp (-S false) < min 1 ρ) :
    let θ := BoundaryCosts.angles φ.u' φ.j' (v, φ.θ) false
    let ψ := φ.descend r
    w.M.F.push (deck a.shift)
        (markedAt wet (BoundaryCosts.angles ψ.u' ψ.j' (v, φ.θ) false) 0) =
      (F.frame n (p.mark (D.mark (logAt (samplePhase e S θ))))).toRingHom.comp
        level.read.toRingHom := by
  intro θ ψ
  have eq : BoundaryCosts.angles ψ.u' ψ.j' (v, φ.θ) false = θ ^ r.val := by
    exact congrFun (φ.descend_angles r (v, φ.θ)).2 false
  rw [eq]
  exact a.at_private (S := S) (S' := S') wet order share depth θ
    (by rw [sample_size]; exact small)

variable {B : MarkedBlock P b.n} (E : ArchChart B) (size : b.R.len ≤ n)
    {Z : Type} (c : ShearRoutes B.gen Z) (o : ExcursionOrder (fun i => (c.line i).n) w.r.n)
    (col : b.n → b.n → Word b.R) (d : ℕ) (s : HyperbolicMarking P t)
    (shift : GL b.n ℤ_[2]) (θ : Circle)

local notation "paidTable" => sheetTable (b := b) (w := w) F level size o.pos col
local notation "paidRows" => Rows.ofTable (w := w) paidTable o.inside
local notation "grade" => visitGrade (b := b) E s 1 shift

/-- The visit and its reference retain the same interior lifts,
ordered names and permutation. The grade has trivial dock transport. -/
structure ChartVisit where
  regular : (grade).Regular
  labels : (HodgeState.labels grade b.R).toEquiv = (paidTable).main (deck shift)
  first : w.M.F.push (deck shift) (markedAt wet θ 0) =
    (F.frame n (p.mark s.atMark)).toRingHom.comp level.read.toRingHom
  last : w.M.F.push (deck shift) (markedAt wet θ (Fin.last w.r.n)) =
    (F.frame n (p.mark s.atMark)).toRingHom.comp level.read.toRingHom
  visit : Visit paidRows wet E s ((paidTable).main (deck shift)) θ
  names : visit.name = c.name
  frame : ∀ z, w.M.F.push (deck shift) (visit.m.β z) =
    (F.frame n (p.mark (s.loft.mark z))).toRingHom.comp level.read.toRingHom
  ref : Reference paidRows wet d
  same : ref.τ = (paidTable).main (deck shift)
  lifts : ref.y = visit.y
  det : ref.A.det.natAbs = c.mat.det.natAbs

variable {wet E size c o col d s shift θ} {N N' : ℕ} {k R : ℝ}

/-- Use the actual frame at the common mark. This specialization of
the prescribed columns fixes the lift before choosing the columns. -/
theorem Prescribed.at_mark
    (pick : Prescribed (b := b) (w := w) F level size p E c o Q S' N d col)
    (cl : Cleared wet k R) (plays : E.Plays N')
    (hit : w.M.F.push (deck shift) (markedAt wet θ 0) =
      (F.frame n (p.mark s.atMark)).toRingHom.comp level.read.toRingHom)
    (f : Z → ℂ) (x : P.Y) (ht : P.base x = t) (sings : c.Sings f x)
    (start : P.z x = σ (w.M.q w.S.c) + 1)
    (centres : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n →
      σ (w.M.q (w.r.centre j)) = o.coord (P.z x) (P.aux (P.base x)) f j)
    (det : c.mat.det.natAbs ≤ N) (red : Reduces b.n N d) :
    Nonempty (ChartVisit (b := b) (w := w) (F := F) (level := level) (p := p)
      wet E size c o col d s shift θ) := by
  let m := p.mark s.atMark
  have dock := atFrame_dock (b := b) (w := w) (F := F) (level := level)
    (m := m) (y := m) (D := shift) hit rfl
  have one : I.trZ (p.mark s.atMark) (p.mark s.atMark) (C.W.dock rfl) = 1 := by
    apply ArithmeticSystem.Integral.up_injective
    rw [I.up_trZ, Hall.dock_rfl, X.tr_refl, map_one]
  have lab : (HodgeState.labels grade b.R).toEquiv = (paidTable).main (deck shift) := by
    rw [visitGrade_labels (b := b) (w := w) F level size E s o.pos col, one_mul]
  have trip := pick wet cl θ s (m := p.mark s.atMark) (C.W.dock rfl) shift dock
    f x ht sings start centres det red
  dsimp only at trip
  rw [one, one_mul, lab] at trip
  obtain ⟨v, names, frame, last, ref, same, lifts, eq⟩ := trip
  exact ⟨⟨visitGrade_regular (b := b) E s plays 1 shift, lab, hit, last, v, names,
    frame, ref, same, lifts, eq⟩⟩

variable (v : ChartVisit (b := b) (w := w) (F := F) (level := level) (p := p)
    wet E size c o col d s shift θ)

include v in
/-- Evaluate the unramified line coordinate at either measured end.
The full frame fixes this value before any page is selected. -/
theorem ChartVisit.coordinate (i : Fin (w.r.n + 1)) (hi : i = 0 ∨ i = Fin.last w.r.n) :
    markedAt wet θ i (Jet.coord w.S.C w.M.F) = P.z s.atMark := by
  let z := F.frame n (p.mark s.atMark)
  have h : w.M.F.push (deck shift) (markedAt wet θ i) =
      z.toRingHom.comp level.read.toRingHom := by
    rcases hi with rfl | rfl
    · exact v.first
    · exact v.last
  have e := RingHom.congr_fun h (Jet.coord w.S.C w.M.F)
  change markedAt wet θ i (w.M.F.act (deck shift)⁻¹ (algebraMap w.S.C.B w.M.F.A w.S.C.w)) =
    z (level.read (Jet.coord w.S.C w.M.F)) at e
  rw [AlgEquiv.commutes, level.axis] at e
  exact e.trans ((z.commutes C.w).trans (p.val _))

include v in
theorem ChartVisit.rim (st : w.Stops) (order : Q.e = w.M.e) (cl : Cleared wet k R) :
    Nonempty (w.Rim Q S' σ (paidRows).ρ (paidRows).shear d) := by
  let r₀ := paidRows
  let ref := v.ref
  exact w.rim_of_stops wet (fun φ j => ⟨cl.first φ j, cl.fixed φ j⟩)
    (fun φ => w.first_radius st.start st.arc Q order S' σ φ (wet φ))
    st.mid st.loop cl.small cl.clear cl.apart r₀.main r₀.row r₀.ρ r₀.pages
    ref.A ref.τ ref.det ref.size ref.rows ref.m (ref.base.trans cl.base.symm)
    ref.y r₀.pos st.long ref.back (by rw [cl.base]; exact ref.start) ref.short
    (by rw [cl.base]; exact ref.coords) r₀.first r₀.last r₀.inside r₀.skip ref.read

include v in
theorem ChartVisit.shifted (st : w.Stops) (cl : Cleared wet k R)
    (punctured : P.Punctured) (plays : E.Plays N')
    {a₀ : ThermalData k} {temp : Therm} (W : GridW a₀ temp) {ε M : ℝ} {L h : ℕ}
    (cost : PairingBounds b (grade).B W R ε h) (holes : w.S.C.holes.card ≤ h)
    (jets : 1 ≤ w.C) (bound : (w.C : ℝ) ≤ R) (len : 2*w.r.n+1 ≤ L)
    (frames : ∀ x ∈ P.landing, P.base x = t →
      ∀ i, FrameBound (E.B x) (E.F x) (B.gen.note (c.name i) x) M)
    (large : radius b.I temp.width M ≤ R) :
    Nonempty (w.Shifted (b := b) (markedAt wet θ) (paidRows).ρ (paidRows).shear
      (HodgeState.labels grade b.R).toEquiv W (grade).B (grade).F R ε L) := by
  rw [v.labels]
  refine v.visit.shifted st cl punctured plays cost holes jets bound len ?_ large
  rw [v.names]
  exact frames

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
end
