import SectionConjecture.LogBound.TateSeeds.BookedColumns
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PeriodAssignment

/-!
# Scalar visits in the prescribed integral coordinates

Trmark 189–220, trcal 194–258. Lift the shift of a nominated formal
sheet at the full level, before specializing. The chart comparison
then determines the permutation of the measured visit. At both ends
of the closed tour it is the same permutation. The reference uses the
same names, lifts and table.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open BoundaryCosts.Physical ShearCalibration MarkedSystems DigitWindows
open scoped Grid Alphabet UpperHalfPlane Classical

variable {b : TensorBand} {w : CuspRoute Unit}
    {H : Hall} {C : Cage H} {X : ArithmeticSystem 2 C.W b.n} {I : X.Integral}
    (F : ArithmeticSystem.TorsorFrame I) {n : ℕ}
    (level : TableLevel w.M C (F.T n)) (size : b.R.len ≤ n)

/-- Reduce in the coordinates of the chart, retaining the full level. -/
def onLevel : GL b.n ℤ_[2] →* w.M.G :=
  level.deck.toMonoidHom.comp (ArithmeticSystem.toDigitRing n)

local notation "deck" => onLevel (b := b) (w := w) F level

theorem down_onLevel (D : GL b.n ℤ_[2]) :
    level.down size (deck D) = reduceP b.R D := by
  change ((level.down size).comp level.deck.toMonoidHom) (ArithmeticSystem.toDigitRing n D) = _
  rw [level.reduce]
  exact ArithmeticSystem.toSpool_low size D

private theorem lift_deck (u : w.M.G) : ∃ D, deck D = u := by
  have surj : Function.Surjective (ArithmeticSystem.toDigitRing (I := b.n) n) :=
    OAI.NumberTheory.Transcendence.MumfordTate.J.Global.Graph.surj_redGL
      (n := b.n) ⟨2, Nat.prime_two⟩ n
  obtain ⟨D, hD⟩ := surj (level.deck.symm u)
  exact ⟨D, (congrArg level.deck hD).trans (level.deck.apply_symm_apply u)⟩

/-- A nomination in the common rooted stalk fixes one integral shift
for all digit lengths. The last vertex uses the same lift even before
evaluating at a complex embedding. -/
theorem ticket_shift (st : w.Stops) (ticket : w.M.MixedMarking w.U) :
    ∃ D : GL b.n ℤ_[2],
      w.M.F.push (deck D) (w.γ 0).1 = ticket.1 ∧
      w.M.F.push (deck D) (w.γ (Fin.last w.r.n)).1 = ticket.1 ∧
      ∀ {Q : Pool} {S : Bool → ℝ} {σ : qbar →+* ℂ}
        (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))
        (θ : Circle) (f : w.M.F.A),
      w.M.F.push (deck D) (markedAt wet θ 0) f =
        Puiseux.eval σ (Q.tint S (pair 1 θ) ∘ cuspSlot) ((TateSeeds.fibre w.U).run (ticket.1 f)) := by
  have init : IsVertex w.M w.U w.S.c Polynomial.X (w.γ 0).1 :=
    (congrArg₂ (fun c a => IsVertex w.M w.U c a (w.γ 0).1) st.start st.arc).mp (w.γ 0).2
  rw [isVertex_iff_isMixed] at init
  obtain ⟨u, hu⟩ := w.M.exists_push_eq w.U ⟨_, init⟩ ticket
  obtain ⟨D, rfl⟩ := lift_deck (b := b) (w := w) F level u
  refine ⟨D, hu, by rw [st.loop, hu], ?_⟩
  intro Q S σ wet θ f
  rw [← hu]
  rfl

variable {m y : C.W.Mark} (q : C.W.Route (C.W.loc m) (C.W.loc y))
    (δ : w.M.F.A →+* ℂ)

/-- Compare the nominated evaluation with the transported frame on the
original tower. The route and the lift are both prescribed. -/
def AtFrame (D : GL b.n ℤ_[2]) : Prop :=
  w.M.F.push (deck D) δ = (q.sol (F.frame n m)).toRingHom.comp level.read.toRingHom

/-- At a single measured endpoint, the projected base and coordinate
suffice to recover the shift. Uniqueness is at the full finite level. -/
theorem atFrame_of_point
    (base : ∀ f, δ (Jet.origin w.S.C w.M.F f) =
      C.W.loc y (algebraMap H.A C.B (level.base f)))
    (coord : δ (Jet.coord w.S.C w.M.F) = C.W.loc y C.w) :
    ∃ D, AtFrame (b := b) (w := w) F level q δ D ∧
      ∀ D', AtFrame (b := b) (w := w) F level q δ D' → deck D' = deck D := by
  let t := q.sol (F.frame n m)
  have hit : ∃! u, w.M.F.push u δ = t.toRingHom.comp level.read.toRingHom := by
    apply PadicMatch.existsUnique_push_eq w.M
    · intro f
      change δ (Jet.origin w.S.C w.M.F f) = t (level.read (Jet.origin w.S.C w.M.F f))
      rw [level.origin, base]
      exact (t.commutes _).symm
    · change δ (Jet.coord w.S.C w.M.F) = t (level.read (Jet.coord w.S.C w.M.F))
      rw [level.axis, coord]
      exact (t.commutes _).symm
  obtain ⟨u, hu⟩ := hit.exists
  obtain ⟨D, rfl⟩ := lift_deck (b := b) (w := w) F level u
  exact ⟨D, hu, fun _ h => hit.unique h hu⟩

variable {F level q δ} {D : GL b.n ℤ_[2]}

/-- Left transport of the nominated frame means right multiplication
of the smooth grade by the fixed integral shift. -/
theorem AtFrame.arrive (h : AtFrame (b := b) (w := w) F level q δ D) :
    w.M.F.push (deck (I.trZ m y q * D)) δ =
      (F.frame n y).toRingHom.comp level.read.toRingHom := by
  unfold AtFrame at h
  rw [map_mul, Torsor.push_mul, h]
  change w.M.F.push (level.deck (ArithmeticSystem.toDigitRing n (I.trZ m y q)))
    ((q.sol (F.frame n m)).toRingHom.comp level.read.toRingHom) = _
  rw [level.push]
  exact congrArg (fun v : Sol (C.W.loc y).toRingHom (F.T n) =>
    v.toRingHom.comp level.read.toRingHom) (F.tr_frame n m y q)

/-- All changes of marking at the same point use the same nomination. -/
theorem atFrame_dock (h : w.M.F.push (deck D) δ =
    (F.frame n m).toRingHom.comp level.read.toRingHom) (e : C.W.loc m = C.W.loc y) :
    AtFrame (b := b) (w := w) F level (C.W.dock e) δ D := by
  unfold AtFrame
  rw [h, Hall.dock, Hall.sol_via, RingHom.id_comp]

variable (F level)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {loc : T → H.A →+* ℂ}
    (p : HallFrames.Placement C P loc) {B : MarkedBlock P b.n}
    (E : ArchChart B) {t : T} (s : HyperbolicMarking P t)

/-- The grade in the coordinates used by the scalar traversal. -/
def visitGrade (M D : GL b.n ℤ_[2]) : Smooth b.n :=
  placed D ⟨E.F s.atMark, E.B s.atMark, GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) M⟩

theorem visitGrade_regular {N : ℕ} (plays : E.Plays N) (M D : GL b.n ℤ_[2]) :
    (visitGrade (b := b) E s M D).Regular :=
  placed_regular D _ ⟨plays.pos s.atMark, M, rfl⟩

variable (pos : b.n ↪ Fin w.r.n) (col : b.n → b.n → Word b.R)

theorem visitGrade_labels (M D : GL b.n ℤ_[2]) :
    (HodgeState.labels (visitGrade (b := b) E s M D) b.R).toEquiv =
      (sheetTable (b := b) (w := w) F level size pos col).main (deck (M * D)) := by
  let ρ : GL b.n ℤ_[2] →* Equiv.Perm b.X := (ccontra _).comp (reduceP b.R)
  let z : Smooth b.n :=
    ⟨E.F s.atMark, E.B s.atMark, GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) M⟩
  have hz : (visitGrade (b := b) E s M D).moveZ = M * D := by
    change (placed D z).moveZ = _
    rw [placed_move, integral_eq z (A := M) rfl]
  change (ρ (visitGrade (b := b) E s M D).moveZ⁻¹)⁻¹ =
    ccontra _ (level.down size (deck (M * D)))
  rw [map_inv, inv_inv, hz]
  exact congrArg (ccontra _) (down_onLevel (b := b) (w := w) F level size (M * D)).symm

variable {Z : Type} (c : ShearRoutes B.gen Z)
    (o : ExcursionOrder (fun i => (c.line i).n) w.r.n)
    (Q : Pool) (S : Bool → ℝ) (N d : ℕ)

/-- The measured trip and its reference use the register permutation
of the actual grade on the given marked line. -/
def Prescribed (Q : Pool) (S : Bool → ℝ) (N d : ℕ)
    (col : b.n → b.n → Word b.R) : Prop :=
  let table := sheetTable (b := b) (w := w) F level size o.pos col
  let rows := Rows.ofTable (w := w) table o.inside
  ∀ {σ : qbar →+* ℂ}
    (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))
    {k R : ℝ} (_cl : Cleared wet k R) (θ : Circle) {t : T} (s : HyperbolicMarking P t)
    {m : C.W.Mark} (q : C.W.Route (C.W.loc m) (C.W.loc (p.mark s.atMark)))
    (D : GL b.n ℤ_[2]),
    AtFrame (b := b) (w := w) F level q (markedAt wet θ 0) D →
    ∀ (f : Z → ℂ) (x : P.Y), P.base x = t → c.Sings f x →
    P.z x = σ (w.M.q w.S.c) + 1 →
    (∀ j, j ≠ 0 → j ≠ Fin.last w.r.n →
      σ (w.M.q (w.r.centre j)) = o.coord (P.z x) (P.aux (P.base x)) f j) →
    c.mat.det.natAbs ≤ N → Reduces b.n N d →
    let M := I.trZ m (p.mark s.atMark) q
    let grade := visitGrade (b := b) E s M D
    let τ := (HodgeState.labels grade b.R).toEquiv
    ∃ v : Visit rows wet E s τ θ,
      v.name = c.name ∧
      (∀ z, w.M.F.push (deck (M * D)) (v.m.β z) =
        (F.frame n (p.mark (s.loft.mark z))).toRingHom.comp level.read.toRingHom) ∧
      w.M.F.push (deck (M * D)) (markedAt wet θ (Fin.last w.r.n)) =
        (F.frame n (p.mark s.atMark)).toRingHom.comp level.read.toRingHom ∧
      ∃ ref : Reference rows wet d, ref.τ = τ ∧ ref.y = v.y ∧
        ref.A.det.natAbs = c.mat.det.natAbs

private theorem line_data {Q : Pool} {S : Bool → ℝ} {σ : qbar →+* ℂ}
    {wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f)}
    {k R : ℝ} (cl : Cleared wet k R) (θ : Circle)
    (holes : level.base '' (w.S.C.holes : Set w.S.A) = (C.holes : Set H.A))
    (u : w.M.G) (hu : w.M.F.push u (markedAt wet θ 0) =
      (F.frame n (p.mark s.atMark)).toRingHom.comp level.read.toRingHom) :
    (loc t).comp level.base.toRingHom = σ.comp w.M.q ∧
    (∀ z : ℂ, z ∈ P.U t ↔ ∀ i ∈ w.S.C.holes, z ≠ σ (w.M.q i)) ∧
    markedAt wet θ 0 (Jet.coord w.S.C w.M.F) = (s.p s.start).val := by
  let v := F.frame n (p.mark s.atMark)
  have base : (loc t).comp level.base.toRingHom = σ.comp w.M.q := by
    apply RingHom.ext
    intro r
    have e := RingHom.congr_fun hu (Jet.origin w.S.C w.M.F r)
    change markedAt wet θ 0 (w.M.F.act u⁻¹ (algebraMap w.S.C.B w.M.F.A
      (algebraMap w.S.A w.S.C.B r))) = v (level.read (Jet.origin w.S.C w.M.F r)) at e
    rw [AlgEquiv.commutes, level.origin] at e
    have read := (v.commutes (algebraMap H.A C.B (level.base r))).trans
      (p.base s.atMark (level.base r))
    have ht : P.base s.atMark = t := s.loft.base s.start
    have same := congrArg (fun b => loc b (level.base r)) ht
    exact ((e.trans read).trans same).symm.trans
      (RingHom.congr_fun ((cl.first θ 0).trans cl.base) r)
  have point (i) : loc t (level.base i) = σ (w.M.q i) := RingHom.congr_fun base i
  refine ⟨base, ?_, ?_⟩
  · intro z
    rw [p.mem]
    constructor
    · intro h i hi
      have hit : level.base i ∈ (C.holes : Set H.A) := by
        rw [← holes]
        exact ⟨i, hi, rfl⟩
      rw [← point]
      exact h ⟨_, hit⟩
    · intro h i
      obtain ⟨j,hj,e⟩ := (show i.val ∈ level.base '' (w.S.C.holes : Set w.S.A) by
        rw [holes]; exact i.property)
      change z ≠ loc t i.val
      rw [← e, point]
      exact h j hj
  · have e := RingHom.congr_fun hu (Jet.coord w.S.C w.M.F)
    change markedAt wet θ 0 (w.M.F.act u⁻¹ (algebraMap w.S.C.B w.M.F.A w.S.C.w)) =
      v (level.read (Jet.coord w.S.C w.M.F)) at e
    rw [AlgEquiv.commutes, level.axis] at e
    exact e.trans ((v.commutes C.w).trans ((p.val _).trans (s.loft.coord _)))

/-- Book the original columns once. At every later measured return
the full sheet determines the shift uniquely, including at length zero. -/
theorem prescribed_columns
    (betti : ∀ x y q, GeneralLinearGroup.map (algebraMap ℤ ℚ) (B.change x y q) =
      X.shift (p.mark x) (p.mark y) (p.mark_eq x y q))
    (move : RootedSweep.LandsNaturally X p.mark B)
    (st : w.Stops)
    (holes : level.base '' (w.S.C.holes : Set w.S.A) = (C.holes : Set H.A)) :
    ∃ col, Prescribed (b := b) (w := w) F level size p E c o Q S N d col := by
  obtain ⟨col, use⟩ := booked_columns (b := b) (w := w) (Q := Q) (S := S) (D := N) (d := d)
    F level size B p betti move c o
    (fun i => st.mid _ (Fin.succ_ne_zero _) (o.inside i))
  refine ⟨col, ?_⟩
  unfold Prescribed
  intro table rows σ wet k R cl θ t s m q D hit f x ht sings start centres det red M grade τ
  have frame := hit.arrive
  obtain ⟨base, clear, first⟩ := line_data (b := b) (w := w) F level p s cl θ holes _ frame
  obtain ⟨u, v, names, hv, ref⟩ :=
    use σ θ wet E s base clear ((cl.first θ 0).trans cl.base) first f x ht sings start
      centres det red
  have eq : u = deck (M * D) := by
    have same := hv s.start
    rw [v.initial] at same
    have := CompositeHeights.countable_cage w.S.C
    refine (w.M.F.unique_push _ _ ?_).unique same frame
    rw [← same]
    exact RingHom.ext fun z => (congrArg (markedAt wet θ 0) ((w.M.F.act u⁻¹).commutes z)).symm
  subst u
  unfold τ grade
  rw [visitGrade_labels (b := b) (w := w) F level size E s o.pos col M D]
  refine ⟨v, names, hv, ?_, ref⟩
  rw [cl.closed θ]
  exact frame

variable {F level size p E c o Q S N d col}

/-- Nominate once on the formal sheet. On any ray on which that sheet
evaluates to the chosen frame, the same lift works at every marking
of the endpoint. Keep both the annular test and the closed traversal
of the original table, in the coordinates of the smooth grade. -/
theorem Prescribed.on_ticket
    (pick : Prescribed (b := b) (w := w) F level size p E c o Q S N d col)
    (st : w.Stops) (order : Q.e = w.M.e) (ticket : w.M.MixedMarking w.U) :
    ∃ D : GL b.n ℤ_[2],
      w.M.F.push (deck D) (w.γ 0).1 = ticket.1 ∧
      w.M.F.push (deck D) (w.γ (Fin.last w.r.n)).1 = ticket.1 ∧
    ∀ {σ : qbar →+* ℂ}
      (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))
      {k R : ℝ} (_cl : Cleared wet k R) (θ : Circle) (m : C.W.Mark),
      (∀ f, Puiseux.eval σ (Q.tint S (pair 1 θ) ∘ cuspSlot)
        ((TateSeeds.fibre w.U).run (ticket.1 f)) = F.frame n m (level.read f)) →
    ∀ {t : T} (s : HyperbolicMarking P t) (e : C.W.loc m = C.W.loc (p.mark s.atMark))
      (f : Z → ℂ) (x : P.Y), P.base x = t → c.Sings f x →
      P.z x = σ (w.M.q w.S.c) + 1 →
      (∀ j, j ≠ 0 → j ≠ Fin.last w.r.n →
        σ (w.M.q (w.r.centre j)) = o.coord (P.z x) (P.aux (P.base x)) f j) →
      c.mat.det.natAbs ≤ N → Reduces b.n N d → ∀ {N' : ℕ}, E.Plays N' →
      let table := sheetTable (b := b) (w := w) F level size o.pos col
      let rows := Rows.ofTable (w := w) table o.inside
      let z := visitGrade (b := b) E s (I.trZ m (p.mark s.atMark) (C.W.dock e)) D
      z.Regular ∧ Nonempty (w.Rim Q S σ rows.ρ rows.shear d) ∧
      ∀ {a : ThermalData k} {temp : Therm} (W : GridW a temp) {ε M : ℝ} {L h : ℕ},
      P.Punctured → PairingBounds b z.B W R ε h → w.S.C.holes.card ≤ h →
      1 ≤ w.C → (w.C : ℝ) ≤ R → 2*w.r.n+1 ≤ L →
      (∀ y ∈ P.landing, P.base y = t →
        ∀ i, FrameBound (E.B y) (E.F y) (B.gen.note (c.name i) y) M) →
      radius b.I temp.width M ≤ R →
      Nonempty (w.Shifted (b := b) (markedAt wet θ) rows.ρ rows.shear
        (HodgeState.labels z b.R).toEquiv W z.B z.F R ε L) := by
  obtain ⟨D, first, last, read⟩ := ticket_shift (b := b) (w := w) F level st ticket
  refine ⟨D, first, last, ?_⟩
  intro σ wet k R cl θ m eval t s e f x ht sings start centres det red N' plays table rows z
  have hit : w.M.F.push (deck D) (markedAt wet θ 0) =
      (F.frame n m).toRingHom.comp level.read.toRingHom :=
    RingHom.ext fun g => (read wet θ g).trans (eval g)
  have dock := atFrame_dock (b := b) (w := w) (F := F) (level := level)
    (m := m) (y := p.mark s.atMark) (D := D) hit e
  obtain ⟨v, names, -, -, ref, -, -, -⟩ :=
    pick wet cl θ s (C.W.dock e) D dock f x ht sings start centres det red
  refine ⟨visitGrade_regular (b := b) E s plays _ D, ?_, ?_⟩
  · exact w.rim_of_stops wet (fun φ j => ⟨cl.first φ j, cl.fixed φ j⟩)
      (fun φ => w.first_radius st.start st.arc Q order S σ φ (wet φ))
      st.mid st.loop cl.small cl.clear cl.apart rows.main rows.row rows.ρ rows.pages
      ref.A ref.τ ref.det ref.size ref.rows ref.m (ref.base.trans cl.base.symm)
      ref.y rows.pos st.long ref.back (by rw [cl.base]; exact ref.start) ref.short
      (by rw [cl.base]; exact ref.coords) rows.first rows.last rows.inside rows.skip ref.read
  · intro a temp W ε M L h punctured cost holes jets sizeC len frames large
    refine v.shifted st cl punctured plays cost holes jets sizeC len ?_ large
    rw [names]
    exact frames

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
end
