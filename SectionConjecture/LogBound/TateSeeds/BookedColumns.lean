import SectionConjecture.LogBound.TateSeeds.TateTickets
import SectionConjecture.LogBound.SeedEstimates.SystemNotes

/-!
# Choose the arithmetic columns before the scalar visit

Trmark 164–220 and trcal 194–258. On the cusp route the whole
auxiliary sheet can be read at the algebraic centre. Use the full
frame there, then reduce its column to the requested digit length.
The same columns work for the ordered visit and its reference at
every embedding. Only the comparison at an auxiliary lift is needed.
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
open LocalSplitting BoundaryCosts.Physical ShearCalibration MarkedSystems DigitWindows
open scoped Grid Alphabet UpperHalfPlane Classical

variable {b : TensorBand} {w : CuspRoute Unit}
    {H : Hall} {C : Cage H} {X : ArithmeticSystem 2 C.W b.n} {I : X.Integral}
    (F : ArithmeticSystem.TorsorFrame I) {n : ℕ}
    (level : TableLevel w.M C (F.T n)) (size : b.R.len ≤ n)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} (a : P.Y → C.W.Mark)
    (B : MarkedBlock P b.n) {σ : qbar →+* ℂ} {t : T} {s : HyperbolicMarking P t}

/-- The point on the original full cover, in the coordinates of
the arithmetic system used to choose the notes. -/
def levelPoint {j : Fin (w.r.n + 1)} (zero : w.r.arc j = 0) : F.T n →+* qbar :=
  (auxPoint zero).comp level.read.symm.toRingHom

theorem levelPoint_read {j : Fin (w.r.n + 1)} (zero : w.r.arc j = 0) :
    (levelPoint (b := b) (w := w) F level zero).comp level.read.toRingHom = auxPoint zero := by
  apply RingHom.ext
  intro f
  exact congrArg (auxPoint zero) (level.read.symm_apply_apply f)

/-- Match a lifted auxiliary evaluation to the arithmetic sheet, without
needing an analytic convergence hypothesis on the rest of the route. -/
theorem push_at_stop (m : MarkedLine w.M s.p b) (base : m.base = σ.comp w.M.q)
    {j : Fin (w.r.n + 1)} (zero : w.r.arc j = 0) {z : ℍ}
    (coord : (s.p z).val = σ (w.M.q (w.r.centre j))) :
    ∃! g, w.M.F.push g (m.β z) = σ.comp (auxPoint zero) := by
  have fixed : (auxPoint zero).comp (Jet.origin w.S.C w.M.F) = w.M.q := by
    apply RingHom.ext
    intro f
    change ((w.γ j).1 (algebraMap w.S.C.B w.M.F.A
      (algebraMap w.S.A w.S.C.B f))).coeff 0 = _
    rw [(w.γ j).2.base, baseSeries_coeff_zero]
  have atStop : auxPoint zero (Jet.coord w.S.C w.M.F) = w.M.q (w.r.centre j) := by
    change ((w.γ j).1 (algebraMap w.S.C.B w.M.F.A w.S.C.w)).coeff 0 = _
    rw [(w.γ j).2.line, vertexLine, zero, Polynomial.eval₂_zero, add_zero,
      baseSeries_coeff_zero]
  refine PadicMatch.existsUnique_push_eq w.M (fun f => ?_) ?_
  · exact RingHom.congr_fun ((m.fixed z).trans (base.trans
      (congrArg (fun k => σ.comp k) fixed.symm))) f
  · exact (m.coord z).trans (coord.trans (congrArg σ atStop.symm))

private theorem at_frame {j : Fin (w.r.n + 1)} (zero : w.r.arc j = 0)
    {y : C.W.Mark} {δ : w.M.F.A →+* ℂ} {u g : w.M.G}
    (sheet : w.M.F.push g δ = σ.comp (auxPoint zero))
    (frame : w.M.F.push u δ = (F.frame n y).toRingHom.comp level.read.toRingHom) :
    (F.T n).push (level.deck.symm (u * g⁻¹)) (σ.comp (levelPoint (b := b) (w := w) F level zero)) =
      (F.frame n y).toRingHom := by
  rw [← RingHom.cancel_right (f := level.read.toRingHom) level.read.surjective,
    ← level.push, level.deck.apply_symm_apply, RingHom.comp_assoc, levelPoint_read,
    ← sheet, ← Torsor.push_mul, inv_mul_cancel_right, frame]

private theorem read_low (g : w.M.G) (v : b.n → ZMod (2 ^ n)) (z : b.n → ℤ)
    (read : (level.deck.symm g).val *ᵥ v = fun j => (z j : ZMod (2 ^ n))) :
    ((level.down size) g).val *ᵥ
        (fun j => ZMod.castHom (pow_dvd_pow 2 size) (Word b.R) (v j)) =
      fun j => (z j : Word b.R) := by
  let ρ := ZMod.castHom (pow_dvd_pow 2 size) (Word b.R)
  funext j
  exact ((ρ.map_mulVec (level.deck.symm g).val v j).symm.trans
    (congrArg ρ (congrFun read j))).trans (map_intCast ρ _)

variable (pos : b.n ↪ Fin w.r.n) (zero : ∀ i, w.r.arc (pos i).succ = 0)
    (name : b.n → B.gen.Name)

/-- At any lift of the auxiliary point the same finite table reads all
its names. The full deck change to the analytic frame can be arbitrary.
The column choice does not depend on that change. -/
theorem arithmetic_columns (move : RootedSweep.LandsNaturally X a B) :
    ∃ col : b.n → b.n → Word b.R,
      ∀ (σ : qbar →+* ℂ) {t : T} (s : HyperbolicMarking P t) (m : MarkedLine w.M s.p b),
      m.base = σ.comp w.M.q →
      (∀ i, σ (w.M.q (w.r.centre (pos i).succ)) = P.aux t) →
      ∀ u : w.M.G, (∃ z, (s.p z).val = P.aux t ∧
        w.M.F.push u (m.β z) =
          (F.frame n (a (s.loft.mark z))).toRingHom.comp level.read.toRingHom) →
      ∃ z, ∀ i, ∃ g, w.M.F.push g (m.β z) = σ.comp (auxPoint (zero i)) ∧
        (level.down size u * (level.down size g)⁻¹).val *ᵥ col i =
          fun j => (B.gen.note (name i) (s.loft.mark z) j : Word b.R) := by
  let : Countable qbar := show (qbar : Set ℂ).Countable from
    (Algebraic.countable ℚ ℂ).mono (fun _ h => mem_algebraicClosure_iff.mp h)
  obtain ⟨v, hv⟩ := RootedSweep.landing_columns F a B move (K := qbar)
  let p := fun i => levelPoint (b := b) (w := w) F level (zero i)
  let ρ := ZMod.castHom (pow_dvd_pow 2 size) (Word b.R)
  refine ⟨fun i j => ρ (v n (p i) (name i) j), ?_⟩
  intro σ t s m base centres u sample
  obtain ⟨z, hz, frame⟩ := sample
  have lands : s.loft.mark z ∈ P.landing := by
    change P.z _ = P.aux _
    rw [s.loft.base, s.loft.coord, hz]
  refine ⟨z, fun i => ?_⟩
  obtain ⟨g, hg, -⟩ := push_at_stop (w := w) (s := s) m base (zero i) (hz.trans (centres i).symm)
  refine ⟨g, hg, ?_⟩
  have hb := at_frame (b := b) (w := w) F level (zero i) hg frame
  have he := hv n (p i) σ _ lands _ hb (name i)
  rw [← map_inv, ← map_mul]
  exact read_low (b := b) (w := w) F level size (u * g⁻¹) (v n (p i) (name i)) _ he

variable {Q : Pool} {S : Bool → ℝ} {Z : Type} {D d : ℕ}

private theorem auxiliary_coord (c : ShearRoutes B.gen Z)
    (o : ExcursionOrder (fun i => (c.line i).n) w.r.n)
    (i : b.n) (f : Z → ℂ) (q z : ℂ) :
    o.coord q z f (o.pos i).succ = z := by
  rw [ExcursionOrder.coord, o.tip, ExcursionOrder.read_stop, (c.line i).last]
  · rfl
  · intro j
    rw [(c.line j).start]
    rfl

variable {loc : T → H.A →+* ℂ} (p : HallFrames.Placement C P loc)
    (betti : ∀ x y q, GeneralLinearGroup.map (algebraMap ℤ ℚ) (B.change x y q) =
      X.shift (p.mark x) (p.mark y) (p.mark_eq x y q))

set_option maxHeartbeats 400000 in
include betti in
/-- Build the marked line on the original frame torsor. The shift is
forced by the sheet at the starting lift. At the auxiliary section the
same shift then works for all names and for every lift. -/
theorem placed_line (s : HyperbolicMarking P t)
    (base : (loc t).comp level.base.toRingHom = σ.comp w.M.q)
    (holes : ∀ z : ℂ, z ∈ P.U t ↔ ∀ h ∈ w.S.C.holes, z ≠ σ (w.M.q h))
    (δ : w.M.F.A →+* ℂ) (fixed : δ.comp (Jet.origin w.S.C w.M.F) = σ.comp w.M.q)
    (start : δ (Jet.coord w.S.C w.M.F) = (s.p s.start).val) :
    let main := (ccontra (Word b.R)).comp (level.down size)
    ∃ (u : w.M.G) (m : MarkedLine w.M s.p b),
      m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B) ∧
      (∀ g, main g = (main u)⁻¹ * m.action g * main u) ∧
      w.C = m.C ∧ m.β s.start = δ ∧ m.base = σ.comp w.M.q ∧
      ∀ z, w.M.F.push u (m.β z) =
        (F.frame n (p.mark (s.loft.mark z))).toRingHom.comp level.read.toRingHom := by
  intro main
  let fr (z : ℍ) :=
    (F.frame n (p.mark (s.loft.mark z))).toRingHom.comp level.read.toRingHom
  have hb (z : ℍ) : (fr z).comp (Jet.origin w.S.C w.M.F) = σ.comp w.M.q := by
    apply RingHom.ext
    intro f
    change F.frame n (p.mark (s.loft.mark z)) (level.read (Jet.origin w.S.C w.M.F f)) = _
    rw [level.origin]
    refine ((F.frame n (p.mark (s.loft.mark z))).commutes
      (algebraMap H.A C.B (level.base f))).trans ((p.base _ _).trans ?_)
    rw [s.loft.base]
    exact RingHom.congr_fun base f
  have hw (z : ℍ) : fr z (Jet.coord w.S.C w.M.F) = (s.p z).val := by
    change F.frame n (p.mark (s.loft.mark z)) (level.read (Jet.coord w.S.C w.M.F)) = _
    rw [level.axis]
    exact ((F.frame n (p.mark (s.loft.mark z))).commutes C.w).trans
      ((p.val _).trans (s.loft.coord z))
  obtain ⟨u, hu, -⟩ := PadicMatch.existsUnique_push_eq w.M (y := δ) (z := fr s.start)
    (fun f => RingHom.congr_fun (fixed.trans (hb s.start).symm) f)
    (start.trans (hw s.start).symm)
  let turn : GL b.n ℤ →* w.M.G :=
    level.deck.toMonoidHom.comp (GeneralLinearGroup.map (Int.castRingHom _))
  have move (γ : SurfaceMetric.deck s.p) (z : ℍ) :
      w.M.F.push (turn (s.mon B γ)) (fr z) = fr (γ.val z) := by
    rw [s.mon_eq B γ z]
    change w.M.F.push (level.deck (GeneralLinearGroup.map (Int.castRingHom _)
      (B.change _ _ (s.co_deck γ z))))
        ((F.frame n (p.mark (s.loft.mark z))).toRingHom.comp level.read.toRingHom) = _
    rw [level.push]
    exact congrArg (fun y : (F.T n).A →+* ℂ => y.comp level.read.toRingHom)
      (HallFrames.change F n _ _ _ _ (betti _ _ (s.co_deck γ z)))
  let m : MarkedLine w.M s.p b := {
    cover := s.fleet
    base := σ.comp w.M.q
    δ := (MulAut.conj u⁻¹).toMonoidHom.comp (turn.comp (s.mon B))
    β := fun z => w.M.F.push u⁻¹ (fr z)
    act := by
      intro γ z
      change w.M.F.push (u⁻¹ * turn (s.mon B γ) * (u⁻¹)⁻¹)
        (w.M.F.push u⁻¹ (fr z)) = w.M.F.push u⁻¹ _
      rw [← Torsor.push_mul, inv_mul_cancel_right, Torsor.push_mul, move]
    fixed := by
      intro z
      ext f
      change fr z (w.M.F.act (u⁻¹)⁻¹
        (algebraMap w.S.C.B w.M.F.A (algebraMap w.S.A w.S.C.B f))) = _
      rw [AlgEquiv.commutes]
      exact RingHom.congr_fun (hb z) f
    coord := by
      intro z
      rw [Torsor.push_apply, Jet.coord, AlgEquiv.commutes]
      exact hw z
    holes := holes
    cont := by
      intro f
      simp only [Torsor.push_apply]
      exact ((F.continuous_frame n (level.read (w.M.F.act (u⁻¹)⁻¹ f))).comp
        p.mark.continuous).comp s.loft.continuous
    action := (MulAut.conj (main u)).toMonoidHom.comp main
    C := w.C }
  refine ⟨u, m, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · ext γ : 1
    change main u * main (u⁻¹ * turn (s.mon B γ) * (u⁻¹)⁻¹) * (main u)⁻¹ = _
    rw [inv_inv, map_mul, map_mul, map_inv, mul_assoc (main u)⁻¹,
      mul_inv_cancel_left, mul_inv_cancel_right]
    have red (g : GL b.n ℤ) : level.down size (turn g) =
        GeneralLinearGroup.map (Int.castRingHom _) g := by
      change ((level.down size).comp level.deck.toMonoidHom)
        (GeneralLinearGroup.map (Int.castRingHom _) g) = _
      rw [level.reduce]
      ext i j
      simp [LevelTorsors.reduce, GeneralLinearGroup.map_apply]
    change ccontra (Word b.R) (level.down size (turn (s.mon B γ))) = _
    rw [red]
    exact ccontra_map (A := Word b.R) (Int.castRingHom (Word b.R))
      (fun i z => by simp) (s.mon B γ)
  · intro g
    change main g = (main u)⁻¹ * (main u * main g * (main u)⁻¹) * main u
    group
  · change w.M.F.push u⁻¹ (fr s.start) = _
    rw [← hu, ← Torsor.push_mul, inv_mul_cancel, Torsor.push_one]
  · intro z
    change w.M.F.push u (w.M.F.push u⁻¹ (fr z)) = _
    rw [← Torsor.push_mul, mul_inv_cancel, Torsor.push_one]

set_option maxHeartbeats 400000 in
include betti in
/-- Trcal 194–258. Choose the actual table before the embedding and phase.
The reference uses the ordered visit, its lifts and the determinant of the
prescribed shear routes. No column samples or marked line are required. -/
theorem booked_columns (move : RootedSweep.LandsNaturally X p.mark B)
    (c : ShearRoutes B.gen Z)
    (o : ExcursionOrder (fun i => (c.line i).n) w.r.n)
    (middle : ∀ i, w.r.arc (o.pos i).succ = 0) :
    ∃ col : b.n → b.n → Word b.R,
      let table := sheetTable (w := w) (b := b) F level size o.pos col
      let r := Rows.ofTable (w := w) table o.inside
      ∀ (σ : qbar →+* ℂ) (θ : Circle)
      (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))
      (E : ArchChart B) {t : T} (s : HyperbolicMarking P t),
      (loc t).comp level.base.toRingHom = σ.comp w.M.q →
      (∀ z : ℂ, z ∈ P.U t ↔ ∀ h ∈ w.S.C.holes, z ≠ σ (w.M.q h)) →
      (markedAt wet θ 0).comp (Jet.origin w.S.C w.M.F) = σ.comp w.M.q →
      markedAt wet θ 0 (Jet.coord w.S.C w.M.F) = (s.p s.start).val →
      ∀ (f : Z → ℂ) (x : P.Y), P.base x = t → c.Sings f x →
      P.z x = σ (w.M.q w.S.c) + 1 →
      (∀ j, j ≠ 0 → j ≠ Fin.last w.r.n →
        σ (w.M.q (w.r.centre j)) = o.coord (P.z x) (P.aux (P.base x)) f j) →
      c.mat.det.natAbs ≤ D → Reduces b.n D d →
      ∃ (u : w.M.G) (v : Visit r wet E s (table.main u) θ), v.name = c.name ∧
        (∀ z, w.M.F.push u (v.m.β z) =
          (F.frame n (p.mark (s.loft.mark z))).toRingHom.comp level.read.toRingHom) ∧
        ∃ ref : Reference r wet d, ref.τ = table.main u ∧ ref.y = v.y ∧
          ref.A.det.natAbs = c.mat.det.natAbs := by
  obtain ⟨col, hc⟩ := arithmetic_columns (b := b) (w := w) F level size p.mark B
    o.pos middle c.name move
  refine ⟨col, ?_⟩
  intro table r σ θ wet E t s base holes fixed first f x fibre sings start centres det rows
  obtain ⟨u, m, rep, action, count, initial, mb, frame⟩ :=
    placed_line (b := b) (w := w) F level size B p betti s base holes _ fixed first
  have aux (i : b.n) : σ (w.M.q (w.r.centre (o.pos i).succ)) = P.aux t := by
    rw [centres _ (Fin.succ_ne_zero _) (o.inside i), auxiliary_coord (w := w) B c, fibre]
  obtain ⟨z, hz⟩ := s.fleet.surj ⟨_, P.aux_mem_U _⟩
  obtain ⟨y, hy⟩ := hc σ s m mb aux u ⟨z, congrArg Subtype.val hz, frame z⟩
  obtain ⟨v, names, hm, ref⟩ := booked_of_table (w := w) table o.inside m
    (level.down size u) wet E rep action count initial mb c f x fibre sings start o rfl
    centres det rows middle (fun i => ⟨y, hy i⟩)
  refine ⟨u, v, names, ?_, ref⟩
  rw [hm]
  exact frame

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
