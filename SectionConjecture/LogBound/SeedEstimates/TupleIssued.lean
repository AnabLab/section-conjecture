import SectionConjecture.LogBound.SeedEstimates.TuplePaid
import SectionConjecture.LogBound.SeedEstimates.StationaryDisk
import SectionConjecture.LogBound.SeedEstimates.PassiveDisk
import SectionConjecture.LogBound.SeedEstimates.AtDisk

/-!
# One shift for all angles on the tensor disk

Trmark 155–220, trcal 87–102 and 114–189. Begin on the common
ordered component. Read both the stationary path and the actual
passive displacement in its window, then nominate the single
source. Only after this step do we ask for a pair of angles,
a chart over the foot or an identification of the column table.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid Groups
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds PuiseuxBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice HodgeState
open TraceCharts MarkedCharts LocalSplitting Specialize HallFrames RoomCap
open GeneratingLine Polynomial
open MovingGates Metric
open scoped Alphabet

local instance tupleIssuedDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I]
    {O : VariationTuple} {A₀ : TensorPresentation O I} {J : Hall} {D : Cage J}
    {b : TupleIndex O → J.A} {ports : ∀ j, Pass D.W (O.U j)}
    {hc : D.cusp} {R : Type} [CommRing R] [Algebra R[X] J.A] {ev : J.A →+* R}
    {Z : Set (TupleIndex O → ℂ)} {r δ : ℝ} {χ : R →+* ℂ}
    {φ : Move} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {letters : w.Letters}
    {α : letters.Program} {wet : w.Wet} {n : ℕ} [IsDomain w.S.A]
    {levels : ∀ k : ℕ, Torsor D.W.A (GL I (ZMod (2 ^ k)))}
    (full : ∀ k, LevelTorsors.IsFrameTorsor (composite_integral A₀ ports).onAnchorZ k (levels k))
    {k cost speed ε : ℝ} {fuel : ThermalData k} {temp : Therm}
    {W₀ : GridW fuel temp} {N : ℕ}

local notation "L₀" => TensorBand.mk (FI.of I) K

set_option maxHeartbeats 400000 in
/-- Keep the series chosen on the rooted edge. The same shift takes
the initial marking to its ticket and gives all the paid returns. -/
theorem TupleDisk.issued_ticket (A : TupleDisk b ports hc ev Z r δ ℓ.d) (hδ : 0 < δ)
    (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    {χ₀ : R →+* ℂ} (U₀ : CuspLine.DiskLift ev D b χ₀ Z δ)
    (fixed₀ : (χ₀.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (U : CuspLine.DiskLift ev D b χ Z δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (moved : φ.comp χ₀ = χ)
    (base slope : ∀ j, (O.t j).ι → R)
    (hb : ∀ j i, b ⟨j,some i⟩ = algebraMap R[X] J.A
      (Polynomial.C (base j i) + X * Polynomial.C (slope j i)))
    (hbase : ∀ j i, χ₀ (base j i) = (O.a j).b i)
    (hslope : ∀ j i, χ₀ (slope j i) = (O.a j).slope i)
    (room : w.Room) (u : Spin) (face : w.S.A →+* J.A) (surj : Function.Surjective face)
    (axis : face (w.U.u 0) = algebraMap R[X] J.A X)
    (p : Fin w.U.g → R)
    (pass : ∀ i : Fin w.U.g, face (w.U.u i.succ) = algebraMap R[X] J.A (Polynomial.C (p i)))
    (q : (Fin w.U.g → ℂ) → R →+* ℂ) (b₀ : Fin w.U.g → ℂ) {η : ℝ}
    (cont : ∀ a, ContinuousOn (fun z => q z a) (closedBall 0 η))
    (coords : ∀ z ∈ closedBall 0 η, ∀ i, q z (p i) = b₀ i + z i)
    {z₀ z₁ : Fin w.U.g → ℂ} (zero : z₀ ∈ closedBall 0 η) (one : z₁ ∈ closedBall 0 η)
    (start : ((q z₀).comp ev).comp face = σ.comp w.M.q)
    (move : ∀ i : Fin w.U.g, z₁ i = z₀ i + subPt w.s σ (w.palette u) (some i.succ))
    (end_eq : q z₁ = χ)
    (centre : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (cusp : w.S.c ∈ w.S.C.holes)
    (line : w.S.C.B →+* D.W.A)
    (line_base : ∀ a, line (algebraMap w.S.A w.S.C.B a) = algebraMap J.A D.B (face a))
    (coord : line w.S.C.w = D.w) (at_cusp : face w.S.c = 0)
    (read : w.M.F.A →+* levels n)
    (hread : read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap D.W.A (levels n)).comp line)
    (deck : GL I (ZMod (2 ^ n)) →* w.M.G) (faithful : Function.Injective deck)
    (push : ∀ g (v : levels n →+* ℂ),
      w.M.F.push (deck g) (v.comp read) = ((levels n).push g v).comp read)
    (size : K.len ≤ n) (down : α.down.comp deck = LevelTorsors.reduce size)
    (grid : PairingBounds (L₀) A₀.B W₀ speed ε N)
    (hk : 0 ≤ k) (small : Real.exp (-k / 4) ≤ 1/8)
    (hc₁ : 1 ≤ cost) (rate : speed ≤ cost) (hr : Real.exp (-k / 4) ≤ r)
    (time : ℓ.S false = cost * k)
    (hs : Real.exp (-ℓ.S true) ≤ δ) (ht : Real.exp (-ℓ.S false) ≤ min δ r) :
    ∃ (M : w.M.RoomLift w.U) (ticket : w.M.MixedMarking w.U) (shift : w.M.G),
      TraceCharts.FullRoom M.r ∧ RoomCap.Reads M.r ∧ ticket.1 = M.marking ∧
      w.M.F.push shift (w.γ 0).1 = ticket.1 ∧
      ∀ {x θ : Circle} {s τ : ℂ}, Source.AtAngles ℓ x θ s τ →
      ∀ (f : O.RayLift φ s τ)
        {T : Type} [TopologicalSpace T] {P : MarkedLines T}
        {B : MarkedBlock P I} {loc : T → J.A →+* ℂ} {t : T}
        (chart : Placement D P loc), (loc t).comp face = Wire.foot wet x →
      ∀ (G : ArchChart B), (∀ y, G.B y = A₀.B) →
        (∀ y, G.F y = A₀.F (projected O ports (chart.mark y))) →
        ∃ v : Smooth I, v.Regular ∧ v.B = A₀.B ∧
          dist (recenter (A₀.value f) W₀ K) (recenter v W₀ K) ≤ 4 * Real.exp (-k / 4) ∧
          ∀ F₁ : letters.Frames wet α x B t,
            F₁.fr = (fun y => ((chosen full).frame n (chart.mark y)).toRingHom.comp read) →
            letters.Return wet shift F₁ G θ v := by
  obtain ⟨τ₀, f₀, hs₀, ht₀, hz₀, clear₀, cap₀, y₀, p₀, point, src⟩ :=
    A.start ((Real.exp_pos _).trans_le hr) hδ U₀ fixed₀ base slope hb hbase hslope
  let h := U₀.path hc ℓ.d hs₀ ht₀
  have moved' : φ.comp h.x = χ.comp ev := by
    rw [U₀.path_start, ← RingHom.comp_assoc, moved]
  obtain ⟨origin, mark, π, continuous, begin_eq, last, inside⟩ :=
    passive_disk w room u face hev axis p pass q b₀ cont coords zero one start move
  rw [end_eq] at last mark
  obtain ⟨C, M, d, ho, hy, hm, hl, he, _, nom, shift, whole, reads, run⟩ :=
    Source.rooted_return hc full h.runs face moved' A₀ n α centre arc cusp line line_base
      coord at_cusp read hread deck faithful push size down p₀ y₀ point (fun j => (A.A j).sq)
      cap₀ π continuous begin_eq last
  specialize run (inside M whole reads d.shift shift)
  have startMark : d.o.mark = projected O ports d.y₀ := by
    rw [ho, hy]
    exact src
  refine ⟨M, d.nom, d.shift, whole, reads, nom, d.initial_shift, ?_⟩
  intro x θ s τ angles f T inst P B loc t chart foot G pair flag
  have small_s := angles.radii.1.trans_le hs
  obtain ⟨small_τ, hz⟩ := le_min_iff.mp (angles.radii.2.trans_le ht)
  obtain ⟨tip, args, path, conv⟩ := d.at_disk face surj line line_base hm (by rw [he]; exact hread)
    run whole reads shift room U axis origin p u pass mark angles small_s small_τ wet (loc t) foot
  have radius : ‖Puiseux.q τ‖ = Real.exp (-cost * k) := by
    rw [angles.radii.2, time, neg_mul]
  rw [← he]
  exact d.tuple_paid full A h.runs moved' p₀ clear₀ hz₀ cap₀ M face ho startMark hm hl run
    U fixed base slope hb
    (fun j i => (RingHom.congr_fun moved.symm _).trans (congrArg φ (hbase j i)))
    (fun j i => (RingHom.congr_fun moved.symm _).trans (congrArg φ (hslope j i)))
    angles f small_s small_τ hz args path conv chart tip G pair flag
    grid hk small hc₁ rate hr radius

set_option maxHeartbeats 400000 in
/-- No formal series, convergence, lifted root or marked endpoint is
an input. The conclusion works in every chart admitting the same foot
and supplying the pairing, flag and original finite-level frame. -/
theorem TupleDisk.issued (A : TupleDisk b ports hc ev Z r δ ℓ.d) (hδ : 0 < δ)
    (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    {χ₀ : R →+* ℂ} (U₀ : CuspLine.DiskLift ev D b χ₀ Z δ)
    (fixed₀ : (χ₀.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (U : CuspLine.DiskLift ev D b χ Z δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (moved : φ.comp χ₀ = χ)
    (base slope : ∀ j, (O.t j).ι → R)
    (hb : ∀ j i, b ⟨j,some i⟩ = algebraMap R[X] J.A
      (Polynomial.C (base j i) + X * Polynomial.C (slope j i)))
    (hbase : ∀ j i, χ₀ (base j i) = (O.a j).b i)
    (hslope : ∀ j i, χ₀ (slope j i) = (O.a j).slope i)
    (room : w.Room) (u : Spin) (face : w.S.A →+* J.A) (surj : Function.Surjective face)
    (axis : face (w.U.u 0) = algebraMap R[X] J.A X)
    (p : Fin w.U.g → R)
    (pass : ∀ i : Fin w.U.g, face (w.U.u i.succ) = algebraMap R[X] J.A (Polynomial.C (p i)))
    (q : (Fin w.U.g → ℂ) → R →+* ℂ) (b₀ : Fin w.U.g → ℂ) {η : ℝ}
    (cont : ∀ a, ContinuousOn (fun z => q z a) (closedBall 0 η))
    (coords : ∀ z ∈ closedBall 0 η, ∀ i, q z (p i) = b₀ i + z i)
    {z₀ z₁ : Fin w.U.g → ℂ} (zero : z₀ ∈ closedBall 0 η) (one : z₁ ∈ closedBall 0 η)
    (start : ((q z₀).comp ev).comp face = σ.comp w.M.q)
    (move : ∀ i : Fin w.U.g, z₁ i = z₀ i + subPt w.s σ (w.palette u) (some i.succ))
    (end_eq : q z₁ = χ)
    (centre : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (cusp : w.S.c ∈ w.S.C.holes)
    (line : w.S.C.B →+* D.W.A)
    (line_base : ∀ a, line (algebraMap w.S.A w.S.C.B a) = algebraMap J.A D.B (face a))
    (coord : line w.S.C.w = D.w) (at_cusp : face w.S.c = 0)
    (read : w.M.F.A →+* levels n)
    (hread : read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap D.W.A (levels n)).comp line)
    (deck : GL I (ZMod (2 ^ n)) →* w.M.G) (faithful : Function.Injective deck)
    (push : ∀ g (v : levels n →+* ℂ),
      w.M.F.push (deck g) (v.comp read) = ((levels n).push g v).comp read)
    (size : K.len ≤ n) (down : α.down.comp deck = LevelTorsors.reduce size)
    (grid : PairingBounds (L₀) A₀.B W₀ speed ε N)
    (hk : 0 ≤ k) (small : Real.exp (-k / 4) ≤ 1/8)
    (hc₁ : 1 ≤ cost) (rate : speed ≤ cost) (hr : Real.exp (-k / 4) ≤ r)
    (time : ℓ.S false = cost * k)
    (hs : Real.exp (-ℓ.S true) ≤ δ) (ht : Real.exp (-ℓ.S false) ≤ min δ r) :
    ∃ shift : w.M.G,
      ∀ {x θ : Circle} {s τ : ℂ}, Source.AtAngles ℓ x θ s τ →
      ∀ (f : O.RayLift φ s τ)
        {T : Type} [TopologicalSpace T] {P : MarkedLines T}
        {B : MarkedBlock P I} {loc : T → J.A →+* ℂ} {t : T}
        (chart : Placement D P loc), (loc t).comp face = Wire.foot wet x →
      ∀ (G : ArchChart B), (∀ y, G.B y = A₀.B) →
        (∀ y, G.F y = A₀.F (projected O ports (chart.mark y))) →
        ∃ v : Smooth I, v.Regular ∧ v.B = A₀.B ∧
          dist (recenter (A₀.value f) W₀ K) (recenter v W₀ K) ≤ 4 * Real.exp (-k / 4) ∧
          ∀ F₁ : letters.Frames wet α x B t,
            F₁.fr = (fun y => ((chosen full).frame n (chart.mark y)).toRingHom.comp read) →
            letters.Return wet shift F₁ G θ v := by
  obtain ⟨_, _, shift, _, _, _, _, run⟩ :=
    A.issued_ticket (A₀ := A₀) (wet := wet) (φ := φ) full hδ hev U₀ fixed₀ U fixed moved
      base slope hb hbase hslope room u face surj axis p pass q b₀ cont coords zero one
      start move end_eq centre arc cusp line line_base coord at_cusp read hread deck faithful
      push size down grid hk small hc₁ rate hr time hs ht
  exact ⟨shift, run⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
