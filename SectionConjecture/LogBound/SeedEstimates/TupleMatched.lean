import SectionConjecture.LogBound.GeneratingLine.TargetPair
import SectionConjecture.LogBound.SeedEstimates.TupleIssued
import SectionConjecture.LogBound.SeedEstimates.MatchedShift

/-!
# The issued tensor comparison at the reference feet

Trwindow 92–116, trmark 155–220 and trcal 114–189. Use the
lifted target at both ends of the stationary comparison. The series
still starts at the prescribed expansion point. The single integral
change is undone before returning the visits of the measured grade.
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

local instance tupleMatchedDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I]
    {O : VariationTuple} {A₀ : TensorPresentation O I} {J : Hall} {D : Cage J}
    {b : TupleIndex O → J.A} {ports : ∀ j, Pass D.W (O.U j)}
    {hc : D.cusp} {R : Type} [CommRing R] [Algebra R[X] J.A] {ev : J.A →+* R}
    {Z : Set (TupleIndex O → ℂ)} {r δ : ℝ} {χ : R →+* ℂ}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {letters : w.Letters}
    {α : letters.Program} {wet : w.Wet} {n : ℕ} [IsDomain w.S.A]
    {levels : ∀ k : ℕ, Torsor D.W.A (GL I (ZMod (2 ^ k)))}
    (full : ∀ k, LevelTorsors.IsFrameTorsor (composite_integral A₀ ports).onAnchorZ k (levels k))
    {k cost speed ε : ℝ} {fuel : ThermalData k} {temp : Therm}
    {W₀ : GridW fuel temp} {N : ℕ}

local notation "L₀" => TensorBand.mk (FI.of I) K

open ShearCalibration Wire Wire.Letters Wire.ReferenceFeet SAV AV Vertical

/-- The horizontal equations use the chart of the issued tuple,
including every repeated occurrence and every fixed slope. -/
def ReadsTuple (O : VariationTuple) (b : TupleIndex O → J.A) (χ : R →+* ℂ) : Prop :=
  ∃ base slope : ∀ j, (O.t j).ι → R,
    (∀ j k, b ⟨j,some k⟩ =
      algebraMap R[X] J.A (Polynomial.C (base j k) + X * Polynomial.C (slope j k))) ∧
    (∀ j k, χ (base j k) = (O.a j).b k) ∧
    (∀ j k, χ (slope j k) = (O.a j).slope k)

set_option maxHeartbeats 400000 in
/-- Combine the diagonal comparison with the arithmetic columns over
the very foot chosen by the reference neighbourhoods. -/
theorem TupleDisk.matched (A : TupleDisk b ports hc ev Z r δ ℓ.d) (hδ : 0 < δ)
    (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (U : CuspLine.DiskLift ev D b χ Z δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (arms : ReadsTuple O b χ)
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
    (hs : Real.exp (-ℓ.S true) ≤ δ) (ht : Real.exp (-ℓ.S false) ≤ min δ r)
    {Tag X₀ : Type} {T : Tag → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) I}
    {Stops : Tag → Type} (c₀ : ∀ j, ShearRoutes (B j).gen (Stops j))
    (o : ∀ j, ExcursionOrder (fun i => ((c₀ j).line i).n) w.r.n)
    (V : ∀ j, Set (T j)) (t : ∀ j, X₀ × ℂ → T j) (U₁ : Tag → Set (X₀ × ℂ))
    (f₀ : ∀ j, Stops j → w.S.A) (det : ℕ) (D₀ r₀ : ℝ) (point : Circle → X₀ × ℂ)
    (loc : ∀ j, T j → J.A →+* ℂ) (chart : ∀ j, Placement D (P j) (loc j))
    (G : ∀ j, ArchChart (B j)) (pairing : ∀ j y, (G j).B y = A₀.B)
    (flag : ∀ j y,
      (G j).F y = A₀.F (projected O ports ((chart j).mark y)))
    {N₀ : ℕ} (d₀ : GL I ℤ_[2]) (direct diag : Spin → Smooth I)
    (home : ∀ z, direct z = placed d₀ (diag z)) (rank : ∀ z, (direct z).B.L < N₀)
    (hits : ∀ x θ, ∃ s τ, Source.AtAngles ℓ x θ s τ ∧
      A₀.Hit (RingHom.id ℂ) s τ (diag (DiagramBounds.pair x θ)))
    (punctured : ∀ j, (P j).Punctured)
    (middle : ∀ i, i ≠ 0 → i ≠ Fin.last w.r.n → w.r.arc i = 0)
    (feet : ∀ x, AtFoot c₀ o (fun j y => (loc j y).comp face) V t U₁ w.r.centre
      α.pos f₀ det D₀ r₀ (point x) (Wire.foot wet x))
    (columns : ∀ x j, point x ∈ U₁ j → (loc j (t j (point x))).comp face = Wire.foot wet x →
      t j (point x) ∈ V j →
      ∃ F₁ : letters.Frames wet α x (B j) (t j (point x)),
        F₁.fr = (fun y => ((chosen full).frame n ((chart j).mark y)).toRingHom.comp read) ∧
        letters.Columns wet F₁ (c₀ j).name) :
    ∃ (d : GL I ℤ_[2]) (v : Spin → Smooth I),
      (∃ shift, Nomination full hc α face read deck (RingHom.id ℂ) (χ.comp ev) shift ∧
        reduceP K (d₀ * d) = α.down shift) ∧
      (∀ z, (v z).Regular ∧ (v z).B.L < N₀) ∧
      (∀ z, dist (recenter (direct z) W₀ K) (recenter (v z) W₀ K) ≤ 4 * Real.exp (-k/4)) ∧
      letters.OnReserved wet (c := c₀) G (placed d ∘ v)
        (fun z => (HodgeState.labels (placed d (v z)) K).toEquiv) V det D₀ r₀ := by
  obtain ⟨base, slope, hb, hbase, hslope⟩ := arms
  obtain ⟨shift, src, run⟩ := A.issued (A₀ := A₀) (wet := wet) (φ := RingHom.id ℂ)
    full hδ hev U fixed U fixed rfl base slope hb hbase hslope room u face surj axis
    p pass q b₀ cont coords zero one start move end_eq centre arc cusp line line_base
    coord at_cusp read hread deck faithful push size down grid hk small hc₁ rate hr time hs ht
  obtain ⟨d, reduced, v, reg, cost, visits⟩ := Wire.ReferenceFeet.matched V t U₁ W₀ wet α c₀ o
    (fun j y => (loc j y).comp face) f₀ det D₀ r₀ point shift G
    (fun j y => ((chosen full).frame n ((chart j).mark y)).toRingHom.comp read)
    d₀ direct diag home rank punctured middle feet columns (by
      intro x j _ atFoot _ θ
      obtain ⟨s, τ, angles, f, hv⟩ := hits x θ
      rw [hv]
      exact run angles f (chart j) atFoot (G j) (pairing j) (flag j))
  exact ⟨d, v, ⟨shift, src, reduced⟩, reg, cost, visits⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
