import SectionConjecture.LogBound.SeedEstimates.TupleMatched
import SectionConjecture.LogBound.SeedEstimates.OutputReset

/-!
# The central marking in the paid tuple comparison

Trmark 187–220 and 306–318, trwindow 92–116. Choose the change of
home from the nominated ticket before choosing the grades or reference
charts. Matching at those charts then gives both the price and the
finite change of labels for the same integral correction.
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

local instance tupleCentralDigit : Digit := ⟨2, Nat.prime_two⟩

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

set_option maxHeartbeats 400000 in
/-- The ticket, the central marking and the diagonal grade are chosen in
that order. Neither the shift nor the lift of the change of home needs
to be inferred from an unlabelled endpoint. -/
theorem TupleDisk.matched_central (A : TupleDisk b ports hc ev Z r δ ℓ.d) (hδ : 0 < δ)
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
    (hs : Real.exp (-ℓ.S true) ≤ δ) (ht : Real.exp (-ℓ.S false) ≤ min δ r) :
    ∃ (M : w.M.RoomLift w.U) (ticket : w.M.MixedMarking w.U) (shift : w.M.G),
      TraceCharts.FullRoom M.r ∧ RoomCap.Reads M.r ∧ ticket.1 = M.marking ∧
      w.M.F.push shift (w.γ 0).1 = ticket.1 ∧
    ∀ central : w.M.MixedMarking w.U,
    ∃ (h g : w.M.G) (d₀ : GL I ℤ_[2]),
      w.M.F.push h (w.γ 0).1 = central.1 ∧ w.M.F.push g central.1 = ticket.1 ∧
      shift = g * h ∧ reduceP K d₀ = α.down g ∧
      reduceP K d₀ * α.down h = α.down shift ∧
    ∀ diag : Spin → Smooth I, ∃ direct : Spin → Smooth I,
      (∀ z, direct z = placed d₀ (diag z) ∧ (direct z).B = (diag z).B ∧
        (direct z).F = (diag z).F ∧ ((diag z).Regular → (direct z).Regular)) ∧
    ∀ {N₀ : ℕ}, (∀ z, (diag z).B.L < N₀) →
    ∀ {Tag X₀ : Type} {T : Tag → Type} [∀ j, TopologicalSpace (T j)]
      {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) I}
      {Stops : Tag → Type} (c₀ : ∀ j, ShearRoutes (B j).gen (Stops j))
      (o : ∀ j, ExcursionOrder (fun i => ((c₀ j).line i).n) w.r.n)
      (V : ∀ j, Set (T j)) (t : ∀ j, X₀ × ℂ → T j) (U₁ : Tag → Set (X₀ × ℂ))
      (f₀ : ∀ j, Stops j → w.S.A) (det : ℕ) (D₀ r₀ : ℝ) (point : Circle → X₀ × ℂ)
      (loc : ∀ j, T j → J.A →+* ℂ) (chart : ∀ j, Placement D (P j) (loc j))
      (G : ∀ j, ArchChart (B j)) (pairing : ∀ j y, (G j).B y = A₀.B)
      (flag : ∀ j y,
        (G j).F y = A₀.F (projected O ports ((chart j).mark y)))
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
          letters.Columns wet F₁ (c₀ j).name),
    ∃ (d : GL I ℤ_[2]) (v : Spin → Smooth I),
      reduceP K (d₀ * d) = α.down shift ∧ reduceP K d = α.down h ∧
      (∀ {L : Type} [AddCommGroup L] (e : DigitWindows.CTag I K ≃+ L),
        (renameP K d).trans e = (DigitWindows.ccontraAdd _ (α.down h)).trans e) ∧
      (∀ z, (v z).Regular ∧ (v z).B.L < N₀) ∧
      (∀ z, dist (recenter (direct z) W₀ K) (recenter (v z) W₀ K) ≤ 4 * Real.exp (-k/4)) ∧
      letters.OnReserved wet (c := c₀) G (placed d ∘ v)
        (fun z => (HodgeState.labels (placed d (v z)) K).toEquiv) V det D₀ r₀ := by
  obtain ⟨base, slope, hb, hbase, hslope⟩ := arms
  obtain ⟨M, ticket, shift, whole, reads, nom, initial, run⟩ :=
    A.issued_ticket (A₀ := A₀) (wet := wet) (φ := RingHom.id ℂ)
      full hδ hev U fixed U fixed rfl base slope hb hbase hslope room u face surj axis
      p pass q b₀ cont coords zero one start move end_eq centre arc cusp line line_base
      coord at_cusp read hread deck faithful push size down grid hk small hc₁ rate hr time hs ht
  refine ⟨M, ticket, shift, whole, reads, nom, initial, ?_⟩
  intro central
  obtain ⟨h, g, d₀, first, second, factor, lift, total, _, grades, cancel⟩ :=
    α.central_comparison centre arc central ticket initial
  refine ⟨h, g, d₀, first, second, factor, lift, total, ?_⟩
  intro diag
  obtain ⟨direct, hd⟩ := grades diag
  refine ⟨direct, hd, ?_⟩
  intro N₀ rank Tag X₀ T inst P B Stops c₀ o V t U₁ f₀ det D₀ r₀ point loc chart G
    pairing flag hits punctured middle feet columns
  have bound (z) : (direct z).B.L < N₀ := by
    rw [(hd z).2.1]
    exact rank z
  obtain ⟨d, reduced, v, reg, price, visits⟩ := Wire.ReferenceFeet.matched V t U₁ W₀ wet α c₀ o
    (fun j y => (loc j y).comp face) f₀ det D₀ r₀ point shift G
    (fun j y => ((chosen full).frame n ((chart j).mark y)).toRingHom.comp read)
    d₀ direct diag (fun z => (hd z).1) bound punctured middle feet columns (by
      intro x j _ atFoot _ θ
      obtain ⟨s, τ, angles, f, hv⟩ := hits x θ
      rw [hv]
      exact run angles f (chart j) atFoot (G j) (pairing j) (flag j))
  obtain ⟨down₀, feed⟩ := cancel d reduced
  exact ⟨d, v, reduced, down₀, feed, reg, price, visits⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
