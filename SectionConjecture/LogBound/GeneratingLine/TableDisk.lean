import SectionConjecture.LogBound.GeneratingLine.TableColumns

/-!
# Pay on the disk with the issued letters

Trmark 155–220 and trcal 114–189 and 238–258. Choose the algebraic
notes on the marked generating line. Every occurrence of that chart
in the finite family may use a different excursion order. Its positions
refer to the same columns read at the issued finite level.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration RootedSweep MarkedCharts HallFrames
open SectionConjecture.LogBound.LegendreBlock

local instance tableDiskDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Tangent.Current] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {Y : Availability.HodgeEstimate I} {m : ℕ} {J : Hall}
    {L : IntermediateField ℚ ℂ} {e v : Option Y.ι ⊕ Option Y.ι → L}
    {Q : Formula e v} {C : Cage J} {hF : L ≤ J.E}
    {b : Option Y.ι ⊕ Option Y.ι → J.A} (d : Projections Y.B C Q b hF)
    (span : d.Everywhere Y.V.toArithmeticSystem) (good : Y.Good m)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    (p : Placement C P (fun t => (π t).toRingHom))
    {integral : (Diagonal.system Y.V d.left d.right).Integral}
    {levels : ∀ n : ℕ, Torsor C.W.A (GL (I × I) (ZMod (2 ^ n)))}
    (tower : ∀ n, LevelTorsors.IsFrameTorsor integral.onAnchorZ n (levels n))
    (cusp : C.cusp) (large : C.large)

local notation "A" => diagonal_of_section p good.periodVariation d.agree
local notation "B₀" => Diagonal.marked (A) (And.right (And.right (span p)))
local notation "G" => Diagonal.chart (A) (And.right (And.right (span p)))
local notation "M" => p.block (chosen tower) (B₀) cusp large

open ArchSlice DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet

open Transport.Transit PuiseuxBounds TraceCharts LocalSplitting RoomCap
open ShearCalibration Wire Wire.ReferenceFeet SAV AV Vertical Polynomial Metric HodgeState
open LetterTable

variable (cov : IsCoveringMap π) (β : J.A →+* qbar)

/-- Choose before the band, the level, the embedding or the wire. -/
def tableNotes : (M).Notes :=
  (table_columns d span good p tower cusp large cov β).choose

variable {R : Type} [CommRing R] [Algebra R[X] J.A] {ev : J.A →+* R}
    {Z : Set (Option Y.ι ⊕ Option Y.ι → ℂ)} {r δ : ℝ} {χ : R →+* ℂ}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of (I × I), K⟩ ℓ σ} {wet : w.Wet} {n : ℕ} [IsDomain w.S.A]
    {k cost speed ε : ℝ} {fuel : ThermalData k} {temp : Therm}
    {W₀ : GridW fuel temp} {N : ℕ}
    {a₁ a₂ : Arc Y.B} {m₀ : ℕ} (ready : Y.flower.Ready m₀)
    (a : TableLevel w.M C (levels n)) (size : K.len ≤ n)
    (pos : I × I ↪ Fin w.r.n) (flat : ∀ i, w.r.arc (pos i).succ = 0)

local notation "V₀" => TensorPresentation.tensor (SeedFamily.Ready.side ready a₁)
  (TensorPresentation.dual (SeedFamily.Ready.side ready a₂))
local notation "R₀" => table w a size pos flat (tableNotes d span good p tower cusp large cov β n)

set_option maxHeartbeats 400000 in
theorem table_matched (disk : DiskArms (F := Y.flower) a₁ a₂ d cusp ev Z r δ ℓ.d)
    (hδ : 0 < δ)
    (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (U : CuspLine.DiskLift ev C b χ Z δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (arms : ReadsArms (F := Y.flower) a₁ a₂ b χ)
    (room : w.Room) (u : Spin)
    (origin : β.comp a.base.toRingHom = w.M.q)
    (ordinary : ∀ i, a.base (w.r.centre (pos i).succ) = C.aux)
    (axis : a.base (w.U.u 0) = algebraMap R[X] J.A X)
    (h : Fin w.U.g → R)
    (pass : ∀ i : Fin w.U.g, a.base (w.U.u i.succ) = algebraMap R[X] J.A (Polynomial.C (h i)))
    (q : (Fin w.U.g → ℂ) → R →+* ℂ) (b₀ : Fin w.U.g → ℂ) {η : ℝ}
    (cont : ∀ a, ContinuousOn (fun z => q z a) (closedBall 0 η))
    (coords : ∀ z ∈ closedBall 0 η, ∀ i, q z (h i) = b₀ i + z i)
    {z₀ z₁ : Fin w.U.g → ℂ} (zero : z₀ ∈ closedBall 0 η) (one : z₁ ∈ closedBall 0 η)
    (start : ((q z₀).comp ev).comp a.base.toRingHom = σ.comp w.M.q)
    (move : ∀ i : Fin w.U.g, z₁ i = z₀ i + subPt w.s σ (w.palette u) (some i.succ))
    (end_eq : q z₁ = χ)
    (centre : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (hole : w.S.c ∈ w.S.C.holes)
    (at_cusp : a.base w.S.c = 0)
    (grid : PairingBounds ⟨FI.of (I × I), K⟩ (V₀).B W₀ speed ε N)
    (hk : 0 ≤ k) (small : Real.exp (-k / 4) ≤ 1/8)
    (hc₁ : 1 ≤ cost) (rate : speed ≤ cost) (hr : Real.exp (-k / 4) ≤ r)
    (time : ℓ.S false = cost * k)
    (hs : Real.exp (-ℓ.S true) ≤ δ) (ht : Real.exp (-ℓ.S false) ≤ min δ r)
    {Tag X₀ : Type}
    {Stops : Tag → Type} (c₀ : ∀ j, ShearRoutes (B₀).gen (Stops j))
    (o : ∀ j, ExcursionOrder (fun i => ((c₀ j).line i).n) w.r.n)
    (V : Tag → Set T) (t : Tag → X₀ × ℂ → T) (U₁ : Tag → Set (X₀ × ℂ))
    (f₀ : ∀ j, Stops j → w.S.A) (det : ℕ) (D₀ r₀ : ℝ) (point : Circle → X₀ × ℂ)
    {N₀ : ℕ} (d₀ : GL (I × I) ℤ_[2]) (direct diag : Spin → Smooth (I × I))
    (home : ∀ z, direct z = Wire.Letters.placed d₀ (diag z)) (rank : ∀ z, (direct z).B.L < N₀)
    (hits : ∀ x θ, ∃ s τ, Source.AtAngles ℓ x θ s τ ∧
      (V₀).Hit (RingHom.id ℂ) s τ (diag (DiagramBounds.pair x θ)))
    (middle : ∀ i, i ≠ 0 → i ≠ Fin.last w.r.n → w.r.arc i = 0)
    (feet : ∀ x, AtFoot (B := fun _ : Tag => (B₀)) c₀ o
      (fun _ y => (π y).toRingHom.comp a.base.toRingHom) V t U₁ w.r.centre
      pos f₀ det D₀ r₀ (point x) (Wire.foot wet x)) :
    ∃ (shift : GL (I × I) ℤ_[2]) (v : Spin → Smooth (I × I)),
      (∀ z, (v z).Regular ∧ (v z).B.L < N₀) ∧
      (∀ z, dist (recenter (direct z) W₀ K) (recenter (v z) W₀ K) ≤ 4 * Real.exp (-k/4)) ∧
      (letters w (R₀)).OnReserved wet (B := fun _ : Tag => (B₀)) (c := c₀)
        (fun _ => (G)) (Wire.Letters.placed shift ∘ v)
        (fun z => (HodgeState.labels (Wire.Letters.placed shift (v z)) K).toEquiv) V det D₀ r₀ := by
  obtain ⟨-, pairing, flag⟩ := detector_chart d span good p a₁ a₂ ready le_rfl
  have read := (table_columns d span good p tower cusp large cov β).choose_spec
    w a size pos flat origin ordinary
  let : IsDomain (write w (R₀)).S.A := inferInstanceAs (IsDomain w.S.A)
  apply RootedSweep.DiskArms.matched (good := ready) (w := write w (R₀))
    (T := fun _ : Tag => T) (P := fun _ => P) (B := fun _ => (B₀))
    (α := program w (R₀)) (wet := wet) tower disk hδ hev U fixed arms room u
    a.base.toRingHom a.base.surjective axis h pass q b₀ cont coords zero one start move end_eq
    centre arc hole a.line a.line_base a.coord at_cusp a.read.toRingHom a.on_line
    a.deck.toMonoidHom a.deck.injective a.push size (a.reduce size)
    grid hk small hc₁ rate hr time hs ht c₀ o V t U₁ f₀ det D₀ r₀ point
    (fun _ y => (π y).toRingHom) (fun _ => p) (fun _ => (G))
    (fun _ => pairing) (fun _ => flag) d₀ direct diag home rank hits
    (fun _ => (M).punctured) middle feet
  intro x j _ atFoot _
  obtain ⟨F, eq, col⟩ := read wet x (t j (point x)) atFoot
  exact ⟨F, eq, col (c₀ j).name⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
