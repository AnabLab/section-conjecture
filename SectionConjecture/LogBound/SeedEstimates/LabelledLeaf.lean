import SectionConjecture.LogBound.SeedEstimates.OrdinaryPoolFrames
import SectionConjecture.LogBound.SeedEstimates.DisplacedLeaf

/-!
# Prescribed fuel occurrences on the issued moving page

Statement for review, #2721, doubt 3 of #3672. See trperiod 1145–1155, trmark 7–18 and
49–58, Addendum (D1)–(D2) and the remark on the base point. Each fuel occurrence uses
its chosen source on the preimage band, with a hot block for the reset to turn zero.
The explicit hot blocks at subsequent reframing vertices are separate.

The ordinary choice is the actual block and grade of a marked sheet. A producer must
identify the smooth note there, including its binary marking, in the evaluation's own
frame. Neither equality of a measured state nor a choice of another frame suffices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows
open scoped LaurentSeries Alphabet

universe u w z

variable {B : Type} {I : B → FI} {R : B → ℕ → Type} {P : Type w} [Core.Fits.{w}]
  {band : P → Region} {n : FI}

/-- Ordinary choice of the marked seed source in frame n. Multiple occurrences may
select the same system. The grade is chosen at the actual band length. -/
structure LeafSeat (I : B → FI) (R : B → ℕ → Type) (band : P → Region) (n : FI) where
  block : B
  index : I block = n
  grade : ∀ π, R block (band π).len

namespace LeafSeat

/-- Coordinates of the ordinary family of seed blocks. -/
abbrev cols (I : B → FI) (b : B) : Type := (I b).α

/-- The two blocks are in the order used by the graph of the reset. -/
def shape (n : FI) : BlockShape := (BlockShape.single n).join (.single n)

/-- The ordinary wire of these two blocks, before shifting back to the central band. -/
def pageWire (n : FI) (D : Region) : PairedData :=
  (Band.regionWire D n).prod (Band.regionWire D n)

/-- Use the given equality of frames on both copies of the same region. -/
def identify {i j : FI} (h : i = j) (D : Region) : panel i.α D ≃+ panel j.α D := by
  subst j
  exact .refl _

variable (s : LeafSeat I R band n)

/-- The chosen grade, with the column identification given by the frame equality. -/
def feed (π : P) : SamplePages.Block (cols I) R n.α (band π) :=
  .seed s.block (s.grade π) (identify s.index _)

/-- The single seed block with its specified order. -/
def seedPage (π : P) :
    BlockPage (cols I) R (.single n) (Band.regionWire (band π) n) where
  regions _ := band π
  blocks _ := s.feed π
  order := AddEquiv.funUnique Unit (panel n.α (band π))

/-- The exact ordinary page, including the hot reset anchor. -/
def page (π : P) : BlockPage (cols I) R (shape n) (pageWire n (band π)) :=
  (BlockPage.anchor true (band π) n).join (s.seedPage π)

/-- The full smooth flag in the chosen grade. -/
def note (π : P) (f : HodgeState.Flags (cols I) R) : Smooth n.α :=
  s.index ▸ f s.block (band π) (s.grade π)

/-- The selected binary input, with its actual grade and order. -/
def selected (π : P) {a : Arena} (T : ℝ) (song : BlockStates (cols I) R a) :
    a (Band.regionWire (band π) n).X :=
  (s.feed π).feed.emit T song

section Internal

variable [M : World] {a : ★ Arena}

/-- The chosen preimage band. -/
abbrev cut (band : P → Region) (π : ★ P) : Band := ☆(band π)

/-- The register of the seed alone. -/
def seedSource (π : ★ P) (T : ★ℝ) (song : ★(BlockStates (cols I) R a)) :
    ((cut band π).wire ☆n).Register a := ☆(s.selected π T song)

/-- The exact paired wire on which the reset is read. -/
abbrev wire (K : Band) (n : FI) : Wire := (K.wire ☆n).prod (K.wire ☆n)

/-- The input of the leaf reading for any song. -/
def source (π : ★ P) (t : Temp) (song : ★(BlockStates (cols I) R a)) :
    (wire (cut band π) n).Register a :=
  (hot a t ((cut band π).wire ☆n)).pack (s.seedSource π t.width song)

/-- Internal smooth value of the designated block, in its prescribed frame. -/
def smooth (π : ★ P) (f : ★(HodgeState.Flags (cols I) R)) : Scale.Sm ☆n :=
  ☆(s.note π f)

/-- Recenter the entire marked sheet on the common antidiagonal. -/
def song (W : Sheet a) (f : ★(HodgeState.Flags (cols I) R)) : ★(BlockStates (cols I) R a) :=
  ☆(HodgeState.states (fun i => W (i, -i)) f)

end Internal

/-- Contributor step A. Transfer of the two ordinary blocks, with exactly the prescribed
order and at the installed width, as required by SourceRecipe.src_emits. -/
def EmitsSource (s : LeafSeat I R band n) : Prop :=
  ∀ᵂ M, ∀ {a : ★ Arena} (π : ★ P) (t : Temp), t.lo = 0 →
    Emits s.page π t.width (s.source (a := a) π t)

/-- Contributor step B. Transfer of the selected grade on the antidiagonal. The order
of the seed uses the equality of the input frame with the frame of its arithmetic block. -/
def SelectsNote (s : LeafSeat I R band n) : Prop :=
  ∀ᵂ M, ∀ {a : ★ Arena} (π : ★ P) (W : Sheet a) (f : ★(HodgeState.Flags (cols I) R))
    (T : ★ℝ), s.seedSource π T (song W f) = readout W (cut band π) (s.smooth π f)

end LeafSeat

open LeafSeat

variable {System : Type u}

/-- Ordinary choices indexed by occurrences, before the world. -/
abbrev Allocation (T : OrdinaryTree System) (I : B → FI) (R : B → ℕ → Type)
    (band : P → Region) :=
  ∀ i : T.Code, LeafSeat I R band (T.input i).1

section Reading

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
  {T : OrdinaryTree System} {Ctr : Type z} {Tag : Type}

/-- The flag assigned to this occurrence in the reference Betti coordinates. -/
abbrev LeafFrame (Ctr : Type z) (ν : FuelNode S Tag) :=
  Ctr → ★ℂ → ModuleFlag (★ℂ) ν.J

/-- At a fixed centre, radius and phase there may be several different marked notes,
including notes whose binary markings differ. The actual label chooses the note. -/
abbrev Notes (Ctr : Type z) (ν : FuelNode S Tag) :=
  Ctr → ∀ {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → S.Phase β → Set (Scale.Sm (ixOf ν.J))

/-- The reference case uses one pick for the spin, dormant grading and gauge. -/
abbrev referenceCase (pk : Ctr → S.Pick) (ν : FuelNode S Tag) (Φ : LeafFrame Ctr ν)
    (c : Ctr) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β) : Case ν.J :=
  bettiCase ν.Y (Φ c u.s) ν.E ⟨pk c, β, w, u⟩

/-- The actual note and its local Betti chart. The change of basis acts on both flags
and the gauge, and the same rational matrix intertwines the dyadic moves. After multiplying
this equation on the right by the inverse move at turn zero, the square of Reads.into
uses the same reset matrix on the reference wires at every label. Taking A = 1 gives the
original unmoved chart. No claim is made that arbitrary dyadic markings are rational. -/
def NoteAt (pk : Ctr → S.Pick) (ν : FuelNode S Tag) (Φ : LeafFrame Ctr ν)
    (d q : ℕ) (c : Ctr) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β)
    (y : Scale.Sm (ixOf ν.J)) (A : GL ν.J ℚ) : Prop :=
  let U := referenceCase pk ν Φ c w u
  let V := U.changeBy (GeneralLinearGroup.map (Rat.castHom (★ℝ)) A)
  ☆y.Regular ∧ S.PolarizedFrame y 0 V.D ∧ Scale.pairHeight y ≤ q ∧
  A.val.map (Rat.castHom (★ℚ_[2])) * (ν.Y.move (pk c) u.turn).val = (Scale.sailMove y).val ∧
  NearFlags (sharp S.k (d + 3)) V.F (Scale.sailFlag y) ∧
  ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague S.k β ε) V.G (Scale.sailFlag y)

/-- Raw geometric tests before selecting the grid, band or actual labels. Existence of
a note at each admissible phase permits a cost bound on all sampling circles, including
phases omitted by the later label set. Each actual note has its own compatibility test. -/
structure NoteBounds (pk : Ctr → S.Pick) (ν : FuelNode S Tag) (Φ : LeafFrame Ctr ν)
    (allowed : Notes Ctr ν) (d q : ℕ) : Prop where
  gauge (c) : Both (Cost S.k q) (ν.E (pk c))
  cover (c : Ctr) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β) :
    (allowed c w u).Nonempty
  phase (c : Ctr) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β) :
    ∀ y ∈ allowed c w u, ∃ A : GL ν.J ℚ, NoteAt pk ν Φ d q c w u y A

/-- Place a selected note into the prescribed frame by the index equality of node_spec.
This does not supply or change a FrameIx instance. -/
def placed {i : Ix} (index : i = ☆n) (s : LeafSeat I R band n) (π : ★ P)
    (f : ★(HodgeState.Flags (cols I) R)) : Scale.Sm i :=
  (congrArg Scale.Sm index).symm.mp (s.smooth π f)

/-- The bound consumed at this leaf, with no requirement on frames at other occurrences. -/
abbrev LeafCosts (pk : Ctr → S.Pick) (ν : FuelNode S Tag) (Φ : LeafFrame Ctr ν) (m : ℕ) : Prop :=
  ∀ c {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β),
    (referenceCase pk ν Φ c w u).Costs S.k m

/-- The two hypotheses of FramedTransfer. Use one common label set L and the unchanged
marked sheet at j. For each occurrence i the actual note x i j must be its selected grade,
including the marking. The note is allowed to vary even when ph maps two labels to the
same phase. Only one reset is used at that occurrence for this entire family.

For the current consumer, specialize Φ i c to Ψ c (node i).Y (node i).G (node i).E.
The cost and reading conclusions then reduce to FramedCosts and FramedReads. -/
def LeafReadings (seats : Allocation T I R band) (pk : Ctr → S.Pick)
    (node : T.Code → FuelNode S T.Code) (index : ∀ i, ixOf (node i).J = ☆((T.input i).1))
    (Φ : ∀ i, LeafFrame Ctr (node i)) (allowed : ∀ i, Notes Ctr (node i)) (d q : ℕ) : Prop :=
  ∀ m, q ≤ m → (∀ i, LeafCosts pk (node i) (Φ i) m) ∧
    ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ}
      (o : OrientationData S.k β a d) (width : rig.width = t.width)
      (π : ★ P), t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin m) (cut band π) →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (f : L → ★(HodgeState.Flags (cols I) R)) (x : ∀ i, L → Scale.Sm (ixOf (node i).J)),
      (∀ i j, placed (index i) (seats i) π (f j) = x i j) →
      (∀ i j, x i j ∈ allowed i c w (ph j)) →
      let ls (ν : FuelNode S T.Code) := (seats ν.tag).source (a := a) π t
      (T.recipe.All fun i => Emits (seats i).page π t.width (ls (node i))) ∧
      (T.recipe.All fun i => let ν := node i
        Reads (o.toRegisterModel.recast t width) (fun j => ls ν (song o.W (f j)))
          (fun j => untwist (ν.Y.across (pk c) (ph j).turn (pk c) 0)
            (o.meter.run (cut band π) (referenceCase pk ν (Φ i) c w (ph j)))))

end Reading

variable {T : OrdinaryTree System}

/-- The analytic statement for the actual labels. The stage evaluation supplies tag
and index via node_spec. Each occurrence has its own assigned family of Betti flags. -/
def prescribed_leaf_readings (seats : Allocation T I R band) : Prop :=
  ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, S.Good →
    ∀ {Ctr : Type z} (pk : Ctr → S.Pick) (node : T.Code → FuelNode S T.Code)
      (index : ∀ i, ixOf (node i).J = ☆((T.input i).1))
      (Φ : ∀ i, LeafFrame Ctr (node i)) (allowed : ∀ i, Notes Ctr (node i)) (d q : ℕ),
    (∀ i, (node i).tag = i) → (∀ i, NoteBounds pk (node i) (Φ i) (allowed i) d q) →
    LeafReadings seats pk node index Φ allowed d q

/-- The common-note case for the full family of pools. The named symbol is in the
frame of the actual occurrence, with no need to extract a new frame from ThermalInput. -/
def prescribed_pool_readings [Tangent.Current] (seats : Allocation T I R band) : Prop :=
  ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, S.Good →
    ∀ (node : T.Code → FuelNode S T.Code) (index : ∀ i, ixOf (node i).J = ☆((T.input i).1))
      (x : ∀ i, S.PhaseSection (ixOf (node i).J)),
    (∀ i, (node i).tag = i) →
    (∀ i, let ν := node i
          S.Symbol ν.Y ν.G ν.E 0 (x i) ∧ S.Powered (x i)) →
    ∃ q : ℕ, ∀ d, 8 * (d + 3 : ℕ) ≤ S.C →
      LeafReadings seats (poolPick S) node index
        (fun i c => poolFrames S c (node i).Y (node i).G (node i).E)
        (fun i c _ w u => {x i ⟨c.1, _, w, u⟩}) d q

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
