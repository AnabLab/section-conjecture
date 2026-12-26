import SectionConjecture.LogBound.JointPlan.Centres.JointCosts
import SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
import SectionConjecture.LogBound.JointPlan.Centres.ListMarkers
import SectionConjecture.LogBound.JointPlan.Centres.WireFamilies

/-!
# The full frame of paired central displays

Trmark 7–45 and 119–160, trsync 112–131 and 179–186. Fix the two
integral diagrams and the band before the places and exponent pairs.
At each original lift use one Hodge record for both points, and
each point's own matrices and moving markings. Register orders are
checked on the original labels, costs at the arithmetic sizes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open FlagInterpolation MarkedWires Restriction MeasuredFlags Filter Topology

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}

/-- A fixed saturated restriction with one basis over the integers.
Only its short polynomial frame varies with the wire label. -/
structure WireSide (W : FI) (h d R : ℕ) (b : CentralBand) where
  source : Restriction W h d R
  basis : source.Basis
  forgotten : source.forgotten.α → ℝ
  polynomial : ∀ w, ShortTranslations.Frame h (b.band w).len

namespace WireSide

variable (c : WireSide W h d R b)

/-- Use the actual reduction on each band, including the duplicated
D columns on the source. -/
abbrev family (I X O : FI) :=
  c.basis.family I X O b.band c.polynomial

/-- The basis used in every calculation on the indicated fibre. -/
abbrev presentation (I X O : FI) (w : ℕ) :=
  (c.basis.diagram I X O).presentation
    (c.basis.presents (b.band w) I X O (c.polynomial w))

/-- Kernel markers after the common shift. -/
def kernelMarker (energy : ℝ) := twistMarker R energy c.forgotten

/-- The matrices in ordinary coordinates on a single lift, together
with the moving weights before the twist and the active allowance
for conversion. -/
structure Matrices (W I X O : FI) (h d R : ℕ) where
  moving : W.α → ℝ
  first : FlagMatrix (systems W h d R I X O).shape
  second : FlagMatrix (systems W h d R I X O).shape
  allowance : ℝ

variable {H : Ranks.Hodge h d R} (A : HodgeData (systems W h d R I X O).shape H)
  (energy : ℝ) (w : ℕ) (M : Matrices W I X O h d R)

/-- Both the full marker list and the six uncharged readings are
computed on the unperturbed ordinary matrices. -/
def display : Display (systems W h d R I X O).shape :=
  (c.presentation I X O w).display A energy (c.kernelMarker energy)
    (Basis.listMarker A energy M.moving) M.first M.second M.allowance

/-- The same display is available for the per-centre calculation
with the supplied moving filtration and the block equations. -/
theorem centralFlags {arc : Bool} {loc : Location A arc} {E : Extension loc}
    {G J : Tape ℂ (Source c.source.forgotten h d R)}
    (g : c.basis.MovingCuts M.moving c.forgotten)
    (q : BlockTests (c.presentation I X O w) E M.first M.second G J)
    (hu : M.first.Exhibits (c.presentation I X O w) arc)
    (hv : M.second.Exhibits (c.presentation I X O w) arc) :
    CentralFlags (c.presentation I X O w) E (c.display A energy w M)
      energy (c.kernelMarker energy) :=
  g.centralFlags c.basis A energy _ q hu hv M.allowance

/-- The moving-coordinate estimates for just one side. -/
def Matrices.Bounded (k : ℕ) (s C : ℝ) (n P : ℕ) : Prop :=
  M.first.Estimates M.second (Basis.listMarker A energy M.moving) M.allowance P k s C n

/-- Pass the two entry estimates to this particular display. -/
theorem estimated {k n : ℕ} {s C : ℝ} (q : M.Bounded A energy k s C n b.radius) :
    (c.display A energy w M).Estimated b.radius k s C n :=
  (c.presentation I X O w).estimated A energy (c.kernelMarker energy) q

end WireSide

variable (c a : WireSide W h d R b)

/-- A pair of calculations at a single common representative. The
coefficient, equation and output labellings use one Hodge record. -/
structure LiftMatrices (W I X O : FI) (h d R : ℕ) where
  H : Ranks.Hodge h d R
  data : HodgeData (systems W h d R I X O).shape H
  common : WireSide.Matrices W I X O h d R
  arc : WireSide.Matrices W I X O h d R

namespace LiftMatrices

variable (energy : ℝ) (w : ℕ) (z : LiftMatrices W I X O h d R)

/-- Display of the common point using the original place. -/
abbrev mainDisplay := c.display z.data energy w z.common

/-- Display of the corresponding arc point. -/
abbrev arcDisplay := a.display z.data energy w z.arc

/-- Pointwise conditions before choosing integral shifts or samples.
Only the forgotten lengths are compared at this point. -/
structure Valid (k : ℕ) (s C : ℝ) (n : ℕ) : Prop where
  common : z.common.Bounded z.data energy k s C n b.radius
  arc : z.arc.Bounded z.data energy k s C n b.radius
  kernel : ∀ r η, (c.presentation I X O w).rawLength (z.mainDisplay c energy w)
      (c.kernelMarker energy) r η =
    (a.presentation I X O w).rawLength (z.arcDisplay a energy w)
      (a.kernelMarker energy) r η

/-- The two readings agree simultaneously for all endpoints and
active lengths. This conclusion is independent of the scalar tests
or the active minors at zero output. -/
theorem table {k n : ℕ} {s C : ℝ} (q : z.Valid c a energy w k s C n) :
    ∃ t : ReadingTable (systems W h d R I X O).shape c.source.forgotten R b.radius,
      (z.mainDisplay c energy w).lengths = ReadingTable.values h d energy (c.kernelMarker energy) t ∧
      (z.arcDisplay a energy w).lengths = ReadingTable.values h d energy (c.kernelMarker energy) t :=
  ReadingTable.same (c.presentation I X O w) (a.presentation I X O w) z.data energy
    (c.kernelMarker energy) (a.kernelMarker energy) _ _
    ((z.common.first.fits_iff _).mpr q.common.active)
    ((z.common.second.fits_iff _).mpr q.common.dormant)
    ((c.presentation I X O w).display_lengths z.data energy _ _ _ _ _)
    ((a.presentation I X O w).display_lengths z.data energy _ _ _ _ _) q.kernel

end LiftMatrices

namespace LiftPairing

attribute [local instance] Frame.finite

variable {S E k : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]

variable (P : LiftPairing (S := S) E k) (v : ℕ → k →+* ℂ)
    (energy : ℝ) (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (T : ∀ i, P.Γ i → Option (LiftMatrices W I X O h d R))
    (D : ∀ i, P.Γ i → Reference h d → ℝ)

/-- The good labels require an actual calculation at the selected
embedding. Missing calculations are always discarded. -/
def success (i : ℕ) (x : P.Γ i) : Prop :=
  ∃ z, T i x = some z ∧ z.data.jets.atPlace (place v i) ∧
    z.Valid c a energy (w i) (u i) (σ i) C n

/-- Values at discarded labels without any calculation. The population
and the reference measurements remain on the complete lift set. -/
private def missing (Z : Shape) : Display Z where
  active := ⊥
  dormant := ⊥
  marker := 0
  lengths := 0
  activeBound := 0
  dormantBound := 0

/-- Install the diagrams, the original representatives, and the two
computations using the fixed geometric pairing. Both complex fibres
are indexed back to that same set. -/
def pairedFrame : Frame (systems W h d R I X O).shape h d :=
  P.frame v
    (fun i => {x | P.success c a v energy w u σ C n T i ((P.commonAt i (v i)).symm x)})
    (fun i => {x | P.success c a v energy w u σ C n T i ((P.arcAt i (v i)).symm x)})
    (c.family I X O) (a.family I X O)
    (fun i x => ((T i ((P.commonAt i (v i)).symm x)).map
      (fun z => z.mainDisplay c energy (w i))).getD (missing _))
    (fun i x => ((T i ((P.arcAt i (v i)).symm x)).map
      (fun z => z.arcDisplay a energy (w i))).getD (missing _))
    D

/-- After the two evaluations the intersection is exactly the
accepted subset of the original representatives. -/
theorem mem_pairedFrame_good (i : ℕ) (x : P.Γ i) :
    x ∈ (P.pairedFrame c a v energy w u σ C n T D).good i ↔
      P.success c a v energy w u σ C n T i x := by
  simp [pairedFrame, frame, good]
  rfl

/-- The same lift carries the two unperturbed displays. In particular
the rank calculation can recover the underlying geometric witnesses
at this index, even if a different sample uses a different lift. -/
theorem pairedFrame_at {i : ℕ} {x : P.Γ i} {z : LiftMatrices W I X O h d R}
    (he : T i x = some z) :
    let f := P.pairedFrame c a v energy w u σ C n T D
    f.mainFlags i x = z.mainDisplay c energy (w i) ∧
      f.arcFlags i x = z.arcDisplay a energy (w i) ∧ f.place i x = place v i := by
  simp [pairedFrame, frame, he]

/-- All good representatives pass the two moving-coordinate tests and
give a single finite table. The active and dormant bounds need not
hold on the discarded representatives. -/
theorem pairedFrame_bounds (l : Filter ℕ) :
    let f := P.pairedFrame c a v energy w u σ C n T D
    f.Estimated u σ b.radius l ∧
      ∀ᶠ i in l, ∀ j ∈ f.good i, ∃ t : ReadingTable (systems W h d R I X O).shape
        c.source.forgotten R b.radius,
        (f.mainFlags i j).lengths = ReadingTable.values h d energy (c.kernelMarker energy) t ∧
        (f.arcFlags i j).lengths = ReadingTable.values h d energy (c.kernelMarker energy) t := by
  intro f
  refine ⟨⟨C, n, Eventually.of_forall ?_⟩, Eventually.of_forall ?_⟩
  · intro i j hj
    obtain ⟨z, he, _, hz⟩ := (P.mem_pairedFrame_good c a v energy w u σ C n T D i j).mp hj
    obtain ⟨h₁, h₂, _⟩ := P.pairedFrame_at c a v energy w u σ C n T D he
    rw [h₁, h₂]
    exact ⟨c.estimated z.data energy (w i) z.common hz.common,
      a.estimated z.data energy (w i) z.arc hz.arc⟩
  · intro i j hj
    obtain ⟨z, he, _, hz⟩ := (P.mem_pairedFrame_good c a v energy w u σ C n T D i j).mp hj
    obtain ⟨h₁, h₂, _⟩ := P.pairedFrame_at c a v energy w u σ C n T D he
    rw [h₁, h₂]
    exact z.table c a energy (w i) hz

/-- All joint requirements, with the same lifts for the probes and
for both displays. The schedule will provide the square identity,
admissibility and eventual success on the full fibres. -/
theorem pairedFrame_displays {l : Filter ℕ} {α : ℕ → ℝ} {B : Scales.Band}
    (hu : Tendsto u l atTop) (hw : ∀ᶠ i in l, u i = w i ^ 2)
    (hs : ∀ᶠ i in l, B.admits (α i) (σ i))
    (hr : Module.finrank ℤ c.source.read.ker = Module.finrank ℤ a.source.read.ker)
    (ht : ∀ᶠ i in l, ∀ x, P.success c a v energy w u σ C n T i x) (ε : ℝ) :
    let f := P.pairedFrame c a v energy w u σ C n T D
    (f.wires w b.width ε).Fits u l ∧ Tendsto (f.law.loss f.good) l (𝓝 0) ∧
      f.Displayed w u b.radius l ∧ f.common.Room w u b.radius l ∧
      f.arc.Room w u b.radius l ∧ f.ArcOrders w b.width ε l ∧ f.ActiveCosts u σ l := by
  intro f
  obtain ⟨hfit, hc, ha, hend, hord⟩ := c.basis.wire_bounds a.basis I X O b
    c.polynomial a.polynomial f rfl rfl hr hu hw ε
  obtain ⟨hq, htable⟩ := P.pairedFrame_bounds c a v energy w u σ C n T D l
  obtain ⟨hd, hcost⟩ := hq.displayed hu hs energy (c.kernelMarker energy) htable hend
  refine ⟨hfit, ?_, hd, hc, ha, hord, hcost⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht] with i hi
  have hall : f.good i = Set.univ := Set.eq_univ_of_forall fun x =>
    (P.mem_pairedFrame_good c a v energy w u σ C n T D i x).mpr (hi x)
  simp [Population.loss, hall]

/-- The remaining geometric properties required at a representative
are kept on the witness. In particular the data for the ordinary
minor test need not be selected a second time. -/
def available (test : ∀ i, P.Γ i → LiftMatrices W I X O h d R → Prop)
    (i : ℕ) (x : P.Γ i) (z : LiftMatrices W I X O h d R) : Prop :=
  z.data.jets.atPlace (place v i) ∧ z.Valid c a energy (w i) (u i) (σ i) C n ∧ test i x z

variable (test : ∀ i, P.Γ i → LiftMatrices W I X O h d R → Prop)

/-- Choose once for all requests, using no distance information.
Outside the working event a representative can have no such choice. -/
def selectMatrices (i : ℕ) (x : P.Γ i) : Option (LiftMatrices W I X O h d R) := by
  classical
  exact if h : ∃ z, P.available c a v energy w u σ C n test i x z then
    some h.choose else none

omit [IsAlgClosed k] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E] in
/-- Retain the exact same representative and the geometric evidence
for later calculations on it. -/
theorem selectMatrices_spec {i : ℕ} {x : P.Γ i} {z : LiftMatrices W I X O h d R}
    (hz : P.selectMatrices c a v energy w u σ C n test i x = some z) :
    P.available c a v energy w u σ C n test i x z := by
  unfold selectMatrices at hz
  split at hz
  · rename_i h
    cases Option.some.inj hz
    exact h.choose_spec
  · contradiction

omit [IsAlgClosed k] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E] in
/-- A calculation exists exactly at the good representatives of
the selected frame, including at indices outside the limiting set. -/
theorem selectMatrices_success (i : ℕ) (x : P.Γ i) :
    P.success c a v energy w u σ C n
      (P.selectMatrices c a v energy w u σ C n test) i x ↔
    ∃ z, P.available c a v energy w u σ C n test i x z := by
  constructor
  · rintro ⟨z, hz, -⟩
    exact ⟨z, P.selectMatrices_spec c a v energy w u σ C n test hz⟩
  · intro h
    exact ⟨h.choose, by rw [selectMatrices, dite_eq_left h], h.choose_spec.1, h.choose_spec.2.1⟩

end LiftPairing

end
end SectionConjecture.LogBound.JointPlan.Centres
