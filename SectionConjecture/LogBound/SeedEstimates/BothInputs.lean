import SectionConjecture.LogBound.JointPlan.Centres.SelectedRaw
import SectionConjecture.LogBound.SeedEstimates.MarkedLanding
import SectionConjecture.LogBound.JointPlan.Centres.SelectedOriginal

/-!
# Two moving displays on the same nominated lift

For Test A at the two original arguments (trmark 7–31 and 188–220).
Start with the marks on the universal cover, including the chosen continuations.
Keep the scalar bases fixed. Restrict the conclusion to populated good lifts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid ValuedLattice
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows Matrix
open MarkedSystems FormalFlags FlagInterpolation MarkedWires
open SectionConjecture.LogBound.JointPlan.Centres
open SectionConjecture.LogBound.JointPlan.ProbeProducts
open Restriction MeasuredFlags WireSide
open scoped Alphabet

variable {R P ι : Type} [CommRing R] [Tangent.Current] [Finite ι]
    {D : Bare R P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}
    {win : D.Window d} {I X O : FI} {h t r : ℕ} {pb pa : P}

local notation "Z₀" => systems D.root.n h t r I X O

/-- The two moving parts can be prescribed in a single window before
the allowance, the changes of basis and the physical nomination. -/
theorem choose_both (hs : win.Specializes) (hb : pb ∈ win.W) (ha : pa ∈ win.W)
    (A G A' G' : BlockFrame (LongScalar Z₀)) :
    ∃ Q Q' : BlockBases Z₀, Q.scalar = A ∧ Q.dormantScalar = G ∧
      Q'.scalar = A' ∧ Q'.dormantScalar = G' ∧
      win.Lands pb Q.moving.tape Q.dormantMoving.tape ∧
      win.Lands pa Q'.moving.tape Q'.dormantMoving.tape := by
  obtain ⟨Q, qa, qg, b⟩ := win.choose_landing hs hb A G
  obtain ⟨Q', qa', qg', a⟩ := win.choose_landing hs ha A' G'
  exact ⟨Q, Q', qa, qg, qa', qg', b, a⟩

variable {b : CentralBand} {c a : WireSide D.root.n h t r b}
    {B : Scales.Band} {energy : ℝ} {w u : ℕ → ℕ} {σ : ℕ → ℝ} {C : ℝ} {n : ℕ}
    {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (L : LiftPairing (S := S) E K) {v : ℕ → K →+* ℂ} {H : Ranks.Hodge h t r}
    {T : ∀ i, L.Γ i → Option (LiftMatrices D.root.n I X O h t r)}
    {extra : ∀ i, L.Γ i → (z : LiftMatrices D.root.n I X O h t r) →
      z.Nomination c a B energy (w i) (u i) → Type*}
    (pick : ∀ i x z, T i x = some z → L.SelectedCentres c a B energy w u T extra H i x z)
    [IsAlgClosed K] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
    {D₀ : ∀ i, L.Γ i → Reference h t → ℝ}

local notation "paired" => L.pairedFrame c a v energy w u σ C n T D₀

/-- At each good lift the *same* nomination yields the two original
moving flags, the two half-weights and the bounds on the actual displays.
The two markers are prescribed before lifting. -/
theorem AtBoth.selected {i : ℕ} {x : L.Γ i}
    {z : LiftMatrices D.root.n I X O h t r} (hz : T i x = some z)
    {C₀ : ℝ} {n₀ : ℕ} {s : LiftPairing.BlockInput c a B energy v w u σ C₀ n₀ H I X O i}
    (landing : AtBoth win win pb pa s) (hs : win.Specializes)
    (m : s.Matches z (pick i x z hz).nomination)
    (wt : D.root.n.α → ℤ) (μ : ∀ j, s.μ j = (wt j : ℝ) / 2)
    (ν : ∀ j, s.ν j = (wt j : ℝ) / 2)
    (hx : x ∈ (paired).good i) (hk : 2 ≤ u i) (hσ : 1 / 2 ≤ σ i) :
    let q := (pick i x z hz).nomination
    win.Lands pb q.common.activeMoving q.common.dormantMoving ∧
    win.Lands pa q.arc.activeMoving q.arc.dormantMoving ∧
    (∀ j, z.common.moving j = (wt j : ℝ) / 2) ∧
    (∀ j, z.arc.moving j = (wt j : ℝ) / 2) ∧
    FullLift.bounded b.radius (LongBlocks.ofRaw z.data energy q.common) ((paired).mainFlags i x) ∧
    FullLift.bounded b.radius (LongBlocks.ofRaw z.data energy q.arc) ((paired).arcFlags i x) := by
  intro q
  obtain ⟨left, right⟩ := landing.sources hs hs m
  have bounds := L.selected_bounded c a B energy w u T extra pick v σ C n D₀ i x hx hk hσ
  rw [L.selectedBlocks_at c a B energy w u T extra pick hz] at bounds
  refine ⟨(win.source_iff_lands hs q.common).mp left,
    (win.source_iff_lands hs q.arc).mp right, ?_, ?_, bounds⟩
  · rw [m.moving]
    exact μ
  · rw [m.arcMoving]
    exact ν


/-- Supply the total families in the two applications of the landing
test. The relation to the original nomination holds on every populated
index. At no point do we choose two lifts independently. -/
theorem paired_inputs (hs : win.Specializes) (wt : D.root.n.α → ℤ)
    (pb pa : ∀ i, L.Γ i → P) (retained : Set ℕ)
    (populated : ∃ i x z, T i x = some z)
    (large : ∀ i ∈ retained, 2 ≤ u i ∧ 1 / 2 ≤ σ i)
    {C₀ : ℝ} {n₀ : ℕ}
    (kept : ∀ i ∈ retained, ∀ x ∈ (paired).good i, ∀ z (hz : T i x = some z),
      ∃ s : LiftPairing.BlockInput c a B energy v w u σ C₀ n₀ H I X O i,
        s.Matches z (pick i x z hz).nomination ∧ AtBoth win win (pb i x) (pa i x) s ∧
        (∀ j, s.μ j = (wt j : ℝ) / 2) ∧ (∀ j, s.ν j = (wt j : ℝ) / 2)) :
    ∃ tab : ∀ i, L.Γ i → Σ z : LiftMatrices D.root.n I X O h t r,
      RawBlocks z.common × RawBlocks z.arc,
      (∀ i x z (hz : T i x = some z),
        let q := (pick i x z hz).nomination
        tab i x = ⟨z, q.common, q.arc⟩) ∧
      ∀ i ∈ retained, ∀ x ∈ (paired).good i,
        let q := tab i x
        win.Lands (pb i x) q.2.1.activeMoving q.2.1.dormantMoving ∧
        win.Lands (pa i x) q.2.2.activeMoving q.2.2.dormantMoving ∧
        (∀ j, q.1.common.moving j = (wt j : ℝ) / 2) ∧
        (∀ j, q.1.arc.moving j = (wt j : ℝ) / 2) ∧
        FullLift.bounded b.radius (LongBlocks.ofRaw q.1.data energy q.2.1)
          ((paired).mainFlags i x) ∧
        FullLift.bounded b.radius (LongBlocks.ofRaw q.1.data energy q.2.2)
          ((paired).arcFlags i x) := by
  obtain ⟨tab, eq⟩ := L.selected_raw c a B energy w u T extra pick populated
  refine ⟨tab, eq, ?_⟩
  intro i hi x hx
  obtain ⟨z, hz, _⟩ := (L.mem_pairedFrame_good c a v energy w u σ C n T D₀ i x).mp hx
  obtain ⟨s, match₀, landing, μ, ν⟩ := kept i hi x hx z hz
  rw [eq i x z hz]
  exact AtBoth.selected L pick hz landing hs match₀ wt μ ν hx (large i hi).1 (large i hi).2

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window
