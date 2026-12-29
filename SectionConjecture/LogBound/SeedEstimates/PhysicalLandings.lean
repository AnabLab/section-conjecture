import SectionConjecture.LogBound.SeedEstimates.BothInputs
import SectionConjecture.LogBound.JointPlan.Centres.ShiftedMovingRead
import SectionConjecture.LogBound.Scales.RetainedPair

/-!
# The two retained probes of a marked physical display

Use the nomination already selected at each lift. Its two raw blocks,
in the same order, constitute the single table used at both landings.
The retained set also carries the full-fibre and source assertions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid ValuedLattice
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows Matrix
open MarkedSystems FormalFlags FlagInterpolation MarkedWires Filter
open JointPlan.Centres JointPlan.ProbeProducts Restriction MeasuredFlags WireSide
open scoped Alphabet

variable {R P ι : Type} [CommRing R] [Tangent.Current] [Finite ι]
    {D : Bare R P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}
    {win wa : D.Window d} {I X O : FI} {h t r : ℕ}
    {b : CentralBand} {c a : WireSide D.root.n h t r b}
    {B : Scales.Band} {energy : ℝ} {w : ℕ → ℕ} {C : ℝ} {n : ℕ}
    {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (L : LiftPairing (S := S) E K) {v : ℕ → K →+* ℂ} {H : Ranks.Hodge h t r}
    {T : ∀ i, L.Γ i → Option (LiftMatrices D.root.n I X O h t r)}
    [IsAlgClosed K] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
    {D₀ : ∀ i, L.Γ i → Reference h t → ℝ}

attribute [local instance] LiftPairing.fibreNonempty

set_option maxHeartbeats 400000 in
/-- Apply to the middle conjunct of `PhysicalLayer.factorial_displays`
with the same local arc at each representative. The raw entries are
totalized as pairs, keeping their actual nomination on every retained
label. The two estimates are for the original physical displays. -/
theorem physical_landings (hs : win.Specializes) (ha : wa.Specializes) (wt : D.root.n.α → ℤ)
    {μ : D.root.n.α → ℝ} (mark : ∀ j, μ j = (wt j : ℝ) / 2)
    {K₁ : ℕ → ℕ} {α : ℝ} {good : ℕ → Prop} {u : Scales.Rounded K₁ α good}
    {l : Filter ℕ} [NeBot l] (free : l ≤ atTop) {ready : ℕ → ℚ → ℚ → ℕ → Prop}
    {a₁ s₁ : ℝ} (ret : u.RetainedPair B l ready a₁ s₁)
    (pb pa : ∀ i, L.Γ i → P) (δ : ∀ i, L.Γ i → Fin h → ℤ) {C₀ : ℝ} {n₀ : ℕ} :
    let σ := fun i => (ret.σ i : ℝ)
    let F := L.pairedFrame c a v energy w u.k σ C n T D₀
    let Block := LiftPairing.BlockInput c a B energy v w u.k σ C₀ n₀ H I X O
    let localArc := fun i (x : L.Γ i) => wa.rebase (a.basis.pathGL (PeriodFlags.translateGL t (δ i x)))
    (∀ᶠ i in l, F.good i = Set.univ ∧ ∀ x, ∃ z, T i x = some z ∧ z.H = H ∧
      win.Source (pb i x) z.common ∧ (localArc i x).Source (pa i x) z.arc ∧
      z.common.moving = μ ∧ z.arc.moving = μ ∧
      ∃ (s : Block i) (q : z.Nomination c a B energy (w i) (u.k i)),
        AtBoth win (localArc i x) (pb i x) (pa i x) s ∧ s.Matches z q) →
    ∃ retained ∈ l, ∃ tab : ∀ i, L.Γ i → Σ z : LiftMatrices D.root.n I X O h t r,
      RawBlocks z.common × RawBlocks z.arc,
      (∀ i ∈ retained, F.good i = Set.univ ∧ ∀ x, ∃ z, T i x = some z ∧ z.H = H ∧
        win.Source (pb i x) z.common ∧ (localArc i x).Source (pa i x) z.arc ∧
        ∃ (s : Block i) (q : z.Nomination c a B energy (w i) (u.k i)),
          AtBoth win (localArc i x) (pb i x) (pa i x) s ∧ s.Matches z q ∧ tab i x = ⟨z, q.common, q.arc⟩) ∧
      ∀ i ∈ retained, ∀ x,
        let q := tab i x
        win.Lands (pb i x) q.2.1.activeMoving q.2.1.dormantMoving ∧
        (localArc i x).Lands (pa i x) q.2.2.activeMoving q.2.2.dormantMoving ∧
        (∀ j, q.1.common.moving j = (wt j : ℝ) / 2) ∧
        (∀ j, q.1.arc.moving j = (wt j : ℝ) / 2) ∧
        FullLift.bounded b.radius (LongBlocks.ofRaw q.1.data energy q.2.1) (F.mainFlags i x) ∧
        FullLift.bounded b.radius (LongBlocks.ofRaw q.1.data energy q.2.2) (F.arcFlags i x) := by
  classical
  intro σ F Block localArc given
  let keep := fun i x (s : Block i) =>
    AtBoth win (localArc i x) (pb i x) (pa i x) s ∧ s.μ = μ ∧ s.ν = μ
  let retained := {i | F.good i = Set.univ ∧ (2 ≤ u.k i ∧ 1 / 2 ≤ σ i) ∧
    ∀ x, ∃ z, T i x = some z ∧ z.H = H ∧
      ∃ (s : Block i) (q : z.Nomination c a B energy (w i) (u.k i)), keep i x s ∧ s.Matches z q}
  have large : retained ∈ l := by
    have grow := u.increasing.tendsto_atTop.mono_left free
    filter_upwards [given, grow.eventually_ge_atTop 2] with i hi hi₂
    have half : 1 / 2 ≤ σ i := le_trans (by norm_num : (1 / 2 : ℝ) ≤ 7 / 10)
      (B.admitted_common (ret.admits i)).floor.le
    refine ⟨hi.1, ⟨hi₂, half⟩, fun x => ?_⟩
    obtain ⟨z, hz, hH, -, -, left, right, s, q, both, m⟩ := hi.2 x
    exact ⟨z, hz, hH, s, q, ⟨both, m.moving.symm.trans left, m.arcMoving.symm.trans right⟩, m⟩
  let Raw := Σ z : LiftMatrices D.root.n I X O h t r, RawBlocks z.common × RawBlocks z.arc
  have populated : Nonempty Raw := by
    obtain ⟨i, hi⟩ := Filter.nonempty_of_mem large
    let x : L.Γ i := Classical.arbitrary _
    obtain ⟨z, _, _, _, q, _⟩ := hi.2.2 x
    exact ⟨⟨z, q.common, q.arc⟩⟩
  have pick (i : ℕ) (x : L.Γ i) : ∃ row : Raw, i ∈ retained →
      ∃ z, T i x = some z ∧ z.H = H ∧
        ∃ (s : Block i) (q : z.Nomination c a B energy (w i) (u.k i)),
          keep i x s ∧ s.Matches z q ∧ row = ⟨z, q.common, q.arc⟩ := by
    by_cases hi : i ∈ retained
    · obtain ⟨z, hz, hH, s, q, h, m⟩ := hi.2.2 x
      exact ⟨⟨z, q.common, q.arc⟩, fun _ => ⟨z, hz, hH, s, q, h, m, rfl⟩⟩
    · exact ⟨Classical.choice populated, fun h => (hi h).elim⟩
  choose tab read using pick
  refine ⟨retained, large, tab, fun i hi => ⟨hi.1, fun x => ?_⟩, fun i hi x => ?_⟩
  · obtain ⟨z, hz, hH, s, q, h, m, eq⟩ := read i x hi
    have spec : (localArc i x).Specializes := ha
    obtain ⟨src, src'⟩ := h.1.sources hs spec m
    exact ⟨z, hz, hH, src, src', s, q, h.1, m, eq⟩
  · obtain ⟨z, hz, _, s, q, h, m, eq⟩ := read i x hi
    have spec : (localArc i x).Specializes := ha
    obtain ⟨src, src'⟩ := h.1.sources hs spec m
    have hx : x ∈ F.good i := by rw [hi.1]; exact Set.mem_univ _
    obtain ⟨z', hz', _, valid⟩ :=
      (L.mem_pairedFrame_good c a v energy w u.k σ C n T D₀ i x).mp hx
    have e := Option.some.inj (hz'.symm.trans hz)
    subst z'
    obtain ⟨left, right, _⟩ := L.pairedFrame_at c a v energy w u.k σ C n T D₀ hz
    obtain ⟨hk, hσ⟩ := hi.2.1
    obtain ⟨mc, ac, dc, _⟩ := (c.estimated z.data energy (w i) z.common valid.common).bounds hk hσ
    obtain ⟨ma, aa, da, _⟩ := (a.estimated z.data energy (w i) z.arc valid.arc).bounds hk hσ
    rw [eq]
    refine ⟨(win.source_iff_lands hs q.common).mp src,
      ((localArc i x).source_iff_lands spec q.arc).mp src', ?_, ?_, ?_⟩
    · exact fun j => (congrFun (m.moving.trans h.2.1) j).trans (mark j)
    · exact fun j => (congrFun (m.arcMoving.trans h.2.2) j).trans (mark j)
    · change F.mainFlags i x = _ at left
      change F.arcFlags i x = _ at right
      rw [left, right]
      exact ⟨⟨LongBlocks.reads_ofRaw z.data energy q.common c (w i), ac, dc, mc⟩,
        ⟨LongBlocks.reads_ofRaw z.data energy q.arc a (w i), aa, da, ma⟩⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window
