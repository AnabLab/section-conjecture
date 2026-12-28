import SectionConjecture.LogBound.SeedEstimates.TranslatedLift
import SectionConjecture.LogBound.SeedEstimates.WindowPathRanks
import SectionConjecture.LogBound.SeedEstimates.TorusBlock
import SectionConjecture.LogBound.SeedEstimates.MarkedFactorial
import SectionConjecture.LogBound.Scales.RetainedPair

/-!
# The retained block test on the fixed factorial register

The two windows, the point and generator slots and the price are fixed before
the retained exponents. The input chart and both locations may vary over the
whole fibre. Compactness on the common landing set pays for its logarithms.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Transport Function JointPlan.Centres JointPlan.Centres.WireSide
open JointPlan.Centres.Restriction MarkedWires Equations.Jet MeasuredFlags Filter
open FactorialColumns (onColumns torusAt chosenValues factorialAllowance eventually_marked_factorial)
open scoped Alphabet

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D Y F s} (a : DisplayColumns p)
    {H : Hall} {K₀ : Type} [Field K₀] [NumberField K₀]
    {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

namespace DisplayColumns

variable (b : a.u.Basis) {band : CentralBand} (forgotten : a.u.forgotten.α → ℝ)
    (poly other : ∀ w, ShortTranslations.Frame h (band.band w).len)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (wb wa : (a.cold.live.table π onto).Window a.cold.live.plan)

set_option maxHeartbeats 400000 in
/-- One pair of blocks per retained representative. The local Betti change
may vary over the fibre. It has no effect on the kernel ranks. -/
theorem eventually_factorial_blocks
    (V G : FI) (J : Ranks.Hodge h d R) (B : Scales.Band) (energy : ℝ)
    (q : Nat.Primes) (m : ℕ) (r : Pass D.1 H) (z : Fin h → C(H.Mark, ℂ))
    (β θ : K₀) (hβ : β ≠ 0) (c : ℕ) (hc : 0 < c)
    (cuts : b.MovingCuts a.marker forgotten) (sa : wa.Specializes)
    (srcb : wb.SourceGoal) (hb : wb.b = 1) (ha : wa.b = 1)
    (db : wb.degreeBound R ≤ band.radius) (da : wa.degreeBound R ≤ band.radius)
    (hm : ∀ (A : HodgeData (FactorialColumns.systems V G a.W h d R).shape J) j,
      |Basis.listMarker A energy a.marker j| ≤ band.radius)
    {T : ℝ} (hT : 1 ≤ T) {U U' : Set D.1.Mark} (comp : IsCompact U)
    (offsets : Set (Fin h → ℤ))
    (pair : ∀ pb pa : EmbeddingReturn D.1, pb.y ∈ U → pa.y ∈ U' →
      pb ∈ wb.W ∧ pa ∈ wa.W ∧
      Bare.Window.KernelRanks (a.side b forgotten poly) wb wa pb pa ∧
      (∀ Q : BlockBases (FactorialColumns.systems V G a.W h d R),
        wb.Lands pb Q.moving.tape Q.dormantMoving.tape →
          (a.side b forgotten poly).MovingSimultaneous Q.moving T ∧
          (a.side b forgotten poly).MovingSimultaneous Q.dormantMoving T) ∧
      (∀ z₀ ∈ offsets, ∀ Q : BlockBases (FactorialColumns.systems V G a.W h d R),
        (wa.rebase (b.pathGL (PeriodFlags.translateGL d z₀))).Lands pa Q.moving.tape Q.dormantMoving.tape →
          (a.side b forgotten other).MovingSimultaneous Q.moving T ∧
          (a.side b forgotten other).MovingSimultaneous Q.dormantMoving T)) :
    let n := (a.side b forgotten poly).matchedPower 1 2 T
    let C₀ := factorialAllowance (Nat.card V.α) R
    let cost := pairConstant d R 1 n C₀
    ∀ {K₁ : ℕ → ℕ} {t : ℝ} {good : ℕ → Prop} {u : Scales.Rounded K₁ t good}
      {l : Filter ℕ} (_ : l ≤ atTop) {ready : ℕ → ℚ → ℚ → ℕ → Prop} {α₀ σ₀ : ℝ}
      (ret : u.RetainedPair B l ready α₀ σ₀) (v : ℕ → L →+* ℂ) (w : ℕ → ℕ)
      {Γ : ℕ → Type} (pb pa : ∀ i, Γ i → EmbeddingReturn D.1)
      (δ : ∀ i, Γ i → Fin h → ℤ) (test : ∀ i, Γ i → LiftPairing.PairTest h d R),
      let σ := fun i => (ret.σ i : ℝ)
      (∀ᶠ i in l, ∀ x, (pb i x).y ∈ U ∧ (pa i x).y ∈ U' ∧
        δ i x ∈ offsets ∧ a.TestedLift V G J B q m r z β θ hβ c v i (u.k i) (σ i) (pb i x) (pa i x) (δ i x) (test i x)) →
      ∀ᶠ i in l, ∀ x,
        ∃ g : LiftPairing.BlockInput (a.side b forgotten poly) (a.side b forgotten other)
            B energy v w u.k σ cost n J (FixedColumns.equations V G R) (FixedColumns.inputs V R)
            (FixedColumns.output (FactorialColumns.withBasis V) R) i,
          Bare.Window.AtBoth wb (wa.rebase (b.pathGL (PeriodFlags.translateGL d (δ i x))))
            (pb i x) (pa i x) g ∧ g.μ = a.marker ∧ g.ν = a.marker ∧ g.ScalarTapes ∧
            test i x g.data g.main g.arc g.F g.G := by
  intro n C₀ cost K₁ t good u l free ready α₀ σ₀ ret v w Γ pb pa δ test σ lifts
  have grow := u.increasing.tendsto_atTop.mono_left free
  let size := Fintype.card (ListIndex (FactorialColumns.systems V G a.W h d R).shape)
  have paid := grow.eventually (eventually_marked_factorial B q m r z comp R β θ hβ c hc)
  filter_upwards [grow.eventually_ge_atTop 2, grow.eventually_ge_atTop size, paid, lifts]
    with i hk hn price hi
  intro x
  obtain ⟨hp, hq, hoff, geom⟩ := hi x
  unfold TestedLift at geom
  obtain ⟨S, A₀, e, hV, place, ordinary, main, arc, hx, τ, u₀, y', L',
    scales, scale, time, norm, read, read', holds⟩ := geom
  subst V
  obtain ⟨hpb, hpa, ranks, left, right⟩ := pair (pb i x) (pa i x) hp hq
  have pay := price _ _ (ret.admits i) _ hp G a.W A₀ e main hx τ u₀ time scale ordinary norm
  let A := onColumns G a.W A₀ e
  let y := chosenValues B q m (u.k i) main hx (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)) u₀
  let B₀ := PeriodFlags.translateGL d (δ i x)
  let g₀ := b.pathGL B₀
  have eq : (wa.rebase g₀).b = g₀ := by
    simp only [Bare.Window.rebase, ha]
    exact _root_.mul_one g₀
  exact a.torus_block (A := A) (main := main) (arc := arc)
    b forgotten poly other π onto wb (wa.rebase g₀) B energy v w u.k σ C₀ i
    srcb (wa.rebase_source g₀ sa).2 hb (δ i x) eq (pb i x) (pa i x) hpb hpa cuts place ordinary scales
    (ranks.arc_path B₀) db da (hm A)
    hk (ret.admits i) (by rw [pow_one]; exact hn)
    y y' (fun j => z j (r.lift (pb i x).y)) L' (.inr 2) (.inr 5) read read' pay hT left (right (δ i x) hoff)
    (test i x) holds

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
