import SectionConjecture.LogBound.FlagReceivers.Receive
import SectionConjecture.LogBound.EndpointFlags.RelativeReceiver

/-!
# Reading all five pairs for the actual relative transport

Sections 16, 21.7 and 23.8, with the actual relative calculation at each position
(`EndpointFlags.Position.Relative`). This repeats `recover`, `pair`, `located` and `receive`
for `EndpointFlags.Position.relTransport`. The calculated point is `Q(seed)` for the four
common tests and `G(P(input(seed)))` at H. The taps and the references don't change.

* `relCalculation`, `relRecover`: the calculated point and both operands in a single choice of
  coordinates.
* `relPair`, `relLocated`, `relDisplays`: the pairs of the five tests are displayed by the
  actual relative transport, which is the hypothesis of `RecoveredTables.measured`.
* `relReceive`: the analogue of `receive` at the sampled places.
-/

namespace SectionConjecture.LogBound.FlagReceivers

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

open EndpointFlags TapPrices ValuedCenter
open Polylogarithm FinalReturns
open SignalReadings OperandTests Volume
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

section Pair

variable {ι : Type} {W : ValuedEnvironment ι} [ValuedLatticeLaws]
    {X : Type} [PseudoMetricSpace X]

variable (a : Position b K C i h d W X) (c : a.Relative) (j : Test)
    (δ : EndpointFlags.Profile W)

/-- The actual calculated point in the physical register: the common point `Q(seed)`, and the
full arc point `G(P(input(seed)))` at H. -/
def relCalculation : a.run.space W :=
  if j = .H then c.G.act (c.P.act ((Cloud.input a.paths W).act a.seed))
  else c.Q.act a.seed

/-- Both displayed operands with a single choice of coordinates, for the actual relative
calculation. At H the reference and the point are taken after the relabelling. -/
theorem relRecover {y : X} (hy : a.At j y δ 0) :
    Here (tap a j δ) ∧
    relCalculation a c j = a.place.symm (if j = .H then c.endpoint else c.point) ∧
    realize (tap a j δ) = a.place.symm (if j = .H then y else a.ref y) := by
  obtain ⟨hr, -, he⟩ := recover a j δ hy
  refine ⟨hr, ?_, he⟩
  by_cases h : j = .H
  · simp only [relCalculation, ite_eq_left h]
    exact (a.place.symm_apply_apply _).symm
  · simp only [relCalculation, ite_eq_right h]
    exact (a.place.symm_apply_apply _).symm

variable {n : ℕ} (e : Equiv.Perm (Fin n))
    (a : Fin n → Position b K C i h d W X) (c : ∀ k, (a k).Relative) (P : Operands.{1} n)

/-- The registers of the actual calculations may have their own names. -/
def relPair (f : ∀ k, (a (slot e j k)).run.space W ≃ᵢ P.X k) : OperandTests.Points P where
  x k := f k (relCalculation (a (slot e j k)) (c _) j)
  y k := f k (realize (tap (a (slot e j k)) j δ))

/-- The unpermuted arc reference at H, against the actual endpoint, and the four original
references on the common side, against `Q(seed)`, are read in these coordinates. -/
theorem relLocated (f : ∀ k, (a (slot e j k)).run.space W ≃ᵢ P.X k)
    (y : Fin n → X) (h : ∀ k, (a k).At j (y (e k)) δ 0) :
    if j = .H then
      Places (relPair j δ e a c P f) (fun k => (c (e.symm k)).endpoint) y
    else
      Places (relPair j δ e a c P f) (fun k => (c k).point) (fun k => (a k).ref (y (e k))) := by
  have r (k : Fin n) := (relRecover _ (c _) j δ (h (slot e j k))).2
  by_cases hH : j = .H
  · rw [ite_eq_left hH]
    intro k
    refine ⟨fun z => f k ((a (slot e j k)).place.symm z),
      (f k).isometry.comp (a (slot e j k)).place.symm.isometry, ?_, ?_⟩
    · have hs : slot e j k = e.symm k := ite_eq_left hH
      refine congrArg (f k) ((r k).1.trans (congrArg (a (slot e j k)).place.symm ?_))
      rw [ite_eq_left hH]
      exact congrArg (fun m => (c m).endpoint) hs
    · exact congrArg (f k) (by
        simpa only [slot, ite_eq_left hH, e.apply_symm_apply] using (r k).2)
  · rw [ite_eq_right hH]
    intro k
    refine ⟨fun z => f k ((a (slot e j k)).place.symm z),
      (f k).isometry.comp (a (slot e j k)).place.symm.isometry, ?_, ?_⟩
    · have hs : slot e j k = k := ite_eq_right hH
      refine congrArg (f k) ((r k).1.trans (congrArg (a (slot e j k)).place.symm ?_))
      rw [ite_eq_right hH]
      exact congrArg (fun m => (c m).point) hs
    · exact congrArg (f k) (by simpa only [ite_eq_right hH, slot] using (r k).2)

end Pair

section Displays

variable {ι : Type} {W : ValuedEnvironment ι} [ValuedLatticeLaws]
    {X : Type} [PseudoMetricSpace X]

variable (q : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q) (r : Z.inputs.α → MonomialWeights S.Q)
    (hq : ∀ o z, Independent i (q o z)) (hw : ∀ o z, Independent i (w o z))
    (hi : ∀ z, S.sel z ≠ i) (hd : S.D - 1 ≤ d₀)
    {n : ℕ} (hn : 0 < n) (Pr : Flags.Presentation) [Finite Pr.registers.AB]
    (e : Equiv.Perm (Fin n)) (A : Fin n → Flags.Atlas Pr.registers.AB X (2 * (Pr.s + 4)))
    (a : Fin n → Position b K (tape b q w r) i h d W X) (c : ∀ k, (a k).Relative)
    (ht : ∀ j, j ≠ .H → ∀ k, (a k).Tapped j ((A (e k)).ray (Pr.registers.reference j)))
    (δ : EndpointFlags.Profile W)

/-- **The five pairs are displayed by the actual relative transport**, when every tap is
unshifted. This is the hypothesis `Displays` of `RecoveredTables.measured`. -/
theorem relDisplays (j : Test) (P : Operands.{1} n)
    (f : ∀ k, (a (slot e j k)).run.space W ≃ᵢ P.X k)
    (hA : ∀ k, (a k).At j ((A (e k)).ray (Pr.registers.reference j)) δ 0) :
    Displays (Position.relTransport q w r hq hw hi hd hn Pr e A a c ht) j
      (relPair j δ e a c P f) := by
  have hr := relLocated j δ e a c P f (fun z => (A z).ray (Pr.registers.reference j)) hA
  by_cases hj : j = .H
  · subst j
    exact hr
  · unfold Displays
    rw [ite_eq_right hj] at hr ⊢
    exact hr

end Displays

section Receive

open ArcCharts
open Schanuel.Circuit FlagTests TapCoordinates
open PeriodBounds.ExactCosts VolumeComparison Arith
open scoped EmbeddingLaw
open TestedSelection

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {p : ℕ} [Fact p.Prime] {D : Roof qbar Set.univ}
    {β : ChargeScale ℕ} (g : PriceSelection.Fountain p)
    (v : ∀ j, Warm (JointSampling.prime p) (β.t j)) (s : ℕ → Side)
    {X : Type} [MetricSpace X] (R : Ingress Z K h d) (n : ℕ)

local instance : Finite (diagram R n).registers.AB := inferInstanceAs (Finite (Register Z K))

variable (q : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q) (r : Z.inputs.α → MonomialWeights S.Q)
    (hq : ∀ o z, Independent i (q o z)) (hw : ∀ o z, Independent i (w o z))
    (hi : ∀ z, S.sel z ≠ i) (hd : S.D - 1 ≤ d₀)

/-- **One actual relative transport for every test**, including the actual endpoint at H, and
every receiving program on the specified registers, as in `receive`. The actual calculations
`c` at the positions are fixed before the atlas. -/
theorem relReceive {N : ℕ} (hn : 0 < N) (e : Equiv.Perm (Fin N))
    (a : Fin N → Position b K (tape b q w r) i h d (environment β g v s) X)
    (c : ∀ k, (a k).Relative)
    (hs : ∀ j, Split s (fun z => g.deluge.lift.up (v z)) (a j) R n)
    (L : FlagTests.Lease D (JointSampling.prime p) trivial)
    (hv : ∀ᶠ j in β.U, v j ∈ L.good (β.step j) (β.t j))
    {m k T t : ℝ} {l : ℕ} (hm : 0 ≤ m) (hu : 0 ≤ k * T * t)
    (τ : ℕ → ℕ) (ht : ∀ j, β.step j = VolumeComparison.tick (τ j))
    (hc : ∀ j, ∀ᶠ z in β.U, Fintype.card ((a j).run.data z).positions.α =
      pageLen (fun y => (τ y).succ) l z) :
    ∃ (A : Fin N → Flags.Atlas (diagram R n).registers.AB X (2 * (n + 4)))
      (ht : ∀ j, j ≠ .H → ∀ x,
        (a x).Tapped j ((A (e x)).ray ((diagram R n).registers.reference j))),
      let G := Position.relTransport q w r hq hw hi hd hn (diagram R n) e A a c ht
      let δ := window (environment β g v s) (2 * (n + 4)) m (k * T * t) β.step
        (TapDistances.step s (fun z => g.deluge.lift.up (v z)))
      (∀ j k, TapPrices.Here (tap (a k) j δ)) ∧
      (∀ j (P : Operands.{1} N)
        (f : ∀ x, (a (slot e j x)).run.space (environment β g v s) ≃ᵢ P.X x),
        Displays G j (relPair j δ e a c P f)) ∧
      ∀ j x, dist (G.arc.atlas x).cold (G.arc.reference j x) ^ 2 =
        RaySizes.raw k T t l * RaySizes.energy ((diagram R n).registers.reference j)
          (2 * (n + 4)) := by
  obtain ⟨A, hA, hD⟩ := sampled g v s R n e a hs L hv hm hu τ ht hc
  exact ⟨A, fun j _ x => ⟨_, 0, hA j x⟩, fun j k => (recover _ j _ (hA j k)).1,
    fun j P f => relDisplays q w r hq hw hi hd hn (diagram R n) e A a c _ _ j P f (hA j), hD⟩

end Receive

end
end SectionConjecture.LogBound.FlagReceivers
