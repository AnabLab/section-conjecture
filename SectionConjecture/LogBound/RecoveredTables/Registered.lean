import SectionConjecture.LogBound.RecoveredTables.Measured
import SectionConjecture.LogBound.OperandTests.Phase
import SectionConjecture.LogBound.MarkedCatalogue.Addresses
import SectionConjecture.LogBound.ValuedWindow.RowsCongr

/-!
# Measured data on raw pairs, and their registration

Lemma 17.1 (`lem:table`), Theorem 19.1 (`thm:pair5`), Lemmas 22.4 and 23.2, §23.8 and
Appendix A (`eq:realucal`). `Measures` collects the measured data at one request for five pairs
of signed trials, and `Measures.readings` turns it into the readings of
`RecoveredTables.measured`.

The registration step (`registered`): measured data for raw pairs of trials on the book of the
reports give addresses on the reports (`OperandTests.Addresses`) whose ordered pairs carry the
same measured data, for every chosen tuple of units. Each block of a raw pair is the actual
reading of an entry of the book (`JointPlan.Uses`).
- The weights of a raw pair are constant: the programs of one chosen tuple price every mesh point
  of both orders at one weight.
- The lookups of `MarkedCatalogue.addresses` read the same blocks on the successful tail.
- The rows of the programs carry over by `ValuedWindow.Rows.nonempty_congr`, with the same
  receiver and source programs, so the measured points are unchanged (blueprint
  `Proof-PrescribedRows.md` §12, at commit b22956da).
-/

namespace SectionConjecture.LogBound.RecoveredTables

noncomputable section
open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open SignalReadings
open OperandTests JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction
local instance registeredPresentation : Presentation.Sound := Presentation.Sound.holds
local instance registeredValuedLatticeLaws [HasFullValueGroup] : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {l n p h d m i j : ℕ} [Fact p.Prime] {σ : ℝ} {a : Test}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {c : Catalogue w} {C : ComplexList w.B.d}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d}

attribute [local instance] Programs.localSize Programs.complexSize
variable [HasFullValueGroup]

open MeasuredFlags
open scoped Classical

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open OAI.NumberTheory.Transcendence.PeriodBounds
variable {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]

/-- **The measured data at one request** (Lemma 17.1 `lem:table`, Theorem 19.1, Appendix A
`eq:realucal`; `RecoveredTables.measured`). It consists of:
- two repetitions of the lifts and the programs of the five pairs;
- receiver and source points close to the compiled points, and the targets at the angle;
- the signal scale `uSig` and the displays of the transport;
- the ray sizes and the corrections bounded by `ε`. -/
def Measures (P : ℕ → Flags.Presentation) (k : ℕ → ℕ) (t T : ℝ) (b' : ℕ) (ω : Population Γ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ) (β ε : ℝ) (i : ℕ)
    (C : ComplexList w.B.d) (L : Lists p h d r.cloud (r.ok m)) (u : ∀ i ν, Torus p (L.dim i ν))
    (ν : Request h d) (g : Flags.Transport) (pairs : ∀ a, Pair c s r m j a g.arc.n σ) : Prop :=
  ∃ (b₀ b₁ : (lifts P k t ω G x).Repetition i g.arc.n)
    (pr : ∀ a, OperandTests.Programs (pairs a) L u ν)
    (z : ∀ a, OperandTests.Points (pr a).receiver)
    (y z' : ∀ a, OperandTests.Points (pr a).source),
    (∀ a, (z a).Close (compiled _) σ) ∧ (∀ a, (compiled _).Close (y a) β) ∧
    (∀ a, (y a).Targets (z' a) C (Planning.angle w s r j) σ) ∧
    (∀ a, (pairs a).Rp = uSig (k i) b' T) ∧ (∀ a, SignalReadings.Displays g a (z a)) ∧
    (∀ a yy, dist (g.arc.atlas yy).cold (g.arc.reference a yy) ^ 2 =
      RaySizes.raw (k i) T t b' *
        RaySizes.energy ((P i).registers.reference a) (2 * ((P i).s + 4))) ∧
    (∀ a, rms ((z' a).distances - fun jj =>
      x i ((if a = Test.H then b₁ else b₀).index jj) (MeasuredFlags.Reference.probe ν a)) ≤ ε)

variable {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t T : ℝ} {b' : ℕ}
    {ω : Population Γ} {G : ∀ i, Set (Γ i)}
    {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ} {g : Flags.Transport}
    {pairs : ∀ a, Pair c s r m j a g.arc.n σ} {β B ε : ℝ}

/-- The readings of the measured data (`measured`). -/
theorem Measures.readings (hk : 1 < k i) (hT : 0 < T)
    (hb : 0 ≤ β) (hσ : β < σ) (hn : 0 ≤ B)
    (hε : ε * (ε + 2 * B) ≤ (σ - β) ^ 2)
    (hx : ∀ b y, 0 ≤ x i b y)
    (hB : ∀ y, ω.mean (lifts P k t ω G x).x i (y, .distance) ≤ B ^ 2)
    (hm : Measures P k t T b' ω G x β ε i C L u ν g pairs) :
    Nonempty (OperandTests.Readings (lifts P k t ω G x) i C L u ν
      (transport (uSig_pos (show 1 < (k i : ℝ) by exact_mod_cast hk) b' hT) g) pairs) := by
  obtain ⟨b₀, b₁, pr, z, y, z', h₀, h₁, h₂, hr, hp, hs, hc⟩ := hm
  exact measured hk hT hb hσ hn hε hx hB b₀ b₁ pr z y z' h₀ h₁ h₂ hr hp hs hc

/-- The programs of a pair price every mesh point of both orders at one weight. -/
theorem Measures.weights {N : ℕ} {pairs : ∀ a, Pair c s r m j a N σ} (h₀ : g.arc.n = N)
    (hm : Measures P k t T b' ω G x β ε i C L u ν g (h₀.symm ▸ pairs)) (a : Test) :
    ∃ W, 0 < W ∧ (∀ q, (pairs a).forward.weight q = W) ∧ ∀ q, (pairs a).reverse.weight q = W := by
  subst h₀
  obtain ⟨-, -, pr, -⟩ := hm
  by_cases hQ : Nonempty (pairs a).t.mesh.Q
  · obtain ⟨q₀⟩ := hQ
    have hp : ∀ q, (pairs a).forward.weight q = _ := (pr a).plus
    have hm : ∀ q, (pairs a).reverse.weight q = _ := (pr a).minus
    exact ⟨_, (pairs a).forward.positive q₀, fun q => (hp q).trans (hp q₀).symm,
      fun q => (hm q).trans (hp q₀).symm⟩
  · exact ⟨1, one_pos, fun q => (hQ ⟨q⟩).elim, fun q => (hQ ⟨q⟩).elim⟩

end

section Registration

open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights Filter Sampling SignalReadings MeasuredFlags
open OperandTests JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction RowLaws
local instance registrationPresentation : Presentation.Sound := Presentation.Sound.holds
local instance registrationValuedLatticeLaws [HasFullValueGroup] : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

attribute [local instance] Programs.localSize Programs.complexSize

variable {Bm : Model} {h d q N n m j : ℕ} {v : RowLaws.Batch Bm h N q}
  {r : Reports v} {sel : ℕ → ℕ} {a : Test}
  {u : (v.stage.T.retain sel).experiment.Outcome} {σ : ℝ}
  {p : ℕ} [Fact p.Prime] {L : Lists p h d u.cloud (u.ok m)}
  {v₀ : ∀ i ν, Torus p (L.dim i ν)} {ν : Request h d} [HasFullValueGroup]

/-- The programs of a raw pair carry over to the pair of two lookups which read the same blocks
on the successful tail, at the common weight of the raw trials: the same receiver and source
programs, with the rows carried over by `ValuedWindow.Rows.nonempty_congr`. -/
def Programs.ofLookups {bp : Pair r.book sel u m j a n σ} {W : ℝ} (hW : 0 < W)
    {lf lr : Lookup r sel u m j a n bp.Rp bp.Rc W bp.t}
    (hf : ∀ᶠ i in u.cloud, u.ok m i j → ∀ q, lf.block q i = bp.forward.block q i)
    (hr : ∀ᶠ i in u.cloud, u.ok m i j → ∀ q, lr.block q i = bp.reverse.block q i)
    (hwf : ∀ q, bp.forward.weight q = W) (hwr : ∀ q, bp.reverse.weight q = W)
    (hv : L.Chosen j v₀) (e : Programs bp L v₀ ν) :
    Programs (OperandTests.pair hW lf lr) L v₀ ν where
  α := e.α
  β := e.β
  f := e.f
  g := e.g
  x := e.x
  y := e.y
  P := e.P
  D := e.D
  localSize := e.localSize
  complexSize := e.complexSize
  recv := e.recv
  src := e.src
  many := e.many
  finite := e.finite
  infinite := e.infinite
  same := e.same
  plus q := (hwf q).symm.trans (e.plus q)
  minus q := (hwr q).symm.trans (e.minus q)
  direct q := (ValuedWindow.Rows.nonempty_congr (b := bp.forward.block q) (b' := lf.block q) hv
    (hf.mono fun _ hi ho => (hi ho q).symm)).mp (e.direct q)
  inverse q := (ValuedWindow.Rows.nonempty_congr (b := bp.reverse.block q) (b' := lr.block q) hv
    (hr.mono fun _ hi ho => (hi ho q).symm)).mp (e.inverse q)
  tailP := e.tailP
  tailC := e.tailC

variable {Γ : ℕ → Type} [∀ i, Fintype (Γ i)] {P : ℕ → Flags.Presentation} {k : ℕ → ℕ}
  {t T : ℝ} {b' : ℕ} {ω : Population Γ} {G : ∀ i, Set (Γ i)}
  {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ} {β ε : ℝ} {i : ℕ}
  {C : ComplexList v.stage.B.d}

/-- The measured data of raw pairs carry over to the pairs of lookups which read the same blocks
on the successful tail (`Programs.ofLookups`); all points and estimates are unchanged. -/
theorem Measures.ofLookups {N : ℕ} {bp : ∀ a, Pair r.book sel u m j a N σ} {W : Test → ℝ}
    (hW : ∀ a, 0 < W a) {lf lr : ∀ a, Lookup r sel u m j a N (bp a).Rp (bp a).Rc (W a) (bp a).t}
    (hf : ∀ a, ∀ᶠ i in u.cloud, u.ok m i j → ∀ q, (lf a).block q i = (bp a).forward.block q i)
    (hr : ∀ a, ∀ᶠ i in u.cloud, u.ok m i j → ∀ q, (lr a).block q i = (bp a).reverse.block q i)
    (hwf : ∀ a q, (bp a).forward.weight q = W a) (hwr : ∀ a q, (bp a).reverse.weight q = W a)
    (hv : L.Chosen j v₀) {g : Flags.Transport} (h₀ : g.arc.n = N)
    (hm : Measures P k t T b' ω G x β ε i C L v₀ ν g (h₀.symm ▸ bp)) :
    Measures P k t T b' ω G x β ε i C L v₀ ν g
      (h₀.symm ▸ fun a => OperandTests.pair (hW a) (lf a) (lr a)) := by
  subst h₀
  obtain ⟨b₀, b₁, pr, z, y, z', h₀, h₁, h₂, hRp, hp, hs, hc⟩ := hm
  exact ⟨b₀, b₁, fun a => Programs.ofLookups (hW a) (hf a) (hr a) (hwf a) (hwr a) hv (pr a),
    z, y, z', h₀, h₁, h₂, hRp, hp, hs, hc⟩

/-- **Registration of measured raw pairs** (Lemmas 22.4 and 23.2, §23.8; blueprint
`Proof-PrescribedRows.md` §12, at commit b22956da). Suppose that, when the phase `j` succeeds on
the cloud, there are sizes and raw pairs of signed trials on the book of the reports with measured
data for every chosen tuple of units. Then there are addresses of the five tests on the reports
with the same measured data for every chosen tuple of units.

On a successful phase, the weights are those of the programs at one chosen tuple, and the lookups
are those of `MarkedCatalogue.addresses` for both orders. Otherwise no tuple is chosen, and the
lookups are empty. -/
theorem registered (hσ : 0 < σ)
    (h : (∀ᶠ i in u.cloud, u.ok m i j) → ∃ (n : Request h d → ℕ)
      (bp : ∀ ν a, Pair r.book sel u m j a (n ν) σ),
      ∀ v₀, L.Chosen j v₀ → ∀ ν, ∃ (g : Flags.Transport) (h₀ : g.arc.n = n ν),
        Measures P k t T b' ω G x β ε i C L v₀ ν g (h₀.symm ▸ bp ν)) :
    ∃ ta : Addresses r sel u m j d σ, ∀ v₀, L.Chosen j v₀ → ∀ ν,
      ∃ (g : Flags.Transport) (h₀ : g.arc.n = ta.size ν),
        Measures P k t T b' ω G x β ε i C L v₀ ν g
          (h₀.symm ▸ fun a => (ta.rows ν a).ordered) := by
  by_cases hok : ∀ᶠ i in u.cloud, u.ok m i j
  · obtain ⟨n, bp, hm⟩ := h hok
    obtain ⟨v₁, hv₁⟩ := L.receivers.units.choose j hok
    have hW : ∀ ν a, ∃ W, 0 < W ∧ (∀ q, (bp ν a).forward.weight q = W) ∧
        ∀ q, (bp ν a).reverse.weight q = W := fun ν a => by
      obtain ⟨g, h₀, hg⟩ := hm v₁ hv₁ ν
      exact Measures.weights h₀ hg a
    choose W hW hwf hwr using hW
    have hlf := fun ν a => MarkedCatalogue.addresses (hwf ν a) (bp ν a).first
    have hlr := fun ν a => MarkedCatalogue.addresses (hwr ν a) (bp ν a).second
    choose lf hlf using hlf
    choose lr hlr using hlr
    refine ⟨⟨n, fun ν a => ⟨(bp ν a).I, (bp ν a).tails, (bp ν a).t, (bp ν a).Rp, (bp ν a).Rc,
      W ν a, hW ν a, lf ν a, lr ν a⟩⟩, fun v₀ hv ν => ?_⟩
    obtain ⟨g, h₀, hg⟩ := hm v₀ hv ν
    exact ⟨g, h₀, Measures.ofLookups (hW ν) (hlf ν) (hlr ν) (hwf ν) (hwr ν) hv h₀ hg⟩
  · have hno : ∀ᶠ i in u.cloud, ¬ u.ok m i j := Ultrafilter.eventually_not.mpr hok
    let th : Thresholds (fun e : Empty => e.elim) σ := Thresholds.choose _ hσ
    let lk : ∀ a, Lookup r sel u m j a 0 0 0 1 th := fun _ =>
      { active := fun _ => False
        covered := hno.mono fun _ hi ho => hi ho
        key := fun _ h => h.elim
        same := fun _ h => h.elim }
    exact ⟨⟨fun _ => 0, fun _ a => ⟨Empty, _, th, 0, 0, 1, one_pos, lk a, lk a⟩⟩,
      fun v₀ hv => (hok (hv.mono fun _ h => h.1)).elim⟩

end Registration

end SectionConjecture.LogBound.RecoveredTables
