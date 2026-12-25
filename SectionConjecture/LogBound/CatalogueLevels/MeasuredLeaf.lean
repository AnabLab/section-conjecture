import SectionConjecture.LogBound.RecoveredTables.Measured
import SectionConjecture.LogBound.CatalogueLevels.Layers
import SectionConjecture.LogBound.JointInputs.Replica
import SectionConjecture.LogBound.Simultaneous.Stage

/-!
# Field comparisons with measured leaves

Lemma 17.1 (`lem:table`), Theorem 19.1 (`thm:pair5`), §23.8 and Appendix A (`eq:realucal`): the
comparisons on the grid (`CatalogueLevels.OnGrid`, `ChosenModes.Ready`, `ChosenModes.Comparisons`,
`ChosenModes.Pass`, `Simultaneous.Good`, `JointInputs.Replica`) with the displays at each leaf
given by the measured data of `RecoveredTables.measured` for the lifts
`SignalReadings.lifts P w t₀ ω G x` fixed at the common wires stage and the addresses subject to
a condition `Simultaneous.Tie`, and the proofs that these give the original comparisons.
-/

namespace SectionConjecture.LogBound.RecoveredTables

noncomputable section
open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open SignalReadings
open OperandTests JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction
local instance leafRecoveredTablesPresentation : Presentation.Sound := Presentation.Sound.holds
local instance leafRecoveredTablesValuedLatticeLaws [HasFullValueGroup] : ValuedLatticeLaws :=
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
`eq:realucal`; RecoveredTables/Measured.lean `measured`): two repetitions of the lifts, the
programs of the five pairs, their receiver and source points close to the compiled points, the
targets at the angle, the signal scale `uSig`, the displays of the transport, the ray sizes and
the corrections bounded by `ε`. -/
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
      RaySizes.raw (k i) T t b' * RaySizes.energy ((P i).registers.reference a) (2 * ((P i).s + 4))) ∧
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

end
end SectionConjecture.LogBound.RecoveredTables

namespace SectionConjecture.LogBound.JointInputs

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning JointPlan RowLaws
open Hubs UnitGrid Realization
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
open MeasuredFlags

variable {Bm : Model} {h d q N m : ℕ} {v : RowLaws.Batch Bm h N q}
  {r : Reports v} {sel : ℕ → ℕ}
  {u : (v.stage.T.retain sel).experiment.Outcome} {σ kr : ℝ} {z : Regime}
  {p : ℕ} [Fact p.Prime] {i : ℕ} {place : Reverse.Place p}
  {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]

/-- **A replica with measured displays** (Theorem 19.1, Lemma 17.1, §23.8): the book and the receiver lists of `Replica`, and at every good phase the addresses of
the five tests, satisfying the condition `A`, and, for every chosen tuple of units and every
request, one raw transport of the
size of the request with the measured data (`RecoveredTables.Measures`) for the lifts
`SignalReadings.lifts P k t ω G x`, at the scale `k i > 1`, with the uniform constants
`0 ≤ β < σ`, `0 ≤ B`, `ε (ε + 2B) ≤ (σ − β)²`, the nonnegative distances `x` and their mean
bound `B²`. -/
structure ReplicaLeaf (place : Reverse.Place p) (r : Reports v) (sel : ℕ → ℕ)
    (u : (v.stage.T.retain sel).experiment.Outcome) (m : ℕ)
    (P : ℕ → Flags.Presentation) (k : ℕ → ℕ) (t T : ℝ) (b' : ℕ) (ω : Population Γ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ) (i : ℕ)
    (σ β B ε : ℝ) (z : Regime) (kr : ℝ)
    (A : ∀ j, OperandTests.Addresses r sel u m j d σ → Prop) where
  one_lt : 1 < k i
  T_pos : 0 < T
  β_nonneg : 0 ≤ β
  β_lt : β < σ
  B_nonneg : 0 ≤ B
  ε_le : ε * (ε + 2 * B) ≤ (σ - β) ^ 2
  x_nonneg : ∀ b y, 0 ≤ x i b y
  mean_le : ∀ y, ω.mean (SignalReadings.lifts P k t ω G x).x i (y, .distance) ≤ B ^ 2
  book : ProductDisks.Book z kr v.stage.B.d
  receivers : Lists p h d u.cloud (u.ok m)
  display : ∀ j, (∀ a, Flags.rms ((book.group a).read (angle v.stage.setup sel u j))
      < book.allowance a) →
    letI := place.valuation
    ∃ ta : OperandTests.Addresses r sel u m j d σ, A j ta ∧
      ∀ v₀, receivers.Chosen j v₀ → ∀ ν, ∃ (g : Flags.Transport) (h₀ : g.arc.n = ta.size ν),
        RecoveredTables.Measures P k t T b' ω G x β ε i book.list receivers v₀ ν g
          (h₀.symm ▸ fun a => (ta.rows ν a).ordered)

variable {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t T : ℝ} {b' : ℕ} {ω : Population Γ}
  {G : ∀ i, Set (Γ i)} {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ} {β B ε : ℝ}
  {A : ∀ j, OperandTests.Addresses r sel u m j d σ → Prop}

/-- **The consumer**: the measured displays give the displays of `Replica` (by
`RecoveredTables.measured`). -/
def ReplicaLeaf.replica (e : ReplicaLeaf place r sel u m P k t T b' ω G x i σ β B ε z kr A) :
    Replica place r sel u m (SignalReadings.lifts P k t ω G x) i σ z kr where
  book := e.book
  receivers := e.receivers
  display j hj := by
    obtain ⟨ta, -, hta⟩ := e.display j hj
    refine ⟨ta, ?_⟩
    let _ := place.valuation
    intro v₀ hv ν
    obtain ⟨g, h₀, hm⟩ := hta v₀ hv ν
    exact ⟨SignalReadings.transport
      (OAI.NumberTheory.Transcendence.PeriodBounds.uSig_pos (show 1 < (k i : ℝ) by exact_mod_cast e.one_lt) b' e.T_pos) g, h₀,
      RecoveredTables.Measures.readings e.one_lt e.T_pos e.β_nonneg e.β_lt
      e.B_nonneg e.ε_le e.x_nonneg e.mean_le hm⟩

end
end SectionConjecture.LogBound.JointInputs

namespace SectionConjecture.LogBound.Simultaneous

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RetainedTests RowAssembly.Lists JointInputs
open MeasuredFlags

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance leafSimultaneousDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]

/-- **A condition on the addresses of the leaves** of a schedule: a predicate on the addresses
of the five tests at every retained index, replica, rotation and threshold (instantiated by
`TorusSelection.Recipe.KeyTie`: the addresses read the entries of the recipe). -/
abbrev Tie (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule) :=
  ∀ i m j (σ : ℝ),
    OperandTests.Addresses (retained u i).reports (thin u i) (result u i) m j d σ → Prop

/-- **Success at the replica from measured displays** (Theorem 19.1, Lemma 17.1, §23.8): as
`Good`, with the displays given by measured data for the lifts `SignalReadings.lifts P w t₀ ω G x`
at the scale `w` of the schedule, the time `t₀`, `T = w_i / 2` and `b′ = m + 4`, and the addresses
satisfying the condition `tie`. -/
def GoodLeaf (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)
    (P : ℕ → Flags.Presentation) (t₀ : ℕ) (ω : Population Γ) (Gd : ∀ i, Set (Γ i))
    (xd : ∀ i, Γ i → MeasuredFlags.Reference (2 * f.π.a) d → ℝ) (σ β Bc ε : ℝ) (i m : ℕ)
    (tie : Tie u) : Prop :=
  ∃ v : ReplicaLeaf place (retained u i).reports (thin u i) (result u i) m P
      (Register.schedule u r.round).scale (t₀ : ℝ) (((Register.schedule u r.round).scale i : ℝ) / 2)
      (m + 4) ω Gd xd i σ β Bc ε z (((Register.schedule u r.round).scale i ^ 2 : ℕ) : ℝ)
      (fun j => tie i m j σ),
    ∀ j, v.book.Fits j

/-- The consumer at the replica. -/
theorem GoodLeaf.good {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}
    {P : ℕ → Flags.Presentation} {t₀ : ℕ} {ω : Population Γ} {Gd : ∀ i, Set (Γ i)}
    {xd : ∀ i, Γ i → MeasuredFlags.Reference (2 * f.π.a) d → ℝ} {σ β Bc ε : ℝ} {i m : ℕ}
    {tie : Tie u} (h : GoodLeaf (place := place) u P t₀ ω Gd xd σ β Bc ε i m tie) :
    Good (place := place) u (SignalReadings.lifts P (Register.schedule u r.round).scale (t₀ : ℝ) ω Gd xd)
      σ i m := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v.replica, hv⟩

end
end SectionConjecture.LogBound.Simultaneous

namespace SectionConjecture.LogBound.ChosenModes

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open CalibratedSides MeasuredFlags

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance leafChosenModesOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance leafChosenModesDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}
  {N l₀ : ℕ} {P : RegionData (Register.schedule u r.round) N l₀}
  {A : P.fields.E.calibration.Amplitudes} {σ : ℝ}
  {π : ℕ → Demand} {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]

/-- `Pass` with the leaf `Simultaneous.GoodLeaf` (measured displays). -/
def PassLeaf (T : P.Trials) (π : ℕ → Demand) (A : P.fields.E.calibration.Amplitudes)
    (Pr : ℕ → Flags.Presentation) (t₀ : ℕ) (ω : Population Γ) (Gd : ∀ i, Set (Γ i))
    (xd : ∀ i, Γ i → MeasuredFlags.Reference (2 * f.π.a) d → ℝ) (β Bc εm σ : ℝ)
    (tie : Simultaneous.Tie u) : Prop :=
  ∃ keep : ℕ → ℕ → Prop, (∀ n, ∀ᶠ i in P.fields.L.toFilter, keep n i) ∧
    ∀ s, Sequence A P.fields.ok keep s → Paid T A s → Balanced P π A s →
      ∃ j, ∀ᶠ m in atTop, Eligible T A (s j) m →
        Simultaneous.GoodLeaf (place := place) u Pr t₀ ω Gd xd σ β Bc εm (s j) m tie

theorem PassLeaf.pass {T : P.Trials} {Pr : ℕ → Flags.Presentation} {t₀ : ℕ} {ω : Population Γ}
    {Gd : ∀ i, Set (Γ i)} {xd : ∀ i, Γ i → MeasuredFlags.Reference (2 * f.π.a) d → ℝ}
    {β Bc εm : ℝ} {tie : Simultaneous.Tie u}
    (h : PassLeaf (place := place) T π A Pr t₀ ω Gd xd β Bc εm σ tie) :
    Pass T π A (SignalReadings.lifts Pr (Register.schedule u r.round).scale (t₀ : ℝ) ω Gd xd) σ := by
  obtain ⟨keep, hk, he⟩ := h
  refine ⟨keep, hk, fun s hs hp hb => ?_⟩
  obtain ⟨j, hj⟩ := he s hs hp hb
  exact ⟨j, hj.mono fun m hm he' => (hm he').good⟩

/-- **The comparisons with measured leaves** (Sections 17, 23.8; JointPlan/Centres/Frame 74–108): the wires `K` with their fits; at the common `K, H` stage the presentation
`P_i` of the wires at the scale `w_i` of the schedule (common levels, origin), the population
`Γ, ω`, the good lifts and the distances, and uniform constants `β, B, ε`; the lifts
`H = SignalReadings.lifts P w t₀ ω G x`, regular, with the tables; and for short registers the
trials whose leaves are measured displays for these very lifts. -/
structure ComparisonsLeaf (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)
    (F : Realization.Bands) (ε : ℝ) (R₀ t₀ : ℕ) (δ : ℝ)
    (P : RegionData (Register.schedule u r.round) N l₀)
    (π : ℕ → Demand) (A : P.fields.E.calibration.Amplitudes) (tie : Simultaneous.Tie u) where
  K : Wires F ε (2 * f.π.a) d (Register.schedule u r.round).scale
  fits : K.Fits (Register.retained u r.round).k P.fields.L.toFilter
  Γ : ℕ → Type
  [finΓ : ∀ i, Fintype (Γ i)]
  ω : Population Γ
  Gd : ∀ i, Set (Γ i)
  xd : ∀ i, Γ i → MeasuredFlags.Reference (2 * f.π.a) d → ℝ
  β : ℝ
  Bc : ℝ
  εm : ℝ
  regular : (SignalReadings.lifts
      (fun i => (K.P ((Register.schedule u r.round).scale i)).presentation (F.common.levels ε)
        (DigitBlocks.origin (2 * f.π.a) d))
      (Register.schedule u r.round).scale (t₀ : ℝ) ω Gd xd).Regular P.fields.L.toFilter
  table : Tables K (SignalReadings.lifts
      (fun i => (K.P ((Register.schedule u r.round).scale i)).presentation (F.common.levels ε)
        (DigitBlocks.origin (2 * f.π.a) d))
      (Register.schedule u r.round).scale (t₀ : ℝ) ω Gd xd) r.window.toBand
    (Register.retained u r.round).k (Register.retained u r.round).depth R₀ t₀ P.fields.L.toFilter
  test : K.Short (Register.retained u r.round).k P.fields.L.toFilter →
    ∀ η : ℝ, 0 < η → ∃ T : P.Trials, PassLeaf (place := place) T π A
      (fun i => (K.P ((Register.schedule u r.round).scale i)).presentation (F.common.levels ε)
        (DigitBlocks.origin (2 * f.π.a) d)) t₀ ω Gd xd β Bc εm (δ / 100 + η) tie

attribute [instance] ComparisonsLeaf.finΓ

variable {F : Realization.Bands} {ε δ : ℝ} {R₀ t₀ : ℕ} {tie : Simultaneous.Tie u}

/-- The consumer for the comparisons. -/
def ComparisonsLeaf.comparisons (v : ComparisonsLeaf (place := place) u F ε R₀ t₀ δ P π A tie) :
    Comparisons u F ε R₀ t₀ δ P π A where
  K := v.K
  fits := v.fits
  H := SignalReadings.lifts
      (fun i => (v.K.P ((Register.schedule u r.round).scale i)).presentation (F.common.levels ε)
        (DigitBlocks.origin (2 * f.π.a) d))
      (Register.schedule u r.round).scale (t₀ : ℝ) v.ω v.Gd v.xd
  regular := v.regular
  table := v.table
  test hs η hη := (v.test hs η hη).imp fun _ hT => hT.pass

/-- `Ready` with measured leaves. -/
def ReadyLeaf (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)
    (F : Realization.Bands) (ε : ℝ) (R₀ t₀ : ℕ) (δ : ℝ)
    (P : RegionData (Register.schedule u r.round) N l₀) (π : ℕ → Demand)
    (tie : Simultaneous.Tie u) : Prop :=
  ∀ A : P.fields.E.calibration.Amplitudes,
    (∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := Register.schedule u r.round) P.fields.ok i (A.m i)) →
    (∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := Register.schedule u r.round) (impose P π).fields.ok i (A.m i)) →
    Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u r.round).k i))
      P.fields.L.toFilter atTop →
    Nonempty (ComparisonsLeaf (place := place) u F ε R₀ t₀ δ P π A tie)

theorem ReadyLeaf.ready (h : ReadyLeaf (place := place) u F ε R₀ t₀ δ P π tie) :
    Ready u F ε R₀ t₀ δ P π :=
  fun A h₁ h₂ h₃ => (h A h₁ h₂ h₃).map ComparisonsLeaf.comparisons

end
end SectionConjecture.LogBound.ChosenModes

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open CalibratedSides ThermalSamples

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance leafCatalogueLevelsOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance leafCatalogueLevelsDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance leafCatalogueLevelsArena : Arena.Facts := Arena.Facts.holds

/-- **The field comparisons on the grid with measured leaves** (Theorem 19.1, §23.8;
`OnGrid` with `ChosenModes.ReadyLeaf`). -/
def OnGridLeaf (F : Realization.Bands) (ε : ℝ) (R₀ t₀ N l₀ : ℕ) (δ : ℝ)
    (V : ThermalSamples.Series u) (tie : Simultaneous.Tie u) : Prop :=
  ∀ v : Grid.Rates, ∃ L : Ultrafilter ℕ, ∃ hl : L.toFilter ≤ atTop,
    ∀ g : GridInputs.Layer (input u V hl) N v, ∀ b : g.frame.Budget l₀,
      ∃ (a : ℝ) (h : 0 ≤ a) (c x y : ℝ),
        ∀ M : b.Radii c, x ≤ M.C → y ≤ M.D →
          ∃ T : b.ListAt a c, ∃ π : ℕ → Demand,
            ChosenModes.ReadyLeaf (place := place) u F ε R₀ t₀ δ
              (⟨input u V hl, v, g, b, a, h, c, M, T⟩ :
                RegionData (Register.schedule u r.round) N l₀) π tie

variable {u} {F : Realization.Bands} {ε δ : ℝ} {R₀ t₀ N l₀ : ℕ}

/-- The consumer on the grid. -/
theorem OnGridLeaf.onGrid {V : ThermalSamples.Series u} {tie : Simultaneous.Tie u}
    (h : OnGridLeaf u F ε R₀ t₀ N l₀ δ V tie) :
    OnGrid u F ε R₀ t₀ N l₀ δ V := by
  intro v
  obtain ⟨L, hl, hL⟩ := h v
  refine ⟨L, hl, fun g b => ?_⟩
  obtain ⟨a, ha', c, x, y, hM⟩ := hL g b
  refine ⟨a, ha', c, x, y, fun M hx hy => ?_⟩
  obtain ⟨T, π, hR⟩ := hM M hx hy
  exact ⟨T, π, hR.ready⟩

end
end SectionConjecture.LogBound.CatalogueLevels
