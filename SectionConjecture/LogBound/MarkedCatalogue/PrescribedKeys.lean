import SectionConjecture.LogBound.MarkedCatalogue.Prescribed
import SectionConjecture.LogBound.MarkedCatalogue.Trials
import SectionConjecture.LogBound.RecoveredTables.StableKeys

/-!
# Recover the two ordered trials from the prescribed marked readings

Theorem 19.1, §23.8 and Proof-PrescribedRows §§7, 9. Work at the issued level,
after eliminating the equality of levels. The raw index is the composition of
the actual thinning and the index of the outcome. The raw estimates are used only
on the square indices of `TorusLevels.retained_isSquare`.
-/

namespace SectionConjecture.LogBound.MarkedCatalogue

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags SignedSamples RowAssembly
variable [HasFullValueGroup] {pool : Fountain p} {D₀ : ℕ}

open Scales RowExtension

open RecoveredTables

namespace Prescribed

variable {w P d v R} {N : ℕ} {a : Cloud w P d v R N}
  {ρ : Prescribed w P d v R D₀} {σ : ℝ}

/-- The chosen alternative and thresholds for each prescribed test. -/
structure Strikes (ρ : Prescribed w P d v R D₀) (j : ℕ) (σ : ℝ) where
  alt : Request (2 * f.π.a) d → LogBound.Test → ρ.A j
  I : Request (2 * f.π.a) d → LogBound.Test → Type
  tails : ∀ ν b, I ν b → Decay
  mesh : ∀ ν b, Thresholds (tails ν b) σ
  listed : ∀ ν b, (mesh ν b).mesh.Q ⊆ ρ.Q j

namespace Strikes

variable (s₀ : Strikes ρ j σ) (hr : ρ.LossReads pool a)

/-- Actual entry, including its order, at the selected alternative. -/
def presc (ν : Request (2 * f.π.a) d) (b : LogBound.Test) (dir : Bool)
    (x : (s₀.mesh ν b).mesh.Q) : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d :=
  ⟨ν, b, s₀.alt ν b, ⟨x.val, s₀.listed ν b x.property⟩, dir⟩

/-- The counts and integer restoring factors are bounded at fixed scale and replica.
The bound and the allowance need only hold on successful samples. -/
def Fits (c₀ n : ℕ) (hn : ρ.start j ≤ n) : Prop :=
  ∀ ν, ρ.len n j ν ≤ c₀ ∧ ∀ b,
    (∃ k : ℕ, k ≤ c₀ ∧ ρ.weight n j ν (s₀.alt ν b) b = k) ∧
    ∀ dir x, ((ρ.table pool a hr).data j n ⟨s₀.presc ν b dir x, hn⟩).allowance ≤
      (s₀.mesh ν b).allowance

variable {sel : ℕ → ℕ}
  {u : ((augmented a (ρ.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ}

/-- Pull back the raw hypotheses to the cloud and take the designated positions
in the table, before fixing lengths and weights or choosing receiver units. -/
def menu (hsel : StrictMono sel) (hok : ∀ᶠ l in u.cloud, u.ok j l j₀)
    (hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1))
    (h : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : ρ.start j ≤ n,
      ∀ z, Success a (ρ.series pool) j (n := n) z → s₀.Fits hr c₀ n hn) :
    Menu (ρ.table pool a hr).reports sel u d j j₀ σ where
  I := s₀.I
  tails := s₀.tails
  mesh := s₀.mesh
  Rp _ _ := (units (P.two w) 0 j).R
  Rc _ _ := (units (P.two w) 0 j).R
  live := {l | u.ok j l j₀ ∧ ∃ hn : ρ.start j ≤ sel (u.index l),
    s₀.Fits hr c₀ (sel (u.index l)) hn}
  large := by
    have ht : Tendsto (fun l => sel (u.index l)) u.cloud.toFilter atTop :=
      (hsel.comp u.asc).tendsto_atTop.mono_left u.free
    filter_upwards [hok, hsq, ht.eventually_ge_atTop (ρ.start j), ht.eventually h] with l ho hs hn hf
    exact ⟨ho, hn, hf hs hn _ (success ho)⟩
  ok _ hl := hl.1
  length l ν := ρ.len (sel (u.index l)) j ν
  price l ν b := ρ.weight (sel (u.index l)) j ν (s₀.alt ν b) b
  lengths ν := by
    refine (Set.finite_Iic c₀).subset ?_
    rintro _ ⟨l, rfl⟩
    obtain ⟨_, hf⟩ := l.property.2
    exact (hf ν).1
  prices ν b := by
    refine ((Set.finite_Iic c₀).image (Nat.cast : ℕ → ℝ)).subset ?_
    rintro _ ⟨l, rfl⟩
    obtain ⟨_, hf⟩ := l.property.2
    obtain ⟨k, hk, he⟩ := ((hf ν).2 b).1
    exact ⟨k, hk, he.symm⟩
  pos l _ ν b := ρ.weight_pos _ _ _ _ _
  entry l hl ν b dir x := by
    let hn : ρ.start j ≤ sel (u.index l) := hl.2.choose
    let e : {_e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ sel (u.index l)} :=
      ⟨s₀.presc ν b dir x, hn⟩
    exact ⟨e, rfl, ρ.table_test hr e, ρ.table_strike hr e, ρ.table_Rp hr e,
      ρ.table_Rc hr e, ρ.table_weight hr e, ((hl.2.choose_spec ν).2 b).2 dir x⟩

variable {s₀ hr} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {h : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : ρ.start j ≤ n,
    ∀ z, Success a (ρ.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
  (e : (s₀.menu hr hsel hok hsq h).Cell)
  {l₀ : ℕ} (hl : l₀ ∈ e.S) (ν : Request (2 * f.π.a) d) (b₁ : LogBound.Test)

/-- Apply the selected reading to the original sample and transport along the
common length equality. This uses the order in the prescription itself. -/
def observed (dir : Bool) (x : (s₀.mesh ν b₁).mesh.Q) : Signed.Block (e.n ν) :=
  let M := s₀.menu hr hsel hok hsq h
  let pos : (ρ.table pool a hr).I j (sel (u.index l₀)) :=
    ⟨s₀.presc ν b₁ dir x, (e.live hl).2.choose⟩
  let y := (ρ.table pool a hr).data j _ pos
  e.length _ hl ν ▸ y.see (sample (augmented a (ρ.series pool)).batch.stage.setup sel u l₀ j₀)
    (success (M.ok l₀ (e.live hl)))

private theorem read_eq (dir : Bool) (x : (s₀.mesh ν b₁).mesh.Q) :
    (e.key ν b₁ dir l₀ hl ((s₀.menu hr hsel hok hsq h).ok _ (e.live hl)) x).read (j := j₀) =
      observed e hl ν b₁ dir x := by
  let pos : (ρ.table pool a hr).I j (sel (u.index l₀)) :=
    ⟨s₀.presc ν b₁ dir x, (e.live hl).2.choose⟩
  let y := (ρ.table pool a hr).data j _ pos
  exact congrArg (fun z : Signed.Block (ρ.len (sel (u.index l₀)) j ν) =>
    (e.length _ hl ν ▸ z : Signed.Block (e.n ν)))
    (y.report_eq (success (s₀.menu hr hsel hok hsq h |>.ok _ (e.live hl))))

/-- Both signs of every block are the actual prescribed readings at this very
sample. No injectivity assumption on numerical report parameters is needed. -/
theorem blocks (x : (s₀.mesh ν b₁).mesh.Q) :
    (e.pair ν b₁).forward.block x l₀ = observed e hl ν b₁ true x ∧
    (e.pair ν b₁).reverse.block x l₀ = observed e hl ν b₁ false x :=
  ⟨(e.blocks hl ν b₁ x).1.trans (read_eq e hl ν b₁ true x),
   (e.blocks hl ν b₁ x).2.trans (read_eq e hl ν b₁ false x)⟩

end Strikes
end Prescribed
end
end SectionConjecture.LogBound.MarkedCatalogue
