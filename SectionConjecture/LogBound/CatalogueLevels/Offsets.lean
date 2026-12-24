import SectionConjecture.LogBound.CatalogueLevels.Charges

/-!
# One offset for moving tests on all sufficiently fine meshes

Section 23.8. Test indices can change on an arbitrary subsequence of meshes.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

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

variable [Algebra f.π.F ℂ]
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
open Flags SignedSamples RowExtension RowAssembly
open MarkedCatalogue
variable [HasFullValueGroup] {pool : Fountain p}
  {w P d v R} {M M' α σ f₀ L : ℝ} {e : Envelope} {N : ℕ}

omit [HasFullValueGroup] in
/-- To get a uniform offset, it suffices to find bounded
offsets infinitely often for every moving test on every
subsequence. No embedding of the test sets into one another
is needed. A mesh with no tests costs nothing. -/
theorem offsets {I : ℕ → Type*} {B : ∀ n, I n → ℝ → Prop}
    (h : ∀ u : ℕ → ℕ, StrictMono u → ∀ x : ∀ m, I (u m),
      ∃ M : ℝ, ∃ᶠ m in atTop, B (u m) (x m) M) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ x, ∃ L ≤ M, B n x L := by
  by_contra! h'
  have bad (m : ℕ) : ∃ n, m ≤ n ∧ ∃ x, ∀ L ≤ (m : ℝ), ¬B n x L :=
    frequently_atTop.mp (h' m) m
  choose u hu x hx using bad
  obtain ⟨v, hv, hu'⟩ := strictMono_subseq_of_id_le hu
  obtain ⟨M, hM⟩ := h (u ∘ v) hu' (fun i => x (v i))
  have ht : Tendsto (fun i => (v i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hv.tendsto_atTop
  obtain ⟨i, hi, hle⟩ := (hM.and_eventually (ht.eventually (eventually_ge_atTop M))).exists
  exact hx (v i) M hle hi

/-- Uniform prices for one replica. The two families of tests
can have different witness bounds and different good meshes in
the subsequence argument. -/
theorem combine (T : Series w P d v R pool N) (j : ℕ) (f₀ L : ℝ)
    (hc : ∀ u : ℕ → ℕ, StrictMono u → ∀ x : ∀ m, (T (u m) j).I,
      ∃ M : ℝ, ∃ᶠ m in atTop, ∃ a s, r.window.admits a s ∧
        ((T (u m) j).common (x m)).Fits e M a s)
    (ha : ∀ u : ℕ → ℕ, StrictMono u → ∀ y : ∀ m, (T (u m) j).J,
      ∃ M : ℝ, ∃ᶠ m in atTop,
        r.window.admits ((T (u m) j).α (y m)) ((T (u m) j).σ (y m)) ∧
        ((T (u m) j).arc (y m)).Fits e M) :
    ∃ M : ℝ, ∀ᶠ n in atTop, (T n j).Fits (allowance e f₀ L) M := by
  obtain ⟨A, hA⟩ := offsets (I := fun n => (T n j).I)
    (B := fun n x M => ∃ a s, r.window.admits a s ∧ ((T n j).common x).Fits e M a s) hc
  obtain ⟨B, hB⟩ := offsets (I := fun n => (T n j).J)
    (B := fun n y M => r.window.admits ((T n j).α y) ((T n j).σ y) ∧
      ((T n j).arc y).Fits e M) ha
  refine ⟨max A B, ?_⟩
  filter_upwards [hA, hB] with n hn hn'
  constructor
  · intro x
    obtain ⟨m₀, hm, a, s, hs, hf⟩ := hn x
    exact ⟨a, s, hs, four hf (hm.trans (le_max_left _ _)) f₀ L⟩
  · intro y
    obtain ⟨m₀, hm, hs, hf⟩ := hn' y
    exact ⟨hs, five hf (hm.trans (le_max_right _ _)) f₀ L⟩

end
end SectionConjecture.LogBound.CatalogueLevels
