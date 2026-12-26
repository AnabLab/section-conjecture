import SectionConjecture.LogBound.TorusLevels.IssuedCopies
import SectionConjecture.LogBound.MarkedCatalogue.MatchedKeys

/-!
# Receiver matching commutes with repetition at the issued keys

Proof-PrescribedRows §§8–9 and Proof-BranchPrograms §5. Extend the
common-to-arc matching at the selected embedding over the copies,
preserving the copy index. Then take the preimage for the negative
receiver entry. The same calculation works in both orders.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.WindowCopies

noncomputable section

variable {N n : ℕ} (c : WindowCopies N n)

theorem match_block (b : Signed.Block n) (t : Equiv.Perm (Fin n)) :
    (c.block b).matchReceiver (c.lift t) = c.block (b.matchReceiver t) := by
  have hm : (c.block b).receiver.minus ∘ (c.lift t).symm =
      (b.receiver.minus ∘ t.symm) ∘ c.index := by
    funext i
    simp [block, terms, Function.comp_def, lift, index]
  unfold Signed.Block.matchReceiver
  rw [hm]
  rfl

variable {A : Type} [Fintype A] {len L : A → ℕ}

/-- Transporting the input length and transporting the issued
length give the same lifted permutation. -/
theorem lift_issued (hl : len = L) (hp : ∀ a, 0 < len a) (hp' : ∀ a, 0 < L a)
    (hm : length len = N) (hm' : length L = N) (a : A) (t : Equiv.Perm (Fin (len a))) :
    (hm ▸ (common hp a).lift t : Equiv.Perm (Fin N)) =
      (issued hp' hm' a).lift (congrFun hl a ▸ t) := by
  subst L
  subst N
  rfl

end
end SectionConjecture.LogBound.WindowCopies

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance matchedCopiesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

attribute [local instance] finite

variable {g P} (a : g.WindowPrograms P d Y)

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

open Flags RecoveredTables Prescribed.Strikes

/-- The matching on the physical enumeration, before padding. -/
abbrev Matching (a : g.WindowPrograms P d Y) (pool : Fountain p)
    (cloud : Cloud w.w P d (g.params i P) Y N) :=
  ∀ j n, a.start j ≤ n → ∀ (ν : Request (2 * f.π.a) d) (y : a.alts j) z,
    Success cloud (a.rows.series pool) j (n := n) z → Equiv.Perm (Fin (a.len n j ν y))

variable (φ : a.Matching pool cloud)

/-- Register the same geometric bijection at every repetition. -/
def padded : a.rows.Alignment pool cloud :=
  fun j n ν y z hz =>
    if hn : a.start j ≤ n then
      (WindowCopies.common (a.positive n j hn ν) y).lift (φ j n hn ν y z hz)
    else Equiv.refl _

variable {a}
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
  (e : (s₀.menu hr hsel hok hsq hf).Cell)

variable {L₀ : Request (2 * f.π.a) d → a.alts j → ℕ}
  (hp : ∀ ν y, 0 < L₀ ν y) (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
  (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test)
  {l₁ : ℕ} (hl : l₁ ∈ e.S) (hfix : a.len (sel (u.index l₁)) j = L₀)

/-- The actual physical correspondence in stable lengths. -/
def physicalOrder (l₁ : ℕ) : Equiv.Perm (Fin (L₀ ν (s₀.alt ν k₀))) := by
  classical
  exact if h : l₁ ∈ e.S ∧ a.len (sel (u.index l₁)) j = L₀ ∧ k₀ = .H then
    let hn : a.start j ≤ sel (u.index l₁) := (e.live h.1).2.choose
    let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l₁ j₀
    let hz := success ((s₀.menu hr hsel hok hsq hf).ok l₁ (e.live h.1))
    congrFun (congrFun h.2.1 ν) (s₀.alt ν k₀) ▸ φ j _ hn ν (s₀.alt ν k₀) z hz
  else Equiv.refl _

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The actual issued alignment is the lift of the permutation at
this successful sample. -/
theorem alignment_eq (hl : l₁ ∈ e.S) (hfix : a.len (sel (u.index l₁)) j = L₀) :
    alignment e hl ν k₀ (a.padded φ) =
      (copies e hp hL ν k₀).lift (physicalOrder φ e (L₀ := L₀) ν k₀ l₁) := by
  classical
  by_cases hk : k₀ = .H
  · let hn : a.start j ≤ sel (u.index l₁) := (e.live hl).2.choose
    have hb : l₁ ∈ e.S ∧ a.len (sel (u.index l₁)) j = L₀ ∧ k₀ = .H := ⟨hl, hfix, hk⟩
    simp only [alignment, padded, ite_eq_left hk, physicalOrder, dite_eq_left hb]
    erw [dite_eq_left hn]
    exact WindowCopies.lift_issued (congrFun hfix ν) (a.positive _ _ hn ν) (hp ν)
      (e.length _ hl ν) (issued_length e hL ν) (s₀.alt ν k₀) _
  · have hb : ¬(l₁ ∈ e.S ∧ a.len (sel (u.index l₁)) j = L₀ ∧ k₀ = .H) :=
      fun h => hk h.2.2
    simp only [alignment, ite_eq_right hk, physicalOrder, dite_eq_right hb]
    have hrfl {N n : ℕ} (hn : n = N) :
        (hn ▸ Equiv.refl (Fin n) : Equiv.Perm (Fin N)) = Equiv.refl _ := by
      subst N
      rfl
    refine (hrfl (e.length _ hl ν)).trans ?_
    ext i
    simp [WindowCopies.lift]

/-- The physical observation after receiver matching. -/
def alignedTrial (L₀ : Request (2 * f.π.a) d → a.alts j → ℕ)
    (dir : Bool) (x : (s₀.mesh ν k₀).mesh.Q) (l₁ : ℕ) :
    Signed.Block (L₀ ν (s₀.alt ν k₀)) :=
  (trial e ν k₀ L₀ dir x l₁).matchReceiver (physicalOrder φ e ν k₀ l₁)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- For both orders of every strike on one cell, the matched
reports are precisely copies of the matched physical observations. -/
theorem aligned_trials (hp : ∀ ν y, 0 < L₀ ν y)
    (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀) :
    ∀ᶠ l in u.cloud, ∀ ν k₀ (x : (s₀.mesh ν k₀).mesh.Q),
      ((matchedCell e (a.padded φ)).pair ν k₀).forward.block x l =
        (copies e hp hL ν k₀).block (alignedTrial φ e ν k₀ L₀ true x l) ∧
      ((matchedCell e (a.padded φ)).pair ν k₀).reverse.block x l =
        (copies e hp hL ν k₀).block (alignedTrial φ e ν k₀ L₀ false x l) := by
  filter_upwards [show ∀ᶠ l in u.cloud, l ∈ e.S from e.mem, hL, trials e hp hL] with l hl hfix ht
  intro ν k₀ x
  obtain ⟨hfwd, hrev⟩ := aligned_blocks e hl ν k₀ (a.padded φ) x
  obtain ⟨hf', hr'⟩ := blocks e hl ν k₀ x
  obtain ⟨hf, hr⟩ := ht ν k₀ x
  rw [hfwd, hrev, ← hf', ← hr', hf, hr, alignment_eq φ e hp hL ν k₀ hl hfix,
    WindowCopies.match_block, WindowCopies.match_block]
  exact ⟨rfl, rfl⟩

open Schanuel Schanuel.Presentation Schanuel.Pairing

variable [ValuedLatticeLaws] [Presentation.Sound]
  {A₁ A₂ : Type} {f₁ f₂ : Term A₁} {x₁ x₂ : Term A₂} {p₁ p₂ t₁ t₂ : ℝ}
  {G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
  {w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The matched input for either direction of the physical operand test.
It suffices to compare the original observations with their local
and complex programs. The table supplies the copy equality. -/
theorem aligned_copied (dir : Bool) (x : (s₀.mesh ν k₀).mesh.Q)
    {r₁ : Fin (L₀ ν (s₀.alt ν k₀)) → ValuedWindow.Reading f₁ f₂ p₁}
    {r₂ : Fin (L₀ ν (s₀.alt ν k₀)) → WindowPrice.Reading x₁ x₂ p₂}
    (h : Nonempty (ValuedWindow.Rows G₀ j₀ w₀ ν k₀
      (alignedTrial φ e ν k₀ L₀ dir x) r₁ r₂ t₁ t₂)) :
    ValuedWindow.Copied (copies e hp hL ν k₀) G₀ j₀ w₀ ν k₀
      (if dir then
        ((matchedCell e (a.padded φ)).pair ν k₀).forward.block x
      else ((matchedCell e (a.padded φ)).pair ν k₀).reverse.block x)
      r₁ r₂ t₁ t₂ := by
  refine ⟨_, h, ?_⟩
  filter_upwards [aligned_trials φ e hp hL] with l hl
  intro _
  have hb := hl ν k₀ x
  cases dir
  · exact ⟨congrArg Signed.Block.receiver hb.2, congrArg Signed.Block.source hb.2⟩
  · exact ⟨congrArg Signed.Block.receiver hb.1, congrArg Signed.Block.source hb.1⟩

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
