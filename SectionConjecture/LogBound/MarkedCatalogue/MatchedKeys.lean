import SectionConjecture.LogBound.MarkedCatalogue.MatchedTable
import SectionConjecture.LogBound.MarkedCatalogue.PrescribedKeys

/-!
# Receiver order on the selected keys

Theorem 19.1, Proof-PrescribedRows §§7, 9, Proof-BranchPrograms §5.
Install the function of the successful draw in the table, then
read the resulting entries on the same cell of the experiment.
-/

set_option autoImplicit false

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


namespace Strikes

variable (s₀ : Strikes ρ j σ) (hr : ρ.LossReads pool a)

variable {sel : ℕ → ℕ}
  {u : ((augmented a (ρ.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ}

variable (φ : ρ.Alignment pool a) (hsel : StrictMono sel) (hok : ∀ᶠ l in u.cloud, u.ok j l j₀)
  (hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1))
  (h : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : ρ.start j ≤ n,
    ∀ z, Success a (ρ.series pool) j (n := n) z → s₀.Fits hr c₀ n hn)

/-- Same positions, lengths and prices in the matched table. -/
def matchedMenu (φ : ρ.Alignment pool a) (hsel : StrictMono sel)
    (hok : ∀ᶠ l in u.cloud, u.ok j l j₀)
    (hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1))
    (h : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : ρ.start j ≤ n,
      ∀ z, Success a (ρ.series pool) j (n := n) z → s₀.Fits hr c₀ n hn) :
    Menu ((ρ.table pool a hr).matched (matching hr φ)).reports sel u d j j₀ σ :=
  let M := s₀.menu hr hsel hok hsq h
  { M with
    entry := fun l hl ν b dir x =>
      let k := M.entry l hl ν b dir x
      ⟨k.key, k.length, k.test, k.strike, k.scaleP, k.scaleC, k.weight, k.allowance⟩ }

variable {φ s₀ hr hsel hok hsq h} (e : (s₀.menu hr hsel hok hsq h).Cell)
  {l₀ : ℕ} (hl : l₀ ∈ e.S) (ν : Request (2 * f.π.a) d) (b₁ : LogBound.Test)

/-- Stabilizing lengths and weights is independent of the matching. -/
def matchedCell (φ : ρ.Alignment pool a) : (s₀.matchedMenu hr φ hsel hok hsq h).Cell :=
  ⟨e.S, e.mem, e.live, e.n, e.W, e.length, e.weight⟩


variable (φ : ρ.Alignment pool a)

/-- At a fixed sample the permutation is independent of the order
and strike. Use the identity at each of the other four tests. -/
def alignment : Equiv.Perm (Fin (e.n ν)) :=
  let M := s₀.menu hr hsel hok hsq h
  let z := sample (augmented a (ρ.series pool)).batch.stage.setup sel u l₀ j₀
  let hz := success (M.ok l₀ (e.live hl))
  let t : Equiv.Perm (Fin (ρ.len (sel (u.index l₀)) j ν)) :=
    if b₁ = .H then φ j _ ν (s₀.alt ν b₁) z hz else Equiv.refl _
  e.length _ hl ν ▸ t

omit [HasFullValueGroup] in
private theorem match_cast {h h' : ℕ} (h₀ : h = h') (b : Signed.Block h)
    (t : Equiv.Perm (Fin h)) :
    (h₀ ▸ b.matchReceiver t : Signed.Block h') =
      (h₀ ▸ b : Signed.Block h').matchReceiver (h₀ ▸ t) := by
  subst h'
  rfl

private theorem read_aligned (dir : Bool) (x : (s₀.mesh ν b₁).mesh.Q) :
    ((matchedCell e φ).key ν b₁ dir l₀ hl
      ((s₀.menu hr hsel hok hsq h).ok _ (e.live hl)) x).read (j := j₀) =
      (observed e hl ν b₁ dir x).matchReceiver (alignment e hl ν b₁ φ) := by
  let M := s₀.menu hr hsel hok hsq h
  let z := sample (augmented a (ρ.series pool)).batch.stage.setup sel u l₀ j₀
  let hz := success (M.ok l₀ (e.live hl))
  let pos : (ρ.table pool a hr).I j (sel (u.index l₀)) :=
    ⟨s₀.presc ν b₁ dir x, (e.live hl).2.choose⟩
  let r := (ρ.table pool a hr).data j _ pos
  let t : Equiv.Perm (Fin (ρ.len (sel (u.index l₀)) j ν)) :=
    if b₁ = .H then φ j _ ν (s₀.alt ν b₁) z hz else Equiv.refl _
  have ht : r.test = b₁ := ρ.table_test hr pos
  have eq : (r.matched (matching hr φ j _ pos)).observation.report.probe.read z =
      (r.see z hz).matchReceiver t := by
    by_cases hb : b₁ = .H
    · simp only [t, ite_eq_left hb]
      exact r.matched_arc _ (ht.trans hb) hz
    · simp only [t, ite_eq_right hb]
      exact r.matched_common _ (mt (ht.symm.trans ·) hb) hz
  exact (congrArg (fun b : Signed.Block (ρ.len (sel (u.index l₀)) j ν) =>
    (e.length _ hl ν ▸ b : Signed.Block (e.n ν))) eq).trans (match_cast _ _ _)

/-- Both actual trials at any strike use this same permutation. -/
theorem aligned_blocks (x : (s₀.mesh ν b₁).mesh.Q) :
    ((matchedCell e φ).pair ν b₁).forward.block x l₀ =
      (observed e hl ν b₁ true x).matchReceiver (alignment e hl ν b₁ φ) ∧
    ((matchedCell e φ).pair ν b₁).reverse.block x l₀ =
      (observed e hl ν b₁ false x).matchReceiver (alignment e hl ν b₁ φ) :=
  ⟨((matchedCell e φ).blocks hl ν b₁ x).1.trans (read_aligned e hl ν b₁ φ true x),
   ((matchedCell e φ).blocks hl ν b₁ x).2.trans (read_aligned e hl ν b₁ φ false x)⟩

end Strikes
end Prescribed
end
end SectionConjecture.LogBound.MarkedCatalogue
