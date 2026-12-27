import SectionConjecture.LogBound.SeedEstimates.OrdinaryTreeReplay
import OAI.AlgebraicGeometry.ZilberPink.Availability.InducedGauge
import OAI.AlgebraicGeometry.ZilberPink.Availability.LocalComparison
import OAI.AlgebraicGeometry.ZilberPink.Availability.PairedSymbols

/-!
# Proposed geometric producer of the evaluation in #3839

Statement for review, doubt 3 of #3672. In `trperiod.tex` 1145–1155 generation and spreading
are over the generic base. In `trmark.tex` 7–18, 49–58, 95–111 the root is the ordered sum
Z₀ immediately before specialization, containing the cold systems required by the central
maps. The restriction and quotient *after* specialization are not nodes of this diagram.

Input from [M] (Addendum, "The moving system", M1–M3) still needed for the application:
the actual diagram over one marked chart, including its ordinary seed data and arrows,
and its identification with Z₀. `Plan` records the comparison data that must survive from
that diagram. An arrow's `PointComparison.Agree` is for example `LogPanelMap.agree` at the
chosen return. The marking and the lift to the stage field are common to the whole tree.

The step families here have the type of `Pivot.FlagFamily` in #3841. The charts of its
paired arcs and their identification on the chosen rays are geometric inputs. Changing
gauge is allowed only with the same transported flags. #3813 concerns the later central
specialization and cannot supply these data.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree
open scoped LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current]

/-- Ordinary system at one fuel occurrence. The two transports use the chosen two rays
of the same seed. The operations are those of powered sections. -/
inductive Seed (R P : Type) [CommRing R] :
    (n : FI) → (P → PointComparison n) →
      (∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n) → Type 1
  | pair (n : FI) (Y : HodgeEstimate n) (j : P → EmbeddingReturn Y.B.D)
      (W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n) :
      Seed R P (FI.of (n.α × n.α)) (fun p => (Y.shot (j p)).tensor (Y.shot (j p)).dual)
        (fun K _ ψ => (W K ψ).F.tensor (dualF (V K ψ).F))
  | unit : Seed R P (FI.of Unit) (fun _ => PointComparison.unit) (fun _ _ _ => ModuleFlag.jump 0)
  | plus {i j : FI} {X Y F G} (a : Seed R P i X F) (b : Seed R P j Y G) :
      Seed R P (FI.of (i.α ⊕ j.α)) (fun p => (X p).sum (Y p))
        (fun K _ ψ => (F K ψ).plus (G K ψ))
  | tensor {i j : FI} {X Y F G} (a : Seed R P i X F) (b : Seed R P j Y G) :
      Seed R P (FI.of (i.α × j.α)) (fun p => (X p).tensor (Y p))
        (fun K _ ψ => (F K ψ).tensor (G K ψ))
  | dual {i : FI} {X F} (a : Seed R P i X F) :
      Seed R P i (fun p => (X p).dual) (fun K _ ψ => dualF (F K ψ))

/-- The labels of the ordinary tree retain both the marked comparison and the Laurent flag. -/
structure Input (R P : Type) [CommRing R] where
  n : FI
  shot : P → PointComparison n
  flag : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n
  seed : Seed R P n shot flag

/-- Fixed de Rham and Betti matrices in the source and target bases. -/
structure Arrow (R : Type) (i j : FI) where
  dr : Matrix j i R
  betti : Matrix j i ℚ

/-- A morphism in all realizations, including the logarithm and reference dyadic motion.
Here `P` indexes the admissible marked evaluations of the chart. -/
def Arrow.agrees {i j : FI} (a : Arrow R i j) (φ : P → R →+* ℂ)
    (X : P → PointComparison i) (Y : P → PointComparison j) : Prop :=
  ∀ z, (X z).Agree (Y z) a.betti (a.dr.map (φ z))

/-- The Laurent part of the finite spread. The family at an internal vertex is calculated
from the children, using the stated matrix *before* specialization at the centre. Sums
use the ordered sum frame. The construction does not change the frame of any input.
Any subsequent change of framing must be an explicit `OrdinaryTree.reframe` with its hot
anchor. -/
inductive Plan (φ : P → R →+* ℂ) : (n : FI) → (P → PointComparison n) →
    (∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n) → Type 1
  | fuel (s : Input R P) : Plan φ s.n s.shot s.flag
  | plus {i j : FI} {X Y F G} (a : Plan φ i X F) (b : Plan φ j Y G) :
      Plan φ (FI.of (i.α ⊕ j.α)) (fun p => (X p).sum (Y p))
        (fun K _ ψ => (F K ψ).plus (G K ψ))
  | map {i j : FI} {X Y F} (a : Plan φ i X F) (f : Arrow R i j)
      (agree : f.agrees φ X Y) (epi : Function.Surjective f.betti.mulVec) :
      Plan φ j Y (fun K _ ψ => (F K ψ).map (castL (f.dr.map ψ)))
  | comap {i j : FI} {X Y G} (b : Plan φ j Y G) (f : Arrow R i j)
      (agree : f.agrees φ X Y) (mono : Function.Injective f.betti.mulVec) :
      Plan φ i X (fun K _ ψ => (G K ψ).comap (castL (f.dr.map ψ)))

variable {φ : P → R →+* ℂ} {n : FI} {B : P → PointComparison n}
  {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- Forget just the arrows and vertex evaluations. -/
def Plan.tree (d : Plan φ n B Y) : OrdinaryTree (Input R P) := by
  induction d with
  | fuel s => exact .fuel s.n s
  | plus _ _ a b => exact .plus a b
  | @map _ j _ _ _ _ _ _ _ a => exact .map a j
  | @comap i _ _ _ _ _ _ _ _ b => exact .comap i b

/-- The projection has exactly the prescribed output index. -/
theorem Plan.tree_root (d : Plan φ n B Y) : d.tree.root = n := by
  induction d with
  | fuel | map | comap => rfl
  | plus a b ha hb =>
    change FI.of (a.tree.root.α ⊕ b.tree.root.α) = _
    rw [ha, hb]

/-- List of ordinary fuel systems in source order. No merging of repeated uses. -/
def Plan.inputs (d : Plan φ n B Y) : List (Input R P) := by
  induction d with
  | fuel s => exact [s]
  | plus _ _ a b => exact a ++ b
  | map _ _ _ _ a | comap _ _ _ _ a => exact a

/-- The shared codes are precisely the entries of this list, in order, with multiplicity.
Use `d.tree.codes_nodup` and `d.tree.mem_codes` for uniqueness and exhaustiveness. -/
theorem Plan.tree_inputs (d : Plan φ n B Y) :
    d.tree.codes.map d.tree.input = d.inputs.map (fun s => (s.n, s)) := by
  induction d with
  | fuel => rfl
  | plus a b ha hb =>
    change (a.tree.plus b.tree).codes.map (a.tree.plus b.tree).input =
      (a.inputs ++ b.inputs).map (fun s => (s.n, s))
    rw [codes_plus, List.map_append, List.map_map, List.map_map, List.map_append]
    exact congrArg₂ List.append ha hb
  | map _ _ _ _ a | comap _ _ _ _ a => exact a

/-- The frame prescribed by the recipe at each code is that of its own seed. -/
theorem Plan.tree_input_index (d : Plan φ n B Y) (c : d.tree.Code) :
    (d.tree.input c).1 = (d.tree.input c).2.n := by
  induction d with
  | fuel => rfl
  | plus _ _ ha hb =>
    cases c with
    | inl x => exact ha x
    | inr x => exact hb x
  | map _ _ _ _ a | comap _ _ _ _ a => exact a c

/-- Fixed arrows in postorder, including repeated occurrences. -/
def Plan.arrows (d : Plan φ n B Y) : List (Σ i j, Arrow R i j) := by
  induction d with
  | fuel => exact []
  | plus _ _ a b => exact a ++ b
  | map _ f _ _ a | comap _ f _ _ a => exact a ++ [⟨_, _, f⟩]

section Stage

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}

/-- One lift of the chart, with its chosen marked returns at all picks. -/
structure Stage (R P : Type) [CommRing R] (S : Transport.Scale) where
  ψ : R →+* S.K
  mark : S.Pick → ★P

/-- Agreement is needed only on the finite list of fixed entries, in addition to the
leaf chart matches. A coordinate lift as in #3841 should be used for both. -/
def Stage.entries (u : Stage R P S) (d : Plan φ n B Y) : Prop :=
  ∀ a ∈ d.arrows, ∀ p : S.Pick, ∀ i j, S.twist p (u.ψ (a.2.2.dr i j)) =
    ☆(φ ⬡(u.mark p) (a.2.2.dr i j))

/-- The ordinary order of the coordinates is retained. In particular this does not
identify two arbitrary frames on index types of the same cardinality. -/
def Coordinates {I : Type} [FrameIx I] (n : FI) (e : n.α ≃ I) : Prop :=
  ixOf I = ☆n ∧ ∀ i, ☆((⟨⬡(ixOf I), ⬡(toIx I (e i))⟩ : Σ k : FI, k.α) = ⟨n, i⟩)

/-- Identification of the actual comparison and the Laurent flag at a vertex. The first
equality is in the nominated Betti frames. The second is a scalar specialization of the
ordinary flag family, over the scale field and in the same ordered coordinates. -/
def Stage.matches (u : Stage R P S) (n : FI) (B : P → PointComparison n)
    (Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n)
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    (X : ComparisonFamily S.diagram I) (F : ModuleFlag S.K⸨X⸩ I) : Prop :=
  ∃ (e : n.α ≃ I) (b : S.Pick → internalDiagram I), Coordinates n e ∧
    (∀ p, ☆((⟨⬡(ixOf I), ⬡(b p)⟩ : Σ k : FI, PointComparison k) =
      ⟨n, B ⬡(u.mark p)⟩)) ∧
    X = ComparisonFamily.fromPointComparison S.twist I b ∧
    F = (Y S.K u.ψ).map (MatrixApprox.basisMap S.K⸨X⸩ e)

/-- The condition on each fuel object. The symbol uses its own specified frame. -/
def Stage.realizes (u : Stage R P S) : Realizes S (Input R P) :=
  fun s {I} _ _ _ X F D => u.matches s.n s.shot s.flag X F ∧
    ∃ x : S.PhaseSection (ixOf I), S.Symbol X F D 0 x ∧ S.Powered x

/-- The two maps in an actual evaluated arrow, in the frames used by that evaluation. -/
structure StageArrow (S : Transport.Scale) where
  I : Type
  J : Type
  [fi : FrameIx I]
  [fj : FrameIx J]
  dr : Matrix J I S.K
  betti : S.Pick → Matrix J I ℚ

attribute [instance] StageArrow.fi StageArrow.fj

/-- Extract the exact matrices of every `GoodMap` used in the evaluation. Its constructors
also enforce the direction, rank and `Descend` or `Inherit` for precisely these matrices. -/
def evaluatedArrows {t : OrdinaryTree (Input R P)} {u : Stage R P S}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    (ev : Evaluation u.realizes t X F D) : List (StageArrow S) := by
  induction ev with
  | fuel => exact []
  | plus _ _ a b => exact a ++ b
  | @map _ _ i _ _ _ j _ _ _ X Y f _ _ _ _ _ _ _ _ a
  | @comap _ _ i _ _ _ j _ _ _ X Y f _ _ _ _ _ _ _ _ a =>
    exact a ++ [{I := i, J := j, dr := f, betti := X.rat Y f}]
  | reframe _ _ a => exact a

/-- Both the de Rham matrix at the stage and the rational Betti map at every pick
are fixed by this arrow of the ordinary diagram. -/
def Stage.sameArrow (u : Stage R P S) (a : Σ i j, Arrow R i j) (b : StageArrow S) : Prop :=
  ∃ (e : a.1.α ≃ b.I) (f : a.2.1.α ≃ b.J), Coordinates a.1 e ∧ Coordinates a.2.1 f ∧
    b.dr.submatrix f e = a.2.2.dr.map u.ψ ∧ ∀ p, (b.betti p).submatrix f e = a.2.2.betti

/-- The *specified* symbols come from the given inputs, after the same lift of the chart.
A symbol in some other framing does not meet this condition. -/
def Stage.leaves (u : Stage R P S) (d : Plan φ n B Y)
    (ν : d.tree.Code → FuelNode S d.tree.Code)
    (x : ∀ c, S.PhaseSection (ixOf (ν c).J)) : Prop :=
  ∀ c, let s := (d.tree.input c).2
       (ν c).tag = c ∧ u.matches s.n s.shot s.flag (ν c).Y (ν c).G ∧
       S.Symbol (ν c).Y (ν c).G (ν c).E 0 (x c) ∧ S.Powered (x c)

end Stage

/-- **Proposed statement.** Under the ordinary spread data, a compatible evaluation exists
for these very occurrences. Neither the evaluated derivation nor its edge gauges are supplied
as hypotheses. The final nilpotent logarithm vanishes on the pre-specialization root, as
required for `FramedReads.still`. -/
def Plan.Produces (d : Plan φ n B Y) : Prop :=
  (∀ z, (B z).N = 0) →
  ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, S.Good → Nonempty S.Pick →
    ∀ (u : Stage R P S), u.entries d →
    ∀ (ν : d.tree.Code → FuelNode S d.tree.Code)
      (x : ∀ c, S.PhaseSection (ixOf (ν c).J)), u.leaves d ν x →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : FrameIx I)
      (X : ComparisonFamily S.diagram I) (F : ModuleFlag S.K⸨X⸩ I)
      (D : S.Pick → GL I (★ℝ)) (ev : Evaluation u.realizes d.tree X F D),
      ev.node = ν ∧ List.Forall₂ u.sameArrow d.arrows (evaluatedArrows ev) ∧
      u.matches n B Y X F ∧ ixOf I = ☆n ∧ X.Still

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
