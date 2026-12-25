import SectionConjecture.LogBound.EndpointFlags.Receiver
import SectionConjecture.LogBound.EndpointFlags.ActualGate
import SectionConjecture.LogBound.EndpointFlags.RelativeSquare

/-!
# The actual relative common and arc lists for one request

Section 21.7 (`sec:fivechecks`), Lemma 21.5 (`lem:fixD`) and Theorem 19.1 (`thm:pair5`),
part (2). `Position.transport` uses the additive ordered products and the additive terminal
pair `Sweep.gate`. Here the calculation at each position is given by bounded gates `P`, `Q`, `G`
on the register of the position (`Position.Relative`): `Q` on the common side, `P` on the arc
after the moving change, and the terminal gate `G`. The products form the eventual square of
`Cloud.compare_of_collected`, and `G` and its inverse are collected over the returns of the
first code. The paths, the identification `place`, the pulled references, the shared
relabelling, the carried references, the taps and the seed are those of the position.

* `Position.Relative`: the gates and the two hypotheses; `Relative.ofActual` for the actual
  relative products (`Cloud.relSquare_eventually`) and the actual terminal gate
  (`Cloud.actualGate`, `Cloud.collects_actual`).
* `Relative.point`, `Relative.endpoint`, `Relative.terminal`: the common point `Q(seed)`, the
  arc point `G(P(input(seed)))`, and `G` moved to `X` by `place`.
* `Relative.compose` (by `TapChanges.square`) and `Relative.strip` (by
  `Sweep.strip_of_collected` and `Cloud.compatible`, for every tested point).
* `Position.relTransport`: the transport of the five readings, with one permutation `e` for the
  four common references and the actual endpoint at H, and its projections.
-/

namespace SectionConjecture.LogBound.EndpointFlags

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
open scoped Classical Kronecker
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights LocalWeights.UltrametricAbsoluteValue
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable {ι : Type} {W : ValuedEnvironment ι}

variable [ValuedLatticeLaws] {X : Type} [PseudoMetricSpace X]

namespace Position

/-- The actual calculation at one position: bounded gates `Q` on the common side, `P` on the
arc after the moving change, and the terminal gate `G`. The products form an eventual square
with the moving change on the input and the change of taps on the output, and `G` is collected
in both directions over the returns of the first code. -/
structure Relative (a : Position b K C i h d W X) where
  /-- The product on the arc, after the moving change. -/
  P : ValuedAction.Gate W (a.run.labels.prod a.run.sweep.modes)
  /-- The product on the common side. -/
  Q : ValuedAction.Gate W (a.run.labels.prod a.run.sweep.modes)
  /-- The terminal gate. -/
  G : ValuedAction.Gate W (a.run.labels.prod a.run.sweep.modes)
  square : ∀ᶠ k in W.U,
    P.mat k * (Cloud.input a.paths W).mat k = (Cloud.shared a.paths W).mat k * Q.mat k
  collects : a.run.sweep.Collects W G.mat
  collects_inverse : a.run.sweep.Collects W G.inverse.mat

namespace Relative

variable {a : Position b K C i h d W X} (g : a.Relative)

/-- The point of the common calculation, before relabelling. -/
def point : X := a.place (g.Q.act a.seed)

/-- The only full endpoint, including the terminal gate. This is the point at H. -/
def endpoint : X := a.place (g.G.act (g.P.act ((Cloud.input a.paths W).act a.seed)))

/-- The terminal gate at this position. -/
def terminal (x : X) : X := a.place (g.G.act (a.place.symm x))

/-- Both orders of calculation give the same arc point. -/
theorem compose : g.terminal (a.shared g.point) = g.endpoint := by
  rw [terminal, shared, point, a.place.symm_apply_apply, a.place.symm_apply_apply, endpoint,
    TapChanges.square g.square]

end Relative

section Actual

variable (a : Position b K C i h d W X)
    (T₁ : ∀ k, GL (Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)
    (T₂ : ∀ k, GL (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)
    {P Q : ValuedAction.Gate W (a.run.labels.prod a.run.sweep.modes)}

/-- **The actual relative calculation.** `P` and `Q` realize the relative products on the arc
and on the common side, and the terminal gate is the actual terminal gate of the evaluated
steps, as in `Cloud.compare_actual`. -/
def Relative.ofActual
    (hp : ∀ᶠ k in W.U, P.mat k = (a.run.data k).relRun.arc.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes k) (a.run.sweep.modes k) ℂ))
    (hq : ∀ᶠ k in W.U, Q.mat k = (a.run.data k).relRun.common.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes k) (a.run.sweep.modes k) ℂ))
    (ha : ∀ᶠ k in W.U, (a.run.data k).final.Aligned)
    (hT₁ : ∀ᶠ k in W.U, ((T₁ k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale (a.run.first k) ((a.run.data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix (a.run.data k).run.labels (a.run.data k).run.labels ℂ)) =
      (Route.basic (a.run.data k).run.act ν C (a.run.first k) (a.run.data k).final.firstRoute :
        Matrix _ _ ℂ))
    (hT₂ : ∀ᶠ k in W.U, ((T₂ k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend (a.run.data k).run.act (a.run.first k)) ν (a.run.data k).final.second
        (a.run.second k) (a.run.data k).final.secondRoute :
        Matrix (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels)
          (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)) :
    a.Relative where
  P := P
  Q := Q
  G := a.run.actualGate T₁ T₂ ha hT₁ hT₂
  square := Cloud.relSquare_eventually a.paths hp hq
  collects := (a.run.collects_actual T₁ T₂ ha hT₁ hT₂).1
  collects_inverse := (a.run.collects_actual T₁ T₂ ha hT₁ hT₂).2

end Actual

section Strip

open Polylogarithm FinalReturns
variable (p : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q)
    (N : Z.inputs.α → MonomialWeights S.Q)
    (hp : ∀ o j, Independent i (p o j)) (hw : ∀ o j, Independent i (w o j))
    (hi : ∀ j, S.sel j ≠ i) (hd : S.D - 1 ≤ d₀)
include hp hw hi hd

/-- **Drop the terminal gate at any one of the four references.** The input can be an
arbitrary point (equation (21.5) for the collected gate). -/
theorem Relative.strip {a : Position b K (tape b p w N) i h d W X} (g : a.Relative)
    (j : Test) (hj : j ≠ .H) (y : X) (ht : a.Tapped j y) (x : X) :
    dist (g.terminal x) y = dist x y := by
  obtain ⟨δ, t, hy⟩ := ht
  have hs := Sweep.strip_of_collected g.collects g.collects_inverse _
    (Cloud.compatible p w N hp hw hi hd a.run (fun k => (a.paths k).arc)
      (fun k => (a.paths k).s) (fun _ => origin h d) j hj δ) hy (a.place.symm x)
  rw [← a.place.symm.dist_eq, Relative.terminal, a.place.symm_apply_apply, hs,
    a.place.symm.dist_eq]

variable {n : ℕ} (hn : 0 < n) (P : Flags.Presentation)
    [Finite P.registers.AB] (e : Equiv.Perm (Fin n))
    (A : Fin n → Flags.Atlas P.registers.AB X (2 * (P.s + 4)))
    (u : Fin n → Position b K (tape b p w N) i h d W X) (g : ∀ k, (u k).Relative)
    (ht : ∀ j, j ≠ .H → ∀ k, (u k).Tapped j ((A (e k)).ray (P.registers.reference j)))

omit hp hw hi hd in
/-- Enumerate the actual arc points, including at H. -/
def relSample : Flags.Sample where
  p := P
  n := n
  pos := hn
  X := X
  atlas := A
  z k := (g (e.symm k)).endpoint

/-- **The actual relative transport used by the five readings.** The common points are
`Q(seed)`, the full arc points `G(P(input(seed)))`, and the terminal operations are the gates
`G`. The permutation `e`, the pulled references, the shared relabelling and the carried
references are those of `Position.transport`. -/
def relTransport : Flags.Transport where
  arc := relSample p w N hn P e A u g
  e := e
  Y := X
  point k := (g k).point
  ref j k := (u k).ref ((A (e k)).ray (P.registers.reference j))
  shared k := (u k).shared
  iso k := (u k).iso
  carries j hj k := (u k).carries j _ hj (ht j hj k)
  D k := (g k).terminal
  strip j hj k := (g k).strip p w N hp hw hi hd j hj _ (ht j hj k)
  compose := fun (k : Fin n) =>
    ((g k).compose).trans (congrArg (fun j => (g j).endpoint) (e.symm_apply_apply k).symm)

/-! ### Projections -/

@[simp] theorem relTransport_arc :
    (relTransport p w N hp hw hi hd hn P e A u g ht).arc = relSample p w N hn P e A u g :=
  rfl

@[simp] theorem relTransport_e : (relTransport p w N hp hw hi hd hn P e A u g ht).e = e :=
  rfl

@[simp] theorem relTransport_point (k : Fin n) :
    (relTransport p w N hp hw hi hd hn P e A u g ht).point k = (g k).point :=
  rfl

@[simp] theorem relTransport_ref (j : Test) (k : Fin n) :
    (relTransport p w N hp hw hi hd hn P e A u g ht).ref j k =
      (u k).ref ((A (e k)).ray (P.registers.reference j)) :=
  rfl

@[simp] theorem relTransport_D (k : Fin n) (x : X) :
    (relTransport p w N hp hw hi hd hn P e A u g ht).D k x = (g k).terminal x :=
  rfl

omit hp hw hi hd in
@[simp] theorem relSample_z (k : Fin n) :
    (relSample p w N hn P e A u g).z k = (g (e.symm k)).endpoint :=
  rfl

omit hp hw hi hd in
@[simp] theorem relSample_reference (j : Test) (k : Fin n) :
    (relSample p w N hn P e A u g).reference j k = (A k).ray (P.registers.reference j) :=
  rfl

/-- The reading at H: the actual endpoint of the position listed at `e.symm k`, against the
unpermuted arc reference. -/
theorem relTransport_actual_H (k : Fin n) :
    (relTransport p w N hp hw hi hd hn P e A u g ht).actual .H k =
      dist (g (e.symm k)).endpoint ((A k).ray (P.registers.reference .H)) := by
  unfold Flags.Transport.actual
  exact ite_eq_left rfl

/-- The common readings: the common point `Q(seed)` against the pulled reference. -/
theorem relTransport_actual (j : Test) (hj : j ≠ .H) (k : Fin n) :
    (relTransport p w N hp hw hi hd hn P e A u g ht).actual j k =
      dist (g k).point ((u k).ref ((A (e k)).ray (P.registers.reference j))) := by
  unfold Flags.Transport.actual
  exact ite_eq_right hj

/-- The common readings in the register of the position: the distance from `Q(seed)` to the
reference pulled back through the inverse label change. -/
theorem relTransport_actual_space (j : Test) (hj : j ≠ .H) (k : Fin n) :
    (relTransport p w N hp hw hi hd hn P e A u g ht).actual j k =
      dist ((g k).Q.act (u k).seed)
        (Cloud.original (u k).paths
          ((u k).place.symm ((A (e k)).ray (P.registers.reference j)))) := by
  rw [relTransport_actual p w N hp hw hi hd hn P e A u g ht j hj k, Relative.point, ref,
    (u k).place.dist_eq]

/-- §21.7 (`sec:fivechecks`) for the actual relative transport: the four common readings are the
arc readings at the same actual endpoints, with the one permutation `e`. -/
theorem relTransport_common (j : Test) (hj : j ≠ .H) :
    (relTransport p w N hp hw hi hd hn P e A u g ht).actual j =
      (relSample p w N hn P e A u g).distances j ∘ e :=
  (relTransport p w N hp hw hi hd hn P e A u g ht).common j hj

end Strip

end Position

end
end SectionConjecture.LogBound.EndpointFlags
