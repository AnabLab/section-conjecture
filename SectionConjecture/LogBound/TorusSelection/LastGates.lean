import SectionConjecture.LogBound.TorusSelection.Inputs
import SectionConjecture.LogBound.TorusCharts.LocalField
import SectionConjecture.LogBound.TorusCharts.Ground
import SectionConjecture.LogBound.TorusCharts.Generators
import SectionConjecture.LogBound.MarkedSelection.Systems
import SectionConjecture.LogBound.FullRows.Suite
import SectionConjecture.LogBound.FullRows.Marked
import SectionConjecture.LogBound.Output.Price
import SectionConjecture.LogBound.MovingGates.Substituted
import SectionConjecture.LogBound.MovingGates.Route
import SectionConjecture.LogBound.PathReadings.Packet
import SectionConjecture.LogBound.FullRows.Leaf
import SectionConjecture.LogBound.TateSeeds.Gate
import SectionConjecture.LogBound.ArcGates.Final
import SectionConjecture.LogBound.ArcGates.Composite
import SectionConjecture.LogBound.ArcGates.Monomials
import SectionConjecture.LogBound.ScalarGates.Stored
import SectionConjecture.LogBound.ScalarGates.PureLog
import SectionConjecture.LogBound.ScalarGates.PureVar
import SectionConjecture.LogBound.ScalarGates.Perturbed
import SectionConjecture.LogBound.TorusCovariance.Parallel
import SectionConjecture.LogBound.SignedSamples.Cap
import SectionConjecture.LogBound.EndpointFlags.Modes
import SectionConjecture.LogBound.MarkedCharts.Sew
import SectionConjecture.LogBound.Volume.Tails
import SectionConjecture.LogBound.MarkedWires.Diagonal
import SectionConjecture.LogBound.MarkedWires.Transport
import SectionConjecture.LogBound.MarkedWires.Family
import SectionConjecture.LogBound.NominatedFrames.Readings
import SectionConjecture.LogBound.JointPlan.Centres.Hodge
import SectionConjecture.LogBound.JointPlan.Centres.Source
import SectionConjecture.LogBound.Equations.Translation

/-!
# The last gates of the full rows

trmean 22–31, flagpivot 55–58, pojunction 121–167, trrank 98–115, trperiod 985–997, fxgrid 78–110:
the J run of ordinary moves (one genuine move per torus coordinate in a shared order, from `1` to
the marked root of its value or to a pure variable root, then the shared ramp step), each on one
fresh slot, the two arc transports on the resulting label action, and the last gate
`L_e = D_e J_e b`, for the discrete choices `JChoice` shared by the tests of one request.
-/

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}


open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts

open AV.Local Vertical.Coefficients RowAssembly

open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division
variable {σ : Type} [Finite σ] {u : σ → l.T.R}
  {Z : Finset l.T.R} {T : Division.Tower l.sectionAtZero u}
  {A : MarkedJets.Preparation T (fun z : Z => z.val)}
  {τ : Type} [Finite τ] {V : TorusCharts.Values l.T τ}
  {F : V.Presentation u}

open OAI.NumberTheory.Transcendence.Arith



open MarkedCharts
attribute [local instance] MarkedDraws.Packet.ground MarkedDraws.Packet.tower

section LastGates

open VolumeComparison PeriodBounds Puiseux HodgeBounds FourierGates Groups
open Equiv (Perm)

variable {J K S : Type} [Fintype J] [DecidableEq J] [Field K] [NumberField K] [Fintype S] [DecidableEq S]
  (φ : K →+* qbar)

/-- **The two arc transports** `D_e = T₂ · (1_E ⊗ T₁)` (trmean 22–31, pocode 222–242, 379–415,
pojunction 128–130; TerminalFrames/Aligned.lean 113–131, ArcGates/Terminal.lean 277–295;
`stored_arcGates`): on the label register `Λ` of the J run with its label action `pc` (the action reached
after all ordinary moves), the two sheet actions `sheetAction pc c i`, `sheetAction pc c' i` (codes
`c ⊆ c'` at the moving coordinate `i`) and the translation `translationAction pc i`; two fresh mode
slots `Fin D` (for `T₁`) and `Fin E` (for `T₂`); the marked monomials `arcMon` on the active
exponents of `c'`, restricted to those of `c` for `T₁`; `T₁` goes from the centre `2` (root `c₂`,
`c₂^N = 2`) to `w_mid = 1 + θ − t` (root `ρ (1 − t/(1+θ))^{1/N}`, `ρ^N = 1 + θ`), and `T₂` from
`w_mid` to `1`. -/
structure ArcPair (J K : Type) [Fintype J] [DecidableEq J] [Field K] [NumberField K]
    (s : OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape) (N : ℕ) [NeZero N]
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (pc : Matrix.GeneralLinearGroup s.Wire (ZMod N) →* Perm Λ) where
  c : s.Code
  c' : s.Code
  i : s.Q
  hsub : s.active c i ⊆ s.active c' i
  D : ℕ
  E : ℕ
  Jx : Type
  [finJx : Fintype Jx]
  x : Jx → K
  ie : s.active c' i → J → ℤ
  bx : s.active c' i → Jx → ℤ
  deg : s.active c' i → ℕ
  c₂ : K
  hc₂ : c₂ ≠ 0
  hc₂N : c₂ ^ N = 2
  t : J
  θ : K
  ρ : K
  hρ : ρ ≠ 0
  hρN : ρ ^ N = 1 + θ

attribute [instance] ArcPair.finJx

section ArcPairs

variable {s : OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape} {N : ℕ} [NeZero N]
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pc : Matrix.GeneralLinearGroup s.Wire (ZMod N) →* Perm Λ}

/-- The inclusion of the active exponents of `c` into those of `c'`. -/
def ArcPair.incl (x : ArcPair J K s N Λ pc) : s.active x.c x.i → s.active x.c' x.i :=
  fun a => ⟨a.1, x.hsub a.2⟩

open OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames in
/-- The arc transports `T₂ · (1_E ⊗ T₁)` over `K` (`ArcGates.arcPairUnit`, ArcGates/Composite.lean),
with the root orders `e` of the variables and the root of unity `ζ` of the J run. -/
def ArcPair.unit (e : J → ℕ+) {ζ : K} (hζ : IsPrimitiveRoot ζ N) (x : ArcPair J K s N Λ pc) :
    Matrix.GeneralLinearGroup ((Λ × Fin x.D) × Fin x.E) (Puiseux J K) :=
  haveI := x.finJx
  ArcGates.arcPairUnit x.D x.E hζ (sheetAction_add pc x.c x.i) (sheetAction_add pc x.c' x.i)
    (translationAction_add pc x.i)
    (fun a => ArcGates.arcMon (x.ie (x.incl a)) x.x (x.bx (x.incl a))) (fun a => x.deg (x.incl a))
    (fun a => ArcGates.arcMon (x.ie a) x.x (x.bx a)) x.deg
    (ArcGates.twoCentre x.c₂ x.hc₂) (ArcGates.midCentre e x.t N x.θ x.ρ x.hρ) ArcGates.oneCentre

end ArcPairs

/-- **An ordinary move of the J run** (pojunction 128–164, trchoice 82–88, [S] 9930–9947,
10056–10069; ScalarGates/Stored.lean 48, ScalarGates/PureVar.lean 134, 681): a shape (ramp) step
at the code `c` and the moving coordinate `i` between two endpoints; a pure step of the coordinate
`i` between two series centres (the arc gate with no marked monomials, e.g. from `1` to a root of
`Y_i`); or a pure step of `i` from the constant root `c` to the pure variable root `X_a^{k/e_a}`
(`ScalarGates.pureVarUnit`), each with its cutoff `D`. -/
inductive OrdMove (J K : Type) [Fintype J] [Field K]
    (s : OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape) where
  | shape (c : s.Code) (i : s.Q) (D : ℕ) (p q : ScalarGates.Endpoint J K (s.active c i))
  | pure (i : s.Q) (D : ℕ) (p q : ArcGates.ArcCentre J K)
  | pvar (i : s.Q) (D : ℕ) (c : Kˣ) (a : J) (k : ℤ)

/-- The cutoff of an ordinary move. -/
def OrdMove.cutoff {s : OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape} :
    OrdMove J K s → ℕ
  | .shape _ _ D _ _ => D
  | .pure _ D _ _ => D
  | .pvar _ D _ _ _ => D

/-- **A relative J run** over `K` (pojunction `prop:scajunction`; ScalarGates/RelativeRun.lean
`Run.pushRel`): the label register with its label action and the running product of the ordinary
gates, later moves on the left. -/
structure PRun (J K : Type) [Fintype J] [DecidableEq J] [Field K]
    (s : OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape) (N : ℕ) where
  labels : Type
  [fin : Fintype labels]
  [dec : DecidableEq labels]
  act : Matrix.GeneralLinearGroup s.Wire (ZMod N) →* Perm labels
  prod : Matrix.GeneralLinearGroup labels (Puiseux J K)

attribute [instance] PRun.fin PRun.dec

section Runs

open OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

variable {s : OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape} {N : ℕ} [NeZero N]

/-- The empty run on the mode register `Λ₀` with its label action. -/
def PRun.start (Λ₀ : Type) [Fintype Λ₀] [DecidableEq Λ₀]
    (act₀ : Matrix.GeneralLinearGroup s.Wire (ZMod N) →* Perm Λ₀) : PRun J K s N :=
  ⟨Λ₀, act₀, 1⟩

/-- **One relative step**: the gate of the move on its own fresh slot `Fin D` in front of the
labels (`prodComm` from `labels × Fin D`), times `1_D ⊗` the previous product; the action is
extended to the fresh slot by `TorusCovariance.extend`. A shape move is `ScalarGates.shapeUnit`
for the current action; a pure move is the arc gate with an empty sheet, or `pureVarUnit`, with
the translation `translationAction` of the current action. -/
def PRun.push (e : J → ℕ+) {ζ : K} (hζ : IsPrimitiveRoot ζ N) (t : PRun J K s N) :
    OrdMove J K s → PRun J K s N
  | .shape _ _ D p q =>
    { labels := Fin D × t.labels
      act := TorusCovariance.extend t.act D
      prod := glReindex (Equiv.prodComm _ _) (ScalarGates.shapeUnit t.act e D hζ p q) *
        glTens ((1 : Matrix.GeneralLinearGroup (Fin D) (Puiseux J K)), t.prod) }
  | .pure i D p q =>
    { labels := Fin D × t.labels
      act := TorusCovariance.extend t.act D
      prod := glReindex (Equiv.prodComm _ _) (ArcGates.arcGateUnit D hζ
          (P := fun _ : PEmpty × ZMod N → ZMod N => (1 : Perm t.labels))
          (fun _ _ => (mul_one 1).symm) (translationAction_add t.act i)
          (fun a => a.elim) (fun a => a.elim) p q) *
        glTens ((1 : Matrix.GeneralLinearGroup (Fin D) (Puiseux J K)), t.prod) }
  | .pvar i D c a k =>
    { labels := Fin D × t.labels
      act := TorusCovariance.extend t.act D
      prod := glReindex (Equiv.prodComm _ _)
          (ScalarGates.pureVarUnit e D hζ (translationAction_add t.act i) c a k) *
        glTens ((1 : Matrix.GeneralLinearGroup (Fin D) (Puiseux J K)), t.prod) }

/-- The run after a list of moves, in order. -/
def PRun.run (e : J → ℕ+) {ζ : K} (hζ : IsPrimitiveRoot ζ N) (t : PRun J K s N)
    (ms : List (OrdMove J K s)) : PRun J K s N :=
  ms.foldl (PRun.push e hζ) t

/-- **The last gate of a run** `L_e = D_e J_e b` (trmean 22–31, flagpivot 55–58, trchoice §23.1
item 3): for an arc positive the arc pair on the final labels and action of the run with two
fresh slots of cutoff `Dt` and time axis `tAx`, its moving coordinate the coordinate `w₀`,
stationary at `2` (root `c₂`) in the J run ("with `w₀ = 2` in both", pojunction 121–123), with
`deg a = a_{w₀}` and its marked monomials the stationary products `∏_{j ≠ w₀} r_j^{a_j}` of the
roots `rq` at the end of the run; for a common positive `D_e = 1`; one placement `eS` into the
scalar register `S`, then the placement `eL` and the permutation `b` to the nominated marking. -/
def LastGateRun {P H : Type} [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H]
    (e : J → ℕ+) {ζ : K} (hζ : IsPrimitiveRoot ζ N) (Dt : ℕ) (arc : Bool) (tAx : J) (θq : qbar)
    (w0 : s.Q) (xQ : s.Q → K) (rq : s.Q → Puiseux J K)
    (r : PRun J K s N) (L : Air J qbar P) : Prop :=
  ∃ (R' : Type) (_ : Fintype R') (_ : DecidableEq R') (eL : H × S ≃ P) (b : Perm P),
    (arc = true → ∃ T : ArcPair J K s N r.labels r.act, T.D = Dt ∧ T.E = Dt ∧ T.t = tAx ∧
      φ T.θ = θq ∧ T.i = w0 ∧ xQ w0 = T.c₂ ∧
      (∀ a, T.deg a = (a.val : s.Q →₀ ℕ) T.i ∧
        ArcGates.arcMon (T.ie a) T.x (T.bx a) =
          ((a.val : s.Q →₀ ℕ).erase T.i).prod (fun j n => rq j ^ n)) ∧
      ∃ eS : ((r.labels × Fin T.D) × Fin T.E) × R' ≃ S,
        L = FullRows.lastGate eL (glReindex eS (glTens (upU φ (T.unit e hζ *
          glTens (glTens (r.prod, 1), 1)), 1))) b) ∧
    (arc = false → ∃ eS : r.labels × R' ≃ S,
        L = FullRows.lastGate eL (glReindex eS (glTens (upU φ r.prod, 1))) b)

end Runs

/-- **The discrete choices of one J run** (pojunction 121–167, trrank 40–42, 66–81, 98–115,
trwindow 316–323, pocode 12–25; blueprint Proof-OrdinaryRun §§1–5, Proof-LastGates §§1–3;
EndpointFlags/Modes.lean 39–47, EndpointFlags/RelativeSquare.lean 70–91): made once for the actual positive H arc family and
the positive common families of the same request, after matching the lifts at the receiver. The
original scalar shape `Sh` (`Sh.Y ≃ Fin h`, the shape of the frames of the ingresses) with a
register layout `b` (`Request h d` extra variables, `d₀ = 2R₀ − 2`), whose enlarged model
`b.shape` (same `Q`, `Y = Sh.Y ⊕ I` folded to the anchor) is the gate shape; the order
`N = 2^{len}` of the band; the mode register with the label action of `EndpointFlags.act b` on
the ambient strings (times a passive factor); one primitive root `ζ`; the order of the genuine
moves, one for every torus coordinate (all independent arguments); the ramp coordinate `u`
(moved to its deep initial `u₀`, then the shared ramp `u₀ → u` at the code `cR`), the time
coordinate `t` and the coordinate `w₀`, separate from each other and from the `y′` slots; one
cutoff `D_Tay` for every step; the coordinates of the ordinary scalar slots. -/
structure JChoice (Zs : MarkedWires.Systems) (Kb : Region) (σ₀ : Type) (h d R₀ : ℕ) where
  Sh : OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape
  eY : Sh.Y ≃ Fin h
  b : RegisterMatch.Layout Zs Sh (Request h d) (2 * R₀ - 2)
  Jp : Type
  [finJp : Fintype Jp]
  base : Type
  Λ₀ : Type
  [finΛ : Fintype Λ₀]
  [decΛ : DecidableEq Λ₀]
  split : Λ₀ ≃ base × EndpointFlags.Ambient b Jp Kb
  act₀ : Matrix.GeneralLinearGroup b.shape.Wire (ZMod (2 ^ Kb.len)) →* Perm Λ₀
  hact : ∀ g x, split (act₀ g x) = ((split x).1, EndpointFlags.act b Jp Kb g (split x).2)
  ζ : qbar
  hζ : IsPrimitiveRoot ζ (2 ^ Kb.len)
  order : List Sh.Q
  nodup : order.Nodup
  all : ∀ q, q ∈ order
  iR : Sh.Q
  jt : Sh.Q
  w0 : Sh.Q
  cR : b.shape.Code
  Dt : ℕ
  sep : iR ≠ jt ∧ iR ≠ w0 ∧ jt ≠ w0 ∧ ∀ y, Sh.sel y ≠ iR ∧ Sh.sel y ≠ jt ∧ Sh.sel y ≠ w0
  /-- The coordinates of the ordinary scalar slots `σ₀`, distinct, and separate from the `y′`
  slots, the ramp, the time and `w₀` (`Prescribed.eO`). -/
  slot : σ₀ ↪ Sh.Q
  slotSep : ∀ x y, slot x ≠ Sh.sel y ∧ slot x ≠ iR ∧ slot x ≠ jt ∧ slot x ≠ w0

attribute [instance] JChoice.finJp JChoice.finΛ JChoice.decΛ

open scoped Classical in
/-- **The last gate** `L_e = D_e J_e b` (trmean 22–31, flagpivot 55–58, pojunction 121–167,
trperiod 985–997, trrank 98–115, fxgrid 78–110; ScalarGates/Perturbed.lean 79–103,
ScalarGates/PureVar.lean 134, 681), over `qbar`, for the choices `jc`, at the values `Yrow` of the scalar `y′`
coordinates of the row's moving point (in the row ring): over `K` (mapped by `φ`) a primitive
root `ζ` over `jc.ζ`; for every coordinate a marked root `x_q ≠ 0` and a series `f_q` with
positive exponents and its centre with root `x_q (1 + f_q)^{1/N}` (`radical`), with
`Y_j = x_j^N (1 + f_j)` at the `y′` slots (the original `sel`), `x_{w₀}^N = 2`, and on a common
positive `x_t^N = θ` (the marked root of the time); ramp axes `a ≠ b` with `e_a = e_b = N k`, and
on an arc positive the time axis `tAx` outside them with `e_{tAx} = N k_t`, `k_t > 0`. The J run
is one genuine move for every coordinate, in the order of `jc`, each on one fresh slot of the
cutoff `D_Tay`: the ramp coordinate from `1` to the pure variable root `X_a^{k}` (its deep initial
value, `pureVarUnit`), on an arc positive the time coordinate from `1` to `X_{tAx}^{k_t}`
(`pureVarUnit`), every other coordinate from `1` to its centre (one direct arithmetic move);
then the shared ramp at `jc.cR` from `X_a^k` to `X_b^k`, whose endpoints carry the stationary
roots `pertRoots` of the same tuple, with the time root `X_{tAx}^{k_t}` of the pure step at the
time coordinate on an arc positive; then the last gate of the run, at the roots of the end of
the ramp. -/
def LastGateOf {P H : Type} [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H]
    {Zs : MarkedWires.Systems} {Kb : Region} {σ₀ : Type} {h d R₀ : ℕ} (jc : JChoice Zs Kb σ₀ h d R₀)
    (e : J → ℕ+) (arc : Bool) (tAx : J) (θq : qbar) (Yrow : Fin h → Puiseux J qbar)
    (L : Air J qbar P) : Prop :=
  ∃ (ζ : K) (hζ : IsPrimitiveRoot ζ (2 ^ Kb.len)) (xQ : jc.Sh.Q → K) (fQ : jc.Sh.Q → Puiseux J K)
    (cent : jc.Sh.Q → ArcGates.ArcCentre J K) (pv qv : J) (kR kt : ℕ),
    φ ζ = jc.ζ ∧
    (∀ q, xQ q ≠ 0 ∧ Based (fQ q) ∧
      ((cent q).root : Puiseux J K) =
        HahnSeries.C (xQ q) * ((radical (2 ^ Kb.len) (fQ q) : (Puiseux J K)ˣ) : Puiseux J K)) ∧
    (∀ j, Puiseux.up φ (HahnSeries.C (xQ (jc.Sh.sel (jc.eY.symm j)) ^ (2 ^ Kb.len)) *
      (1 + fQ (jc.Sh.sel (jc.eY.symm j)))) = Yrow j) ∧
    xQ jc.w0 ^ (2 ^ Kb.len) = 2 ∧ fQ jc.w0 = 0 ∧
    (arc = false → φ (xQ jc.jt) ^ (2 ^ Kb.len) = θq ∧ fQ jc.jt = 0) ∧
    pv ≠ qv ∧ (e pv : ℕ) = 2 ^ Kb.len * kR ∧ (e qv : ℕ) = 2 ^ Kb.len * kR ∧
    (arc = true → tAx ≠ pv ∧ tAx ≠ qv ∧ 0 < kt ∧ (e tAx : ℕ) = 2 ^ Kb.len * kt) ∧
    let rt : jc.Sh.Q → J → ℤ → jc.Sh.Q → Puiseux J K := fun i v k q =>
      if arc = true ∧ q = jc.jt then HahnSeries.single (Pi.single tAx (kt : ℤ)) 1
      else ScalarGates.pertRoots (2 ^ Kb.len) i v k xQ fQ q
    LastGateRun (S := S) (H := H) (s := jc.b.shape) φ e hζ jc.Dt arc tAx θq jc.w0 xQ (rt jc.iR qv kR)
      ((PRun.start (s := jc.b.shape) jc.Λ₀ jc.act₀).run e hζ
        (jc.order.map (fun q => (if arc = true ∧ q = jc.jt then OrdMove.pvar q jc.Dt 1 tAx kt
            else if q = jc.iR then OrdMove.pvar q jc.Dt 1 pv kR
            else OrdMove.pure q jc.Dt ArcGates.oneCentre (cent q) : OrdMove J K jc.b.shape)) ++
          [OrdMove.shape jc.cR jc.iR jc.Dt (ScalarGates.shapeEndpoint pv kR (rt jc.iR pv kR))
            (ScalarGates.shapeEndpoint qv kR (rt jc.iR qv kR))])) L

/-- **The reference register gate** (trmean 23–34, 78–88): the
reference object is repeated on all frequencies; after absorbing the present identification its
register gate is a permutation `U₀`. -/
def RefGateOf {P : Type} [Fintype P] [DecidableEq P] (L : Air J qbar P) : Prop :=
  ∃ U₀ : Perm P, L = glPerm _ U₀

end LastGates

end

end SectionConjecture.LogBound.TorusSelection
