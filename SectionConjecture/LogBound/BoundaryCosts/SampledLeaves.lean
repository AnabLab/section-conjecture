import SectionConjecture.LogBound.BoundaryCosts.GroupedCharts
import SectionConjecture.LogBound.BoundaryCosts.TreeSamples
import SectionConjecture.LogBound.FinitePanels.Factors
import SectionConjecture.LogBound.FullRows.EvaluatedInverse
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayProof

/-!
# The sampled leaves of a marked chart

Lemma 22.1 (`lem:compile5`, trmean.tex 53–58: the operands are "a geodesic expression with leaves
gated products of templates", whose "leaf gates on full arrays are Fourier conjugates of the
sampled operators for a single marking"), trwindow.tex 209–221, addendum W1 and W5 (lines 1198,
1202, 1213, 1215), Proof-TemplateProducts §2 ("using the same sample index in every factor of a
leaf") and §6 (the variant with `η₁ = 0`). This is the complex side of the O5 leaf identification
of #2100: the data from which the witness `Factors.TreeSamples` of the actual moving factor is
built.

* `Factors.SampledLeaves`: on the designated tray of the finite factors of a chart, the template
  point and the gate at each phase of every leaf, the gate being the evaluation of a stored
  single-sample unit at a phase port; the column and belt gates at the sampled rotations; the
  moving factor as the tree of the gated leaves; continuity and the placed samples.
* `SampledLeaves.f`: the phase function of a leaf, *defined* from the gates and points.
* `SampledLeaves.M`, `u_mat`, `v_mat`, `continuous_f`, `placed_f`: the hypotheses of
  `Factors.TreeSamples.of_gates` in exactly its form.
* `SampledLeaves.samples`: the witness `Factors.TreeSamples p z E S.f` of the moving factor, by
  `TreeSamples.of_gates`.
* `SampledLeaves.back`: the inverse matrices of the gates are the evaluations of the inverse units
  (from convergence and the unit law, `FullRows.eq_evalM_inv_of_mul_eq_one`).
-/

namespace SectionConjecture.LogBound.FinitePanels.Factors

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks VolumeComparison

local instance : InterpolationSystem := recovery.sky

variable {P d : ℕ} {r : Regime} {k : ℝ} {c : ProductDisks.Chart r k P d}

/-- **The sampled leaves of one marked chart** (the complex side of the O5 leaf identification of
#2100; trmean.tex 53–58; trwindow.tex 209–221: "For each marking separately evaluate its gates on
the simultaneous rotations of the starting phase … Apply these gates to repeated products of
templates"; addendum W1, W5, lines 1198, 1202, 1213, 1215; Proof-TemplateProducts §§2, 6). On the
designated tray `p.t` of the finite factors `p` of the chart `c`, the leaves of the tree `E`
carry:
* a port equivalence `rel` of the tray register with the ports `Pv` of the stored single-sample
  units `unit`, a template point `x l`, and a gate `gate l θ` at each phase `θ`, which on eventually
  all windows and uniformly in the phase is the evaluation of `unit l` at the phase port
  `port θ`, relabelled along `rel` (`eval`), where `unit l` and its inverse converge absolutely
  (`absolute`); the inverse matrices follow (`SampledLeaves.back`);
* the column gates `u l j` and the belt gate `v l`: the gate at the sampled rotations
  `c.α z * c.τ i * Window.sample (j i)` and the row block diagonal of these samples (`hu`, `hv`);
* the moving factor `p.x` as the tree `E` of the gated leaves (`hx`, the field `full` of
  `TreeSamples`); the phase functions are continuous, and the placed columns are their samples at
  the ultralimit phases (`placed`).

Use (answers of adamtopaz on #2098, 26 Dec). For the moving seed `s := p₀.seed ν t γ j`, realized
by `r := r γ j` on the disk `Dk`, the chart is `r.chart Dk`, `E` is `D.E false` on `D.I ⊕ D.J`, and
`p.x` is the template spool. The units are the moving gates of the seed in its own coordinates,
with `Jv := Bool`, `Kv := s.K`, and the phase port is
`port θ := s.ℓ.port s.σ (angles r.u r.j (z, θ))`, which unfolds to
`Port.tinted s.σ s.ℓ.e s.ℓ.S (angles r.u r.j (z, θ))` (`Realized.moves`, `BoundaryCosts.angles`,
`HodgeBounds.DiagramBounds.act`). It is the same port at every window, because `act` repeats one
`Spin`, private angle included, over the window index. If a unit has undergone a change of
variables, the equality of its evaluations with those of the seed's gate is kept with it. Through
`Aface_eq` the moving face is `serve (act …) d.meal n`; each shot `.shot j e` of `d.meal`
is the gate `g j` on the template `warm e` padded by origins and behind the port
permutation `serve P j` (`dine_shot`), so `x l` and `rel` record that padding and permutation, and
the blends are chords at their actual parameters (`dine_blend`). Compatibility with the transport
`put` of the realization stays explicit: the exact leaf estimate applies when `put` gives the same
padded gated leaves and preserves the chords. The reference leaves `.inr j`,
which `D.E false` does not read, carry the identity unit and the identity gate. The moving part
(seed realization, left tree and these leaves) is shared by the four ordinary tests; H has its own
design. -/
structure SampledLeaves (p : Factors c) (z : UnitAddTorus (Fin d)) {L : Type}
    (E : SignalTerms.Tree L) {Jv Kv : Type} [Field Kv] [Fintype Jv]
    (Pv : c.ι → Type) [∀ i, Fintype (Pv i)] [∀ i, DecidableEq (Pv i)]
    (unit : L → ∀ i, (Matrix (Pv i) (Pv i) (Puiseux Jv Kv))ˣ)
    (port : Circle → Port Jv Kv .arch) where
  /-- The port equivalence of the tray register with the ports of the stored units. -/
  rel : ∀ i, (c.X ◇ p.t.reg) i ≃ Pv i
  /-- The template point of each leaf. -/
  x : L → Hall c.F.C (c.X ◇ p.t.reg)
  /-- The gate of each leaf at each phase. -/
  gate : L → Circle → (c.X ◇ p.t.reg) ⇝ (c.X ◇ p.t.reg)
  /-- The stored units and their inverses converge absolutely at every phase port. -/
  absolute : ∀ l, ∀ᶠ i in c.F.W.U, ∀ θ,
    (port θ).Absolute (unit l i).val ∧ (port θ).Absolute (unit l i).inv
  /-- The gate is the evaluation of the stored unit at the phase port. -/
  eval : ∀ l, ∀ᶠ i in c.F.W.U, ∀ θ,
    (gate l θ).mat i = ((port θ).evalM (unit l i).val).submatrix (rel i) (rel i)
  /-- The column gates. -/
  u : L → Batch.Index c.w.all → (c.X ◇ p.t.reg) ⇝ (c.X ◇ p.t.reg)
  /-- A column gate is the gate at the sampled rotations of its column. -/
  hu : ∀ l j i, (u l j).mat i = (gate l (c.α z * c.τ i * Window.sample (j i))).mat i
  /-- The belt gate of each leaf. -/
  v : L → (c.w.Belt c.F ◇ c.X ◇ p.t.reg) ⇝ (c.w.Belt c.F ◇ c.X ◇ p.t.reg)
  /-- The belt gate is the row block diagonal of the sampled gates. -/
  hv : ∀ l i, (v l).mat i =
    OAI.Analysis.MatrixNorm.rowBlockDiagonal fun s =>
      (gate l (c.α z * c.τ i * Window.sample s)).mat i
  /-- The moving factor is the tree `E` at the gated leaves (`TreeSamples.full`). -/
  hx : p.x = E.value fun l => run (v l) (hallO c.F.C (c.w.Belt c.F) ⊠ x l)
  /-- The phase functions are continuous (`TreeSamples.continuous`). -/
  continuous : ∀ l, Continuous fun θ => c.s.place p.t (run (gate l θ) (x l))
  /-- The placed columns are the samples of the phase functions (`TreeSamples.placed`). -/
  placed : ∀ l j, c.s.place p.t (run (u l j) (x l)) =
    pick c.F.b.U c.w.all (fun i s => c.α z * c.τ i * Window.sample s)
      (fun θ => c.s.place p.t (run (gate l θ) (x l))) j

namespace SampledLeaves

variable {p : Factors c} {z : UnitAddTorus (Fin d)} {L : Type} {E : SignalTerms.Tree L}
    {Jv Kv : Type} [Field Kv] [Fintype Jv]
    {Pv : c.ι → Type} [∀ i, Fintype (Pv i)] [∀ i, DecidableEq (Pv i)]
    {unit : L → ∀ i, (Matrix (Pv i) (Pv i) (Puiseux Jv Kv))ˣ}
    {port : Circle → Port Jv Kv .arch}
    (S : SampledLeaves p z E Pv unit port)

/-- **The phase function of a leaf, derived from the data**: the placed template point under the
leaf gate at the phase. This is the `f` of `Factors.TreeSamples` and of `Joint`. -/
def f (l : L) (θ : Circle) : c.s.P c.X := c.s.place p.t (run (S.gate l θ) (S.x l))

/-- The single-column matrices of a leaf: its gate at the sampled rotations of the chart. -/
def M (l : L) (i : c.ι) (s : c.w.all i) : Matrix ((c.X ◇ p.t.reg) i) ((c.X ◇ p.t.reg) i) ℂ :=
  (S.gate l (c.α z * c.τ i * Window.sample s)).mat i

/-- The column gates in the form of `TreeSamples.of_gates`. -/
theorem u_mat (l : L) (j : Batch.Index c.w.all) (i : c.ι) : (S.u l j).mat i = S.M l i (j i) :=
  S.hu l j i

/-- The belt gates in the form of `TreeSamples.of_gates`. -/
theorem v_mat (l : L) (i : c.ι) :
    (S.v l).mat i = OAI.Analysis.MatrixNorm.rowBlockDiagonal (S.M l i) :=
  S.hv l i

theorem continuous_f (l : L) : Continuous (S.f l) := S.continuous l

theorem placed_f (l : L) (j : Batch.Index c.w.all) :
    c.s.place p.t (run (S.u l j) (S.x l)) =
      pick c.F.b.U c.w.all (fun i s => c.α z * c.τ i * Window.sample s) (S.f l) j :=
  S.placed l j

/-- **The witness of the moving factor** (`Factors.TreeSamples`): the gated leaves of the chart
on one tray at the sampled rotations, with the phase functions `S.f` derived from the gates and
the template points. -/
def samples : TreeSamples p z E S.f :=
  TreeSamples.of_gates S.x S.u S.v S.M S.u_mat S.v_mat S.hx S.continuous_f S.placed_f

/-- **The inverses of the leaf gates are evaluated from the inverse units** (W5: "Every gate and
inverse"), on eventually all windows and uniformly in the phase. -/
theorem back (l : L) : ∀ᶠ i in c.F.W.U, ∀ θ,
    (S.gate l θ).back i = ((port θ).evalM (unit l i).inv).submatrix (S.rel i) (S.rel i) :=
  ((S.absolute l).and (S.eval l)).mono fun i hi θ =>
    FullRows.eq_evalM_inv_of_mul_eq_one (port θ) (S.rel i) (unit l i) (hi.1 θ).1 (hi.1 θ).2
      (hi.2 θ) ((S.gate l θ).ok.forward i)

end SampledLeaves

end
end SectionConjecture.LogBound.FinitePanels.Factors
