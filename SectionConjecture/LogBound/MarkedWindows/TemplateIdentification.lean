import SectionConjecture.LogBound.MarkedWindows.TemplateAssembly

/-!
# The template identifications of `lem:compile5` at both places

W1 of the Addendum (lines 1194–1223) with `η₁ = 0`: the two full operands of each marking are the
values of the leaf trees `E false` and `E true` at gated products of templates, before any window
(trwindow.tex 209–222: "Apply these gates to repeated products of templates … This defines the
actual array at both places"; trmean.tex 21–31 and 53–56; `blueprint/Proof-TemplateProducts.md`
§§1, 2 and 6, option 1; `blueprint/Proof-NativePanel.md` §4).

At infinity the two identifications are the pointwise forms of the hypotheses `hx` and `hy` of
`PassiveWindows.MarkedSource.ofTemplate`. They hold by construction of the terms of a marking:
the real operand `Terms.x` is the gated template tree in sample coordinates and `Terms.y` is the
reference tree in digit order (Proof-TemplateProducts §2, second bullet). The `Built` expression
of the chart (Proof-NativePanel §4, item 2) enters only the cost `FinitePanels.Factors.cost`;
the construction of the terms is separate from it (item 4).

* `PassiveWindows.Terms.moving_eq_of_samples`: the Fourier step turns the tree of the sampled
  leaf gates into the tree of their Fourier conjugates on the same repeated points.
* `PassiveWindows.enter_dft_conj_assoc`: these conjugates in the reassociated form of
  `ArchProducts.templates_pair`.
* `PassiveWindows.Terms.target_eq_of_reference`: the reference operand repeats the reference tree.
* `PassiveWindows.target_sum`: the hypothesis `hy` from the pointwise identity, as
  `PassiveWindows.moving_sum` gives `hx`.

At the receiver the left half is part of the contract `MarkedWindows.LeafRows` (`array_eq`,
`LeafRows.left_sum`), and the points of `hpoint` of `MarkedWindows.paid_of_templates` are chosen
by whoever constructs the contract. The right half is Proof-TemplateProducts §1: the reference
of a test is the product of the templates of the digits of its flag, relabeled to the physical
register. It is not stated here.

* `MarkedWindows.Row.cancel_inverse`, `MarkedWindows.Row.Program.right_eq`: the right input of a
  program undoes exactly its transfer and its last reference gate.
* `MarkedWindows.LeafRows.right_sum`: the hypothesis `hy` of `paid_of_templates` from the pointwise
  identity.
-/

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

open Schanuel.Pairing WindowErrors FinitePanels ArchDecay
open scoped Classical

section Conjugate

variable {ι : Type} {W : Env ι} {X Z : ThermalReg W.thermalScale}
    [Presentation.Sound] [HasCellAction] {N : ℕ} [NeZero N] {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- **The Fourier conjugate of a reassociated leaf gate** (Addendum, line 1198;
`blueprint/Proof-TemplateProducts.md` §2). The Fourier step acts on the belt alone, so conjugating
the gate `invG assocG ⨟ (g ⨷ idG) ⨟ assocG` on `beltP N m ◇ (X ◇ Z)` by it acts as the same
reassociation of the conjugate of `g` on `beltP N m ◇ X`. This puts the leaf gates of
`Terms.moving_eq_of_samples` in the form `invG assocG ⨟ (U ℓ ⨷ idG) ⨟ assocG` of
`ArchProducts.templates_pair`, with `U ℓ` the Fourier conjugate of the sampled leaf gate. -/
theorem enter_dft_conj_assoc (g : beltP N m ◇ X ⇝ beltP N m ◇ X)
    (z : Cell W (beltP N m ◇ (X ◇ Z))) :
    (invG (dftGate (fun i => N * m i) ⨷ idG) ⨟ (invG assocG ⨟ (g ⨷ idG) ⨟ assocG) ⨟
      (dftGate (fun i => N * m i) ⨷ idG)).enter z =
    (invG assocG ⨟ ((invG (dftGate (fun i => N * m i) ⨷ idG) ⨟ g ⨟
      (dftGate (fun i => N * m i) ⨷ idG)) ⨷ idG) ⨟ assocG).enter z := by
  simp only [ScanReading.enter_eq]
  circuit

end Conjugate

variable {α : Type} {u v : Term α} {P d : ℕ} {r : Regime} {k : ℝ}

attribute [local instance] Arch.nonzero

namespace Terms

variable {c : ProductDisks.Chart r k P d} [NeZero P] {p : Factors c}

/-- **The moving operand of a marking is the tree of the Fourier conjugated leaf gates** (W1 at
infinity with `η₁ = 0`; trwindow.tex 209–221; trmean.tex 53–56; Addendum, line 1198;
`blueprint/Proof-TemplateProducts.md` §2 and §6, option 1). Suppose the real operand `a.x`, in
sample coordinates, is the value of a leaf tree `E` at the leaf gates `g l` (for a sampled leaf
gate, the direct sum of its values at the sampled phases) on the repeated points `O_belt ⊠ y l`.
Then `a.moving`, its Fourier transform, is the value of `E` at the Fourier conjugates of the same
gates on the same points: the inverse Fourier transform fixes the repeated input
(`Window.run_dft_repeat`), and the Fourier step is an isometry, so it passes through every chord
(`PlacementMean.carry`). With these conjugates as `U j` and `x₀ j l := O_belt ⊠ y l`, this is the
hypothesis `hm` of `moving_sum`, hence `hx` of `MarkedSource.ofTemplate`; `enter_dft_conj_assoc`
rewrites the conjugates of reassociated gates into the form of `ArchProducts.templates_pair`.

By `Terms.full` the hypothesis `hx` is a statement about the finite representative `Factors.x`:
it must be the gated template itself (Proof-TemplateProducts §2), not merely close to the
chart's array. -/
theorem moving_eq_of_samples (a : Terms u v p) {γ : Type} (E : SignalTerms.Tree γ)
    (g : γ → (beltP P c.w.m ◇ a.X) ⇝ (beltP P c.w.m ◇ a.X)) (y : γ → Cell c.F.W a.X)
    (hx : a.x = E.value fun l => (g l).enter (cellO c.F.W (beltP P c.w.m) ⊠ y l)) :
    a.moving = E.value fun l => (invG (dftGate (fun i => P * c.w.m i) ⨷ idG) ⨟ g l ⨟
      (dftGate (fun i => P * c.w.m i) ⨷ idG)).enter (cellO c.F.W (beltP P c.w.m) ⊠ y l) := by
  have hD (z : Cell c.F.W a.X) : run (invG (dftGate (fun i => P * c.w.m i) ⨷ idG))
      (cellO c.F.W (beltP P c.w.m) ⊠ z) = cellO c.F.W (beltP P c.w.m) ⊠ z := by
    apply run_injective (dftGate (fun i => P * c.w.m i) ⨷ idG)
    rw [run_inv']
    exact (run_dft_repeat _ z).symm
  rw [moving, transform, hx]
  refine (PlacementMean.carry E (isometry_run _) _ _ fun l => ?_).symm
  rw [ScanReading.enter_eq, ScanReading.enter_eq, run_seq, run_seq, hD]

/-- **The reference operand of a marking repeats the reference tree** (W1 at infinity with
`η₁ = 0`; trmean.tex 26–31: "For the other operand repeat the reference on all frequencies";
Addendum, line 1198; `blueprint/Proof-TemplateProducts.md` §2, second bullet: `Terms.y` is the
active reference in digit order and `target` repeats it). If `a.y` is the value of a leaf tree
`E` at gates `g l` of the active register on points `y l`, then `a.target` is the value of `E` at
the gates `idG ⨷ g l`, which do not act on the frequencies, on the repeated points
`O_belt ⊠ y l`. This is the pointwise form of `hy` of `MarkedSource.ofTemplate` (`target_sum`). -/
theorem target_eq_of_reference (a : Terms u v p) {γ : Type} (E : SignalTerms.Tree γ)
    (g : γ → a.X ⇝ a.X) (y : γ → Cell c.F.W a.X)
    (hy : a.y = E.value fun l => (g l).enter (y l)) :
    a.target = E.value fun l => (idG ⨷ g l).enter (cellO c.F.W (beltP P c.w.m) ⊠ y l) := by
  rw [target, baseline, hy]
  refine (PlacementMean.carry E (isometry_pack_left _) _ _ fun l => ?_).symm
  rw [ScanReading.enter_eq, ScanReading.enter_eq, run_par, run_id]

end Terms

variable {q : ProductDisks.Grouped r k d} [NeZero q.P] {p : ∀ j, Factors (q.v j)}

/-- **The right half of W1 at infinity, in root mean square** (W1 with `η₁ = 0`; Addendum,
lines 1198 and 1213; Proof-TemplateProducts §2). If the reference operand of each chart is the
value of the leaf tree `E true` at the gated points of its leaves (`Terms.target_eq_of_reference`),
then the hypothesis `hy` of `full_costs_of_template` and of `MarkedSource.ofTemplate` holds for
every `η₁` and every scale. The counterpart of `moving_sum`. -/
theorem target_sum {u v : Term α} (a : ∀ j, Terms u v (p j)) {γ : Type}
    (E : Bool → SignalTerms.Tree γ)
    (U : ∀ j, γ → (beltP q.P (q.v j).w.m ◇ (a j).X) ⇝ (beltP q.P (q.v j).w.m ◇ (a j).X))
    (x₀ : ∀ j, γ → Cell (q.v j).F.W (beltP q.P (q.v j).w.m ◇ (a j).X))
    (hr : ∀ j, (a j).target = (E true).value fun l => (U j l).enter (x₀ j l)) (η₁ R : ℝ) :
    ∑ j, dist (a j).target ((E true).value fun l => (U j l).enter (x₀ j l)) ^ 2 ≤
      q.m * (η₁ * R) ^ 2 := by
  rw [Finset.sum_eq_zero fun j _ => by rw [hr j, dist_self, sq, mul_zero]]
  positivity

end
end SectionConjecture.LogBound.PassiveWindows

namespace SectionConjecture.LogBound.MarkedWindows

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
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec Lifts.finite

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing
open FlagTests PlacementMean ValuedProducts
open TapTemplates (row)
open FlagReceivers ArcCharts TapCoordinates
open PeriodBounds.ExactCosts VolumeComparison Arith

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

namespace Row

variable {ι : Type} {β : ChargeScale ι} {s : ι → Side} {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {Xc : Type} [PseudoMetricSpace Xc] {P : ℕ} [NeZero P]

omit [OperatorBounds] in
/-- The inverse gate undoes the action of a gate, with no bound on the point: the other order of
`Row.cancel`. -/
theorem cancel_inverse {V : ValuedEnvironment ι} {R : Reg ι} (D : Gate V R)
    (z : ValuedOriginComponent V R) : D.inverse.act (D.act z) = z := by
  apply Component.ext
  rw [Gate.value, Gate.value, ValuedLattice.push_push]
  exact (ValuedLattice.push_congr z.val (.of_forall D.left)).trans z.val.push_one

/-- **The right input of a program on a transported point** (`blueprint/Proof-TemplateProducts.md`
§1, last paragraph). `Program.right` undoes the transfer and then the last reference gate, so on
the image of a point `w` under the last gate and then the transfer it returns `w`. With the
transfer the identity and the last gate the conversion `P_j` from digit to physical coordinates,
this turns the identification of the reference with the template products (§1) into the
pointwise form of `hy` of `paid_of_templates`. -/
theorem Program.right_eq {a : Row b K C i h d P (β.envₚ s p) Xc} {α : Type} {u v : Term α}
    (A : a.Program u v) (w : a.full) :
    A.right ((A.transfer.passive (belt P a.m)).act ((A.last.passive (belt P a.m)).act w)) = w := by
  rw [Program.right, cancel_inverse, cancel_inverse]

end Row

variable {Lf : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {Xc : Type} [PseudoMetricSpace Xc]
    {Rg : Ingress Z K h d} {nr lp : ℕ} {τp : ℕ → ℕ} {L : Type}

omit [OperatorBounds] in
private theorem catAt (V : ValuedEnvironment ℕ) (Y : Reg ℕ) :
    CAT.Space (ValuedOriginComponent V Y) := inferInstance

local instance {β : ChargeScale ℕ} {s : ℕ → Side} {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {Xc : Type} [PseudoMetricSpace Xc] {P : ℕ} [NeZero P]
    (a : Row b K C i h d P (β.envₚ s p) Xc) :
    CAT.Space (ValuedOriginComponent (β.envₚ s p) ((belt P a.m).prod (active a.run))) :=
  catAt _ _

/-- **The right half of W1 at the receiver, in root mean square** (W1 with `η₁ = 0`; Addendum,
lines 1198 and 1213; `blueprint/Proof-TemplateProducts.md` §1 and §2, first bullet). If for each
marking the right input of its program on the reference of the test `j` is the value of the leaf
tree `E true` at the gated points of its leaves (`Row.Program.right_eq` and
Proof-TemplateProducts §1), then the hypothesis `hy` of `LeafRows.paid` and of
`paid_of_templates` holds for every `η₁` and every scale. The counterpart of
`LeafRows.left_sum`. -/
theorem LeafRows.right_sum (F : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp L)
    {α : Type} {u v : Term α} (A : ∀ z, (F.rows z).Program u v) (j : Test)
    (δ : EndpointFlags.Profile (β.envₚ s p))
    (hr : ∀ z, (A z).right ((F.rows z).target j δ) =
      (F.E true).value fun ℓ => (F.gates z ℓ).act (F.points z ℓ)) (η₁ ρ : ℝ) :
    ∑ z, dist ((A z).right ((F.rows z).target j δ))
        ((F.E true).value fun ℓ => (F.gates z ℓ).act (F.points z ℓ)) ^ 2 ≤
      F.M * (η₁ * ρ) ^ 2 := by
  rw [Finset.sum_eq_zero fun z _ => by rw [hr z, dist_self, sq, mul_zero]]
  positivity

end
end SectionConjecture.LogBound.MarkedWindows
