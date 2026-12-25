import SectionConjecture.LogBound.MarkedWindows.Relative
import SectionConjecture.LogBound.ScalarGates.RelativeBlocksRun
import SectionConjecture.LogBound.ArcGates.Terminal

/-!
# The actual relative calculation of a marked row

Lemma 21.5 (`lem:fixD`), Appendix B and Section 23.8. A `MarkedWindows.Row.Calculation` asks
for two agreements in the order `PhysicalWindows.order`, with the retained frequency first.
The common product of the sampled positions must be the active common product, and the full
arc gate of the sampled positions must be the active full arc gate. Here both are derived for
the actual relative calculation: the relative products and the actual terminal gate of the
evaluated steps. The same actual routes, markings and scales are used on both versions (the
marked data keep the final correction), with the true hypotheses `hT₁`, `hT₂` of
`Cloud.collects_actual` on both.

* `FrequencySlots.actual_blocks`: the analogue of `FrequencySlots.operator` for the actual
  terminal unit `Correction.actual T₁ T₂`. The steps `Route.basic` on the labels with the
  retained frequency are blocks of those without it (`FrequencySlots.transport`), and so is
  the jet rescaling. The slots are then reordered by `((r, λ), e, d) ↦ (r, λ, e, d)`.
* `FrequencySlots.relCommon_marked`, `relArc_marked`: the relative products of the marked data
  are `keep` of those of the data (`relCommon_extend`, `relArc_extend`).
* `Row.blocks_relCommon`, `Row.blocks_relArc`, `Row.blocks_actual`: the agreements for gates
  realizing the relative products, and for the actual terminal gates. The gates on the marked
  register are first rewritten to `keep` of the products of the data (`Row.keep_relCommon`,
  `Row.keep_relArc`).
* `Row.Calculation.ofActual`: a calculation of the row from bounded gates realizing the relative
  products on both registers and the evaluated steps on both registers. The full arc gate is
  `actualGate · P · M` (`Row.blocks_full`).
-/

namespace SectionConjecture.LogBound.FrequencySlots

noncomputable section
open Matrix Equiv OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames TorusActions TorusCovariance
open LocalWeights
open TerminalFrames ScalarGates
open scoped Kronecker Classical

section Actual

variable [HasFullValueGroup] {S : Shape} {k : ℕ}
    {L : Type} [Fintype L] [DecidableEq L]
    (p : GL S.Wire (ZMod (2 ^ k)) →* Perm L)
    {c : S.Code} {i : S.Q} (a : Correction c i k) (v : AbsoluteValue ℂ ℝ) {m D E : ℕ}

/-- **The actual terminal unit commutes with selecting the frequency block.** If the evaluated
steps on the labels with the retained frequency and on the labels without it agree with
`Route.basic` along the same routes, with the same jet rescaling on the first step, then the
actual terminal units are blocks of one another in the order of the tapped presentation. -/
theorem actual_blocks
    {T₁' : GL (Fin D × Fin m × L) ℂ} {T₂' : GL (Fin E × Fin D × Fin m × L) ℂ}
    {T₁ : GL (Fin D × L) ℂ} {T₂ : GL (Fin E × Fin D × L) ℂ}
    (hT₁' : ((T₁' : GL _ ℂ) : Matrix _ _ ℂ) *
        (modeScale D (a.start i : ℂ) ⊗ₖ (1 : Matrix (Fin m × L) (Fin m × L) ℂ)) =
      (Route.basic (TorusCovariance.extend p m) v c D a.firstRoute : Matrix _ _ ℂ))
    (hT₂' : ((T₂' : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (TorusCovariance.extend (TorusCovariance.extend p m) D) v a.second E
          a.secondRoute :
        Matrix (Fin E × Fin D × Fin m × L) (Fin E × Fin D × Fin m × L) ℂ))
    (hT₁ : ((T₁ : GL _ ℂ) : Matrix _ _ ℂ) *
        (modeScale D (a.start i : ℂ) ⊗ₖ (1 : Matrix L L ℂ)) =
      (Route.basic p v c D a.firstRoute : Matrix _ _ ℂ))
    (hT₂ : ((T₂ : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (TorusCovariance.extend p D) v a.second E a.secondRoute :
        Matrix (Fin E × Fin D × L) (Fin E × Fin D × L) ℂ)) :
    Blocks (Equiv.prodAssoc (Fin m) L (Fin E × Fin D))
      (Correction.actual T₁' T₂').val (Correction.actual T₁ T₂).val := by
  have hb₁ : Blocks (Blocks.step (Equiv.refl (Fin m × L)) D)
      (Route.basic (TorusCovariance.extend p m) v c D a.firstRoute).val
      (Route.basic p v c D a.firstRoute).val := by
    unfold Route.basic Vertex.leg
    exact transport (fun _ _ _ => rfl) D
      (IsPrimitiveRoot.coe_units_iff.mpr a.firstRoute.left.primitive) _ _
  have hb₂ : Blocks (Blocks.step (Blocks.step (Equiv.refl (Fin m × L)) D) E)
      (Route.basic (TorusCovariance.extend (TorusCovariance.extend p m) D) v a.second E
        a.secondRoute).val
      (Route.basic (TorusCovariance.extend p D) v a.second E a.secondRoute).val := by
    unfold Route.basic Vertex.leg
    exact transport (fun _ _ _ => rfl) E
      (IsPrimitiveRoot.coe_units_iff.mpr a.secondRoute.left.primitive) _ _
  have hs : Blocks (Blocks.step (Equiv.refl (Fin m × L)) D)
      (modeScale D (a.start i : ℂ)⁻¹ ⊗ₖ (1 : Matrix (Fin m × L) (Fin m × L) ℂ))
      (modeScale D (a.start i : ℂ)⁻¹ ⊗ₖ (1 : Matrix L L ℂ)) :=
    Blocks.one.tensor _
  have e₁' : ((T₁' : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (TorusCovariance.extend p m) v c D a.firstRoute : Matrix _ _ ℂ) *
        (modeScale D (a.start i : ℂ)⁻¹ ⊗ₖ (1 : Matrix (Fin m × L) (Fin m × L) ℂ)) := by
    rw [← hT₁', mul_assoc, ← Matrix.mul_kronecker_mul, ArcGates.modeScale_mul,
      mul_inv_cancel₀ (a.start i).ne_zero, ArcGates.modeScale_one, mul_one,
      Matrix.one_kronecker_one, mul_one]
  have e₁ : ((T₁ : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic p v c D a.firstRoute : Matrix _ _ ℂ) *
        (modeScale D (a.start i : ℂ)⁻¹ ⊗ₖ (1 : Matrix L L ℂ)) := by
    rw [← hT₁, mul_assoc, ← Matrix.mul_kronecker_mul, ArcGates.modeScale_mul,
      mul_inv_cancel₀ (a.start i).ne_zero, ArcGates.modeScale_one, mul_one,
      Matrix.one_kronecker_one, mul_one]
  have h₁ : Blocks (Blocks.step (Equiv.refl (Fin m × L)) D) T₁'.val T₁.val := by
    rw [e₁', e₁]
    exact hb₁.mul hs
  have h₂ : Blocks (Blocks.step (Blocks.step (Equiv.refl (Fin m × L)) D) E)
      (T₂' * keep E T₁').val (T₂ * keep E T₁).val := by
    rw [Units.val_mul, Units.val_mul, hT₂', hT₂]
    exact hb₂.mul (keep_blocks h₁ E)
  rintro r s ⟨x, j, l⟩ ⟨y, j', l'⟩
  exact h₂ r s (j, l, x) (j', l', y)

end Actual

end

end SectionConjecture.LogBound.FrequencySlots

namespace SectionConjecture.LogBound.FrequencySlots

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization
open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
open PolyAction PolynomialFrames
open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec
open TerminalFrames LocalWeights
open EndpointFlags

section Marked

variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
variable [HasFullValueGroup] {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
variable (a : Shared b K C i) (D : ℕ+)

/-- The relative common product on the full rack. -/
theorem relCommon_marked : (marked a D).relRun.common = keep D a.relRun.common := by
  -- The intermediate statement keeps the kernel from unfolding `Ordered.relCommon`.
  have h : (Ordered.relProducts (act b a.positions.α K)
      (extend C i D a.steps a.final.left)).common =
      keep D (Ordered.relProducts (act b a.positions.α K) a.steps).common :=
    relCommon_extend (act b a.positions.α K) C i D a.steps a.final.left
  exact h

/-- The relative arc product on the full rack. -/
theorem relArc_marked : (marked a D).relRun.arc = keep D a.relRun.arc := by
  have h : (Ordered.relProducts (act b a.positions.α K)
      (extend C i D a.steps a.final.left)).arc =
      keep D (Ordered.relProducts (act b a.positions.α K) a.steps).arc :=
    relArc_extend (act b a.positions.α K) C i D a.steps a.final.left
  exact h

end Marked

end

end SectionConjecture.LogBound.FrequencySlots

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
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights LocalWeights.UltrametricAbsoluteValue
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

variable [OperatorBounds] {ι : Type} {β : ChargeScale ι} {s : ι → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

local notation "W" => β.envₚ s p

namespace Row

attribute [local instance] ne

variable (a : Row b K C i h d P (β.envₚ s p) X)

/-- The relative common product of the marked data is `keep` of that of the data. -/
theorem relCommon_family (j : ι) : ((family a.run a.m).data j).relRun.common =
    keep (a.m j) (a.run.data j).relRun.common :=
  relCommon_marked (a.run.data j) ⟨a.m j, NeZero.pos _⟩

/-- A gate realizing the relative common product of the marked data realizes `keep` of
that of the data. -/
theorem keep_relCommon
    {rQ : Gate W ((family a.run a.m).labels.prod (family a.run a.m).sweep.modes)}
    (hr : ∀ᶠ j in β.U, rQ.mat j = ((family a.run a.m).data j).relRun.common.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ)) :
    ∀ᶠ j in β.U, rQ.mat j = (keep (a.m j) (a.run.data j).relRun.common).val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ) :=
  hr.mono fun j h => h.trans
    (congrArg (fun x => x.val ⊗ₖ (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ))
      (a.relCommon_family j))

/-- Gates realizing the relative common products on the two registers agree. -/
theorem blocks_relCommon
    {rQ : Gate W ((family a.run a.m).labels.prod (family a.run a.m).sweep.modes)}
    {aQ : Gate W (active a.run)}
    (hr : ∀ᶠ j in β.U, rQ.mat j = ((family a.run a.m).data j).relRun.common.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ))
    (ha : ∀ᶠ j in β.U, aQ.mat j = (a.run.data j).relRun.common.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ)) :
    ∀ᶠ j in β.U, Blocks (PhysicalWindows.order a.run a.m j) (rQ.mat j) (aQ.mat j) := by
  -- Rewriting with `hr` directly is slow in the kernel; the `keep` form is not.
  filter_upwards [a.keep_relCommon hr, ha] with j h₁ h₂
  rw [h₁, h₂]
  exact WindowReindex.tail (F := Fin (a.m j)) (N := a.run.sweep.modes j)
    (a.run.data j).relRun.common.val

/-- The relative arc product of the marked data is `keep` of that of the data. -/
theorem relArc_family (j : ι) : ((family a.run a.m).data j).relRun.arc =
    keep (a.m j) (a.run.data j).relRun.arc :=
  relArc_marked (a.run.data j) ⟨a.m j, NeZero.pos _⟩

/-- A gate realizing the relative arc product of the marked data realizes `keep` of
that of the data. -/
theorem keep_relArc
    {rP : Gate W ((family a.run a.m).labels.prod (family a.run a.m).sweep.modes)}
    (hr : ∀ᶠ j in β.U, rP.mat j = ((family a.run a.m).data j).relRun.arc.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ)) :
    ∀ᶠ j in β.U, rP.mat j = (keep (a.m j) (a.run.data j).relRun.arc).val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ) :=
  hr.mono fun j h => h.trans
    (congrArg (fun x => x.val ⊗ₖ (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ))
      (a.relArc_family j))

/-- Gates realizing the relative arc products on the two registers agree. -/
theorem blocks_relArc
    {rP : Gate W ((family a.run a.m).labels.prod (family a.run a.m).sweep.modes)}
    {aP : Gate W (active a.run)}
    (hr : ∀ᶠ j in β.U, rP.mat j = ((family a.run a.m).data j).relRun.arc.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ))
    (ha : ∀ᶠ j in β.U, aP.mat j = (a.run.data j).relRun.arc.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ)) :
    ∀ᶠ j in β.U, Blocks (PhysicalWindows.order a.run a.m j) (rP.mat j) (aP.mat j) := by
  -- Rewriting with `hr` directly is slow in the kernel; the `keep` form is not.
  filter_upwards [a.keep_relArc hr, ha] with j h₁ h₂
  rw [h₁, h₂]
  exact WindowReindex.tail (F := Fin (a.m j)) (N := a.run.sweep.modes j)
    (a.run.data j).relRun.arc.val

variable (T₁' : ∀ k, GL (Fin ((family a.run a.m).first k) ×
      ((family a.run a.m).data k).run.labels) ℂ)
    (T₂' : ∀ k, GL (Fin ((family a.run a.m).second k) × Fin ((family a.run a.m).first k) ×
      ((family a.run a.m).data k).run.labels) ℂ)
    (T₁ : ∀ k, GL (Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)
    (T₂ : ∀ k, GL (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)
    (ha : ∀ᶠ k in (β.envₚ s p).U, (a.run.data k).final.Aligned)

/-- **The actual terminal gates of the two registers agree**, for the evaluated steps along the
same routes and with the same jet rescaling on both. -/
theorem blocks_actual
    (hT₁' : ∀ᶠ k in (β.envₚ s p).U, ((T₁' k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale ((family a.run a.m).first k)
          (((family a.run a.m).data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix ((family a.run a.m).data k).run.labels
            ((family a.run a.m).data k).run.labels ℂ)) =
      (Route.basic ((family a.run a.m).data k).run.act ν C ((family a.run a.m).first k)
        ((family a.run a.m).data k).final.firstRoute : Matrix _ _ ℂ))
    (hT₂' : ∀ᶠ k in (β.envₚ s p).U, ((T₂' k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend ((family a.run a.m).data k).run.act ((family a.run a.m).first k)) ν
        ((family a.run a.m).data k).final.second ((family a.run a.m).second k)
        ((family a.run a.m).data k).final.secondRoute :
        Matrix (Fin ((family a.run a.m).second k) × Fin ((family a.run a.m).first k) ×
            ((family a.run a.m).data k).run.labels)
          (Fin ((family a.run a.m).second k) × Fin ((family a.run a.m).first k) ×
            ((family a.run a.m).data k).run.labels) ℂ))
    (hT₁ : ∀ᶠ k in (β.envₚ s p).U, ((T₁ k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale (a.run.first k) ((a.run.data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix (a.run.data k).run.labels (a.run.data k).run.labels ℂ)) =
      (Route.basic (a.run.data k).run.act ν C (a.run.first k) (a.run.data k).final.firstRoute :
        Matrix _ _ ℂ))
    (hT₂ : ∀ᶠ k in (β.envₚ s p).U, ((T₂ k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend (a.run.data k).run.act (a.run.first k)) ν (a.run.data k).final.second
        (a.run.second k) (a.run.data k).final.secondRoute :
        Matrix (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels)
          (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)) :
    ∀ᶠ j in β.U, Blocks (PhysicalWindows.order a.run a.m j)
      (((family a.run a.m).actualGate T₁' T₂' ha hT₁' hT₂').mat j)
      ((a.run.actualGate T₁ T₂ ha hT₁ hT₂).mat j) := by
  filter_upwards [hT₁', hT₂', hT₁, hT₂] with j h₁ h₂ h₃ h₄
  exact actual_blocks (a.run.data j).run.act (a.run.data j).final ν h₁ h₂ h₃ h₄

/-- **The actual relative calculation of a marked row.** Bounded gates `rP`, `rQ` and `aP`,
`aQ` realize the relative arc and common products on the register with the retained frequency
and on the active register, and `T₁'`, `T₂'` and `T₁`, `T₂` are the evaluated steps on the two
registers, along the same routes and with the same jet rescaling. The terminal gates are the
actual terminal gates, and the full arc gate on the active register is
`actualGate · aP · M`. -/
def Calculation.ofActual
    {rP rQ : Gate W ((family a.run a.m).labels.prod (family a.run a.m).sweep.modes)}
    {aP aQ : Gate W (active a.run)}
    (hrP : ∀ᶠ j in β.U, rP.mat j = ((family a.run a.m).data j).relRun.arc.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ))
    (hrQ : ∀ᶠ j in β.U, rQ.mat j = ((family a.run a.m).data j).relRun.common.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ))
    (haP : ∀ᶠ j in β.U, aP.mat j = (a.run.data j).relRun.arc.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ))
    (haQ : ∀ᶠ j in β.U, aQ.mat j = (a.run.data j).relRun.common.val ⊗ₖ
      (1 : Matrix (a.run.sweep.modes j) (a.run.sweep.modes j) ℂ))
    (hT₁' : ∀ᶠ k in (β.envₚ s p).U, ((T₁' k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale ((family a.run a.m).first k)
          (((family a.run a.m).data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix ((family a.run a.m).data k).run.labels
            ((family a.run a.m).data k).run.labels ℂ)) =
      (Route.basic ((family a.run a.m).data k).run.act ν C ((family a.run a.m).first k)
        ((family a.run a.m).data k).final.firstRoute : Matrix _ _ ℂ))
    (hT₂' : ∀ᶠ k in (β.envₚ s p).U, ((T₂' k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend ((family a.run a.m).data k).run.act ((family a.run a.m).first k)) ν
        ((family a.run a.m).data k).final.second ((family a.run a.m).second k)
        ((family a.run a.m).data k).final.secondRoute :
        Matrix (Fin ((family a.run a.m).second k) × Fin ((family a.run a.m).first k) ×
            ((family a.run a.m).data k).run.labels)
          (Fin ((family a.run a.m).second k) × Fin ((family a.run a.m).first k) ×
            ((family a.run a.m).data k).run.labels) ℂ))
    (hT₁ : ∀ᶠ k in (β.envₚ s p).U, ((T₁ k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale (a.run.first k) ((a.run.data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix (a.run.data k).run.labels (a.run.data k).run.labels ℂ)) =
      (Route.basic (a.run.data k).run.act ν C (a.run.first k) (a.run.data k).final.firstRoute :
        Matrix _ _ ℂ))
    (hT₂ : ∀ᶠ k in (β.envₚ s p).U, ((T₂ k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend (a.run.data k).run.act (a.run.first k)) ν (a.run.data k).final.second
        (a.run.second k) (a.run.data k).final.secondRoute :
        Matrix (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels)
          (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)) :
    a.Calculation where
  rackP := rP
  rackQ := rQ
  rackG := (family a.run a.m).actualGate T₁' T₂' ha hT₁' hT₂'
  square := Cloud.relSquare_eventually (PhysicalWindows.paths a.m a.paths) hrP hrQ
  collects := ((family a.run a.m).collects_actual T₁' T₂' ha hT₁' hT₂').1
  collects_inverse := ((family a.run a.m).collects_actual T₁' T₂' ha hT₁' hT₂').2
  activeQ := aQ
  activeL := WindowReindex.product (a.run.actualGate T₁ T₂ ha hT₁ hT₂)
    (WindowReindex.product aP (Cloud.input a.paths W))
  blocks_Q := a.blocks_relCommon hrQ haQ
  blocks_L := blocks_full (a.blocks_actual T₁' T₂' T₁ T₂ ha hT₁' hT₂' hT₁ hT₂)
    (a.blocks_relArc hrP haP)

end Row

end
end SectionConjecture.LogBound.MarkedWindows
