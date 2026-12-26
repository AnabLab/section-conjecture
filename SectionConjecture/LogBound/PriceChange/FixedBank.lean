import SectionConjecture.LogBound.PriceChange.FixedPorts

/-!
# Bank and port order before choosing the sample

Trmean 53–88 and Proof-TemplateProducts §§4–6. On the original
arithmetic registers, put one wire at the prescribed pace times the
temperature and the remaining wires at zero. Carry the bank and both
coordinate identifications through the same doublings as the amplifier.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.FixedPorts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit Window
open scoped Classical

variable {ι : Type} (X : Reg ι)

/-- The canonical bank includes zero among the sites. -/
private def asBank {A : Type} [Fintype A] (u : Scored.Wire A) : Scored.Bank A where
  W := u
  sites := u.gen.portLayout.sites
  anchor := ⟨0, u.gen.portLayout.zero_mem_sites⟩
  cover := fun _ h => (PortLayout.mem_sites ..).mpr (.inr h)

/-- Pad the heated slot with unused copies. -/
def padWire (z : ℝ) (i : ι) : (n : ℕ) → Scored.Wire (pad X n i)
  | 0 => .atom z (X i)
  | n+1 => (padWire z i n).prod (.atom 0 (pad X n i))

/-- Copy order in the ports of the heated register. -/
def padLeg (z : ℝ) (i : ι) : (n : ℕ) →
    pad X n i ≃ (padWire X z i n).gen.portLayout.port
  | 0 => Equiv.refl _
  | n+1 => (padLeg z i n).prodCongr (Equiv.refl _)

variable (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)]

/-- A bank fixed by the belt, the active register, the formal
temperature and the pace at this raw day. -/
def bank (τ ε : ℝ) (n : ℕ) (i : ι) : Scored.Bank (row X P m n i) :=
  asBank ((Scored.Wire.atom 0 (belt P m i)).prod
    ((Scored.Wire.atom (0 * ε) (X i)).prod (padWire X (τ * ε) i n)))

/-- Arithmetic port numbering, with the belt first. -/
def leg (τ ε : ℝ) (n : ℕ) (i : ι) : row X P m n i ≃ (bank X P m τ ε n i).Leg :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (padLeg X (τ * ε) i n))

theorem plain_leg (τ ε : ℝ) (n : ℕ) (i : ι) :
    (bank X P m τ ε n i).W.Plain (leg X P m τ ε n i) := by
  have h : (padWire X (τ * ε) i n).Plain (padLeg X (τ * ε) i n) := by
    induction n with
    | zero => exact Scored.Wire.plain_atom _ _
    | succ n ih => exact ih.prod (Scored.Wire.plain_atom _ _)
  exact (Scored.Wire.plain_atom _ _).prod ((Scored.Wire.plain_atom _ _).prod h)

/-- Keep the register, the exact scored bank and both legs together.
This allows a dependent consumer of all the data to rewrite in one step. -/
abbrev Ordered (i : ι) (R : Type) :=
  Σ A : Reg ι, Σ b : Scored.Bank (A i), (R ≃ A i) × (A i ≃ b.Leg)

section Thermal

variable {W : Env ι} [Presentation.Sound] [HasCellAction] [HasInterchange]
    (T : GHZ.System W) (hx : (X.post W.thermalScale).Warm)
    (τ : ℝ) (i : ι)

private theorem pad_ordered (n : ℕ) :
    (⟨(ampR (X.post W.thermalScale) n).toReg,
      (ArchProducts.bank T hx τ n).bank i, padOrder X W.thermalScale i n,
      ArchProducts.bankLeg T hx τ i n⟩ : Ordered i (pad X n i)) =
    ⟨pad X n, asBank (padWire X (τ * W.eps i) i n),
      Equiv.refl _, padLeg X (τ * W.eps i) i n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let next (b : Ordered i (pad X n i)) : Ordered i (pad X (n+1) i) :=
      ⟨b.1.prod b.1, asBank (b.2.1.W.prod (.atom 0 (b.1 i))),
        b.2.2.1.prodCongr b.2.2.1, b.2.2.2.prodCongr (Equiv.refl _)⟩
    exact congrArg next ih

/-- The full arithmetic bank, with its raw and port orders, agrees with
the original wire product at the chosen pace. -/
theorem ordered (n : ℕ) :
    (⟨(beltP P m ◇ (X.post W.thermalScale ◇ ampR (X.post W.thermalScale) n)).toReg,
      ((ScanReading.Product.origin W (beltP P m)).prod (ArchProducts.both T hx 0 τ n)).bank i,
      thermalOrder X P m W.thermalScale n i,
      (Equiv.refl _).prodCongr (ArchProducts.bothLeg T hx 0 τ n i)⟩ :
        Ordered i (row X P m n i)) =
    ⟨row X P m n, bank X P m τ (W.eps i) n i, Equiv.refl _, leg X P m τ (W.eps i) n i⟩ := by
  let front (b : Ordered i (pad X n i)) : Ordered i (row X P m n i) :=
    ⟨(belt P m).prod (X.prod b.1), asBank ((Scored.Wire.atom 0 (belt P m i)).prod
      ((Scored.Wire.atom (0 * W.eps i) (X i)).prod b.2.1.W)),
      (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr b.2.2.1),
      (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr b.2.2.2)⟩
  exact congrArg front (pad_ordered X T hx τ i n)

end Thermal

/-- The layout and its indexing as one dependent pair. -/
abbrev Ports (R : Type) := Σ M : PortLayout, R ≃ M.port

private theorem cast_leg {R : Type} {a b : Ports R} (h : a = b) :
    a.2.trans (Equiv.cast (congrArg PortLayout.port (congrArg Sigma.fst h))) = b.2 := by
  subst b
  rfl

section Chart

open Filter OAI.Analysis.Harmonic VolumeComparison
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels PassiveWindows Schanuel.Pairing

local instance fixedBankSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    (B : OperandLetters.Design) {X : ThermalReg c.F.W.thermalScale}
    (g : B.I → beltP P c.w.m ◇ X ⇝ beltP P c.w.m ◇ X)
    {p' : ∀ i, ThermalPrice.Thermal (c.F.W.t i)}
    (he : ∀ᶠ i in c.F.W.U, c.F.W.price i = p' i) (G : GHZ.System (modify c.F.W p'))
    (hw : X.Warm) (D : ∀ l, Fin (B.g l) → ThermalReg c.F.W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, X i ≃ ∀ j, D l j i)
    (τ : ℝ) {S : ℝ} (hS : 0 < S) (i : c.ι) {ε : ℝ} (hε : c.F.W.eps i = ε)

local notation "code₀" => physicalCode (c := c) B g he G hw D cf π τ hS
local notation "actualLeg" => physicalLeg (c := c) B g he G hw D cf π τ hS i
local notation "order" => thermalOrder X.toReg P c.w.m c.F.W.thermalScale B.q i
local notation "raw" => row X.toReg P c.w.m B.q
local notation "fixed" => bank X.toReg P c.w.m τ ε B.q i
local notation "fixedLeg" => leg X.toReg P c.w.m τ ε B.q i

include hε

/-- The physical code has the exact bank and numbering prescribed by
the arithmetic data. Only the pace equality is needed from the day. -/
theorem physical_ordered :
    (⟨(beltP P c.w.m ◇ (X ◇ ampR X B.q)).toReg, (code₀).bank i, order, actualLeg⟩ :
      Ordered i ((raw) i)) = ⟨raw, fixed, Equiv.refl _, fixedLeg⟩ := by
  subst ε
  exact ordered X.toReg P c.w.m G hw τ i B.q

/-- Simultaneous identification of the entire block layout and its
port order, so dependent expressions can be transported together. -/
theorem physical_ports :
    (⟨((code₀).bank i).W.gen.portLayout, (order).trans (actualLeg)⟩ : Ports ((raw) i)) =
      ⟨(fixed).W.gen.portLayout, fixedLeg⟩ :=
  congrArg (fun b : Ordered i ((raw) i) =>
    (⟨b.2.1.W.gen.portLayout, b.2.2.1.trans b.2.2.2⟩ : Ports ((raw) i)))
    (physical_ordered (c := c) B g he G hw D cf π τ hS i hε)

theorem physical_layout :
    ((code₀).bank i).W.gen.portLayout = (fixed).W.gen.portLayout :=
  congrArg Sigma.fst (physical_ports (c := c) B g he G hw D cf π τ hS i hε)

theorem physical_leg :
    ((order).trans (actualLeg)).trans (Equiv.cast (congrArg PortLayout.port
      (physical_layout (c := c) B g he G hw D cf π τ hS i hε))) = fixedLeg :=
  cast_leg (physical_ports (c := c) B g he G hw D cf π τ hS i hε)

/-- In particular both sides use units of the same Puiseux block ring. -/
theorem physical_blocks (J K : Type) [Field K] :
    (FullRows.Block ((code₀).bank i).W.gen.portLayout J K)ˣ =
      (FullRows.Block (fixed).W.gen.portLayout J K)ˣ :=
  congrArg (fun M => (FullRows.Block M J K)ˣ)
    (physical_layout (c := c) B g he G hw D cf π τ hS i hε)

end Chart

end
end SectionConjecture.LogBound.PriceChange.FixedPorts
