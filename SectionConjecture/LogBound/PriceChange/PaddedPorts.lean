import SectionConjecture.LogBound.PriceChange.FixedBank

/-!
# Keeping the padding in the arithmetic port order

Trmean 53–88. When moving units are placed on the full register
they are tensored with the identity on the padding. Keep that
register as well as the layout and numbering in the comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.FixedPorts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit Window
open scoped Classical

variable {ι : Type} (X : Reg ι)

/-- A bank layout together with the exact padding register and its
position in the port order. -/
abbrev Padded (i : ι) (n : ℕ) :=
  Σ A : Reg ι, Ports (Fin n × (X i × A i))

private theorem pad_eq (w : ThermalScale ι) (i : ι) (q : ℕ) :
    (⟨(ampR (X.post w) q).toReg, padOrder X w i q⟩ : Σ A : Reg ι, pad X q i ≃ A i) =
      ⟨pad X q, Equiv.refl _⟩ := by
  induction q with
  | zero => rfl
  | succ q ih =>
    exact congrArg (fun a : Σ A : Reg ι, pad X q i ≃ A i =>
      (⟨a.1.prod a.1, a.2.prodCongr a.2⟩ : Σ A : Reg ι, pad X (q+1) i ≃ A i)) ih

private theorem include_pad (w : ThermalScale ι) (i : ι) (q : ℕ)
    {n : ℕ} (L : PortLayout)
    (leg : Fin n × (X i × (ampR (X.post w) q) i) ≃ L.port) :
    (⟨(ampR (X.post w) q).toReg, L, leg⟩ : Padded X i n) =
      ⟨pad X q, L, ((Equiv.refl _).prodCongr
        ((Equiv.refl _).prodCongr (padOrder X w i q))).trans leg⟩ := by
  have aux (a : Σ A : Reg ι, pad X q i ≃ A i) (ha : a = ⟨pad X q, Equiv.refl _⟩)
      (r : Fin n × (X i × a.1 i) ≃ L.port) :
      (⟨a.1, L, r⟩ : Padded X i n) = ⟨pad X q, L,
        ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr a.2)).trans r⟩ := by
    subst a
    rfl
  exact aux _ (pad_eq X w i q) leg

section Chart

open Filter OAI.Analysis.Harmonic VolumeComparison
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels PassiveWindows Schanuel.Pairing

local instance paddedSky : InterpolationSystem := recovery.sky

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
local notation "fixed" => bank X.toReg P c.w.m τ ε B.q i
local notation "fixedLeg" => leg X.toReg P c.w.m τ ε B.q i

include hε in
/-- The permutation on the bank agrees with the prescribed one before
forming the tensor product with the identity on the padding. -/
theorem physical_padded :
    (⟨(ampR X B.q).toReg, ((code₀).bank i).W.gen.portLayout, actualLeg⟩ :
      Padded X.toReg i (P * c.w.m i)) =
    ⟨pad X.toReg B.q, (fixed).W.gen.portLayout, fixedLeg⟩ := by
  refine (include_pad X.toReg c.F.W.thermalScale i B.q _ (actualLeg)).trans ?_
  exact congrArg (fun p => (⟨pad X.toReg B.q, p⟩ : Padded X.toReg i (P * c.w.m i)))
    (physical_ports (c := c) B g he G hw D cf π τ hS i hε)

end Chart
end
end SectionConjecture.LogBound.PriceChange.FixedPorts
