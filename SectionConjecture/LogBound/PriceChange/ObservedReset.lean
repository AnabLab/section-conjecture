import SectionConjecture.LogBound.PriceChange.OrdinaryObservation
import SectionConjecture.LogBound.PriceChange.OrdinaryReading

/-!
# The observed ordinary reset bank is the issued one

Trchoice 348–425 and trmean 190–253. At a successful label every ordinary
occurrence is the issued occurrence read at the current branch and embedding
(`Moving.reread`). Its digits, layout, axes, terminal unit and reset are the
issued ones. Then the reset bank compiled from the observed occurrences equals
the bank compiled at issue (`ResetEntry.banks_atObservation` together with
`Moving.reread_same_units`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance observedResetBankSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

namespace ResetEntry

variable {k J α η : ℝ} {Y L : Type} [Fintype Y] [Field L] [NumberField L]
    {n : ℕ} {M : Reg ℕ} {i : ℕ} {m m' : Menu} {R : Type} {r : R → List ℝ}

local notation "Entry₀" => ResetEntry k J α η n M i m m' r Y L

/-- An occurrence recorded from programs whose bundle is the observed reading
of an issued entry, with the issued digits, layout, axes, terminal unit and
reset, is that observation of the issued entry. The index types of the two
programs may be given separately; only the bundled programs are compared. -/
theorem resetEntry_eq_atObservation (x : Entry₀)
    (o : Σ p : HRead x.data.moving, p.moving.Chart Y)
    {B' : Type} [Fintype B'] {ι' : B' → Type} [∀ z, Finite (ι' z)] {η'' : ℝ}
    {p : Moving ι' k J α} {s : Program k η'' J α}
    {hm : p.prep.meal.menu = m} {hm' : s.prep.meal.menu = m'}
    {D : DigitLayout (p.page η n) M (scalarPage s n) (pairSites k m m') r}
    {hw : ((p.page η n).prod (M.prod (scalarPage s n))).Dyadic} {b : p.Chart Y}
    {χ : Bool ↪ Y} {u : Air Y L (M i × scalarPage s n i)} {ρ : Equiv.Perm p.Y}
    (he : entryPrograms p s = entryPrograms o.1.moving (o.1.scalar x.data.scalar))
    (hD : HEq D x.digits) (hb : HEq b o.2) (hχ : χ = x.axes) (hu : HEq u x.terminal)
    (hρ : HEq ρ x.reset) :
    resetEntry p s hm hm' D hw b χ u ρ = x.atObservation o := by
  unfold entryPrograms at he
  injection he with hB hfin hι hp hη hs
  subst hB
  obtain rfl := eq_of_heq hfin
  obtain rfl := eq_of_heq hι
  obtain rfl := eq_of_heq hp
  subst hη
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hb
  subst hχ
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hρ
  rfl

variable {A : Type} [Fintype A] (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {t C ζ : ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (φ : L →+* qbar) {depth : Y → ℕ+} (S : Y → ℝ)
    (last : GrowthBudget L depth) {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+)
    (shift : Y → Circle) {N : ℕ} (order : Fin N ≃ A × Fin P)

/-- **The observed reset bank is the issued bank.** Each issued entry is read
at one branch `ℓ'` and embedding `σ'`, with new depths and phases on its wires
and its chart. The bank compiled from these observations, with the issued
price, equals the bank compiled at issue (trchoice 348–425). -/
theorem banks_reread (x : A → Entry₀) (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ)
    (hd : ∀ j, ℓ'.d = (x j).data.moving.ℓ.d) (W : ∀ j a, ((x j).data.moving.r a).A → ℝ)
    (hW : ∀ j a b, W j a (((x j).data.moving.r a).axis b) = ℓ'.S b)
    (phase : ∀ j a, ((x j).data.moving.r a).A → Circle) (T : A → Y → ℝ)
    (ψ : A → Y → Circle) (hT : ∀ j a, T j ∘ (x j).chart.wire a = W j a)
    (hψ : ∀ j a z, z ∉ Set.range ((x j).data.moving.r a).axis →
      ψ j ((x j).chart.wire a z) = phase j a z) :
    banks P d fit F q hc K hz φ S last slot wind shift order
      (fun j => (x j).atObservation
        ⟨(x j).data.moving.reread ℓ' σ' (hd j) (W j) (hW j) (phase j),
          (x j).chart.reread (T j) (ψ j) (hT j) (hψ j)⟩) =
    banks P d fit F q hc K hz φ S last slot wind shift order x :=
  banks_atObservation P d fit F q hc K hz φ S last slot wind shift order x _
    fun j => Moving.reread_same_units (x j).left η n i φ depth (x j).chart (T j) (ψ j)
      (hT j) (hψ j)

/-- The same identity for occurrences recorded from the observed programs,
compared with the issued entries through `resetEntry_eq_atObservation`. -/
theorem banks_of_observed (x : A → Entry₀) (e : A → Entry₀)
    (y : ∀ j, Σ p : HRead (x j).data.moving, p.moving.Chart Y)
    (same : ∀ j, HRead.SameUnits (B := (x j).data.B)
      (k := k) (J := J) (α := α) (v := (x j).data.moving) (ι := (x j).data.ι)
      (x j).left η n i φ depth (y j) (x j).original)
    (he : ∀ j, e j = (x j).atObservation (y j)) :
    banks P d fit F q hc K hz φ S last slot wind shift order e =
    banks P d fit F q hc K hz φ S last slot wind shift order x := by
  rw [show e = fun j => (x j).atObservation (y j) from funext he]
  exact banks_atObservation P d fit F q hc K hz φ S last slot wind shift order x y same

end ResetEntry
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
