import SectionConjecture.LogBound.TorusLevels.ResetExtension
import SectionConjecture.LogBound.PriceChange.OrdinaryObservation

/-!
# The bank of an issued extension at the data of a panel

Bridge (b) of #500814, part of #2120. The consumer is the `schedule` hypothesis of
`Framed.scheduled_reset_sources` (FinalTerm): the scheduled reset bank, repriced at its
cutback price, is the actual ordinary bank of the day. In the design the actual bank is
`IssuedEntries.actual`, which is the bank of an issue-time `ResetExtension` (`IssuedEntries.bank`).

The extension is fixed at issue, and the scheduled panel (`scheduledPanel`) is built after the
sample and the cast, so neither is defined from the other. Here the two are compared through
hypotheses. `ResetEntry.banks_heq` is the congruence of `ResetEntry.banks` in all of its data,
the types included. `ResetExtension.bank_heq` says: if the given entries are the observations of
the issued entries with the same units (`HRead.SameUnits`), and the given window, sizes, fit,
tree, constants, embedding, depths, last action, slots, winds, shifts and order are those of the
extension, then the extension's bank is the bank compiled from the given data. With
`entries_on_packet` the given data are those of the panel, and the bank is its repriced reset.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

namespace SeedEstimates.ArchSlice

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance bridgeSky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates
open BoundaryCosts.Physical
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance bridgeRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds
open Groups Puiseux FullRows LeafGates ArchOutput OperandSheets CostedLists PriceRows


open MarkedCatalogue

namespace ResetEntry

set_option maxHeartbeats 400000 in
/-- **Congruence of `ResetEntry.banks`** in all of its data, the types included. Only the
field structure of the coefficient field is compared as data; the other instances are
subsingletons or propositions. -/
theorem banks_heq
    {k J α η : ℝ} {n : ℕ} {M : Reg ℕ} {i : ℕ} {m m' : Menu} {R : Type} {r : R → List ℝ}
    {Y L : Type} [instY : Fintype Y] [instL : Field L] [NumberField L]
    {A : Type} [instA : Fintype A] {P : ℕ} [NeZero P] {d : ℕ → ℕ} [∀ i, NeZero (d i)]
    {t C ζ : ℝ} {fit : Fits (Sum.elim (pairSites k m m') r) t} {F : SignalTerms.Tree R}
    {q : ℕ} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ} {φ : L →+* qbar} {depth : Y → ℕ+}
    {S : Y → ℝ} {last : GrowthBudget L depth} {o : ℕ} {slot : Y ↪ Fin o} {wind : Y → ℕ+}
    {shift : Y → Circle} {N : ℕ} {order : Fin N ≃ A × Fin P}
    {x : A → ResetEntry k J α η n M i m m' r Y L}
    {k' J' α' η' : ℝ} {n' : ℕ} {M' : Reg ℕ} {i' : ℕ} {m₁ m₁' : Menu} {R' : Type}
    {r' : R' → List ℝ} {Y' L' : Type} [instY' : Fintype Y'] [instL' : Field L']
    [NumberField L'] {A' : Type} [instA' : Fintype A'] {P' : ℕ} [NeZero P'] {d' : ℕ → ℕ}
    [∀ i, NeZero (d' i)] {t' C' ζ' : ℝ} {fit' : Fits (Sum.elim (pairSites k' m₁ m₁') r') t'}
    {F' : SignalTerms.Tree R'} {q' : ℕ} {hc' : 0 < C'} {K' : ℝ} {hz' : 0 < ζ'}
    {φ' : L' →+* qbar} {depth' : Y' → ℕ+} {S' : Y' → ℝ} {last' : GrowthBudget L' depth'}
    {o' : ℕ} {slot' : Y' ↪ Fin o'} {wind' : Y' → ℕ+} {shift' : Y' → Circle} {N' : ℕ}
    {order' : Fin N' ≃ A' × Fin P'} {x' : A' → ResetEntry k' J' α' η' n' M' i' m₁ m₁' r' Y' L'}
    (hk : k = k') (hJ : J = J') (hα : α = α') (hη : η = η') (hn : n = n') (hM : M = M')
    (hi : i = i') (hm : m = m₁) (hm' : m' = m₁') (hR : R = R') (hr : HEq r r')
    (hY : Y = Y') (hL : L = L') (hfield : HEq instL instL') (hA : A = A') (hP : P = P')
    (hd : d = d') (ht : t = t') (hC : C = C') (hζ : ζ = ζ') (hfit : HEq fit fit')
    (hF : HEq F F') (hq : q = q') (hK : K = K') (hφ : HEq φ φ') (hdepth : HEq depth depth')
    (hS : HEq S S') (hlast : HEq last last') (ho : o = o') (hslot : HEq slot slot')
    (hwind : HEq wind wind') (hshift : HEq shift shift') (hN : N = N')
    (horder : HEq order order') (hx : HEq x x') :
    HEq (banks P d fit F q hc K hz φ S last slot wind shift order x)
      (banks P' d' fit' F' q' hc' K' hz' φ' S' last' slot' wind' shift' order' x') := by
  subst hk hJ hα hη hn hM hi hm hm' hR hY hL hA hP hd ht hC hζ hq hK ho hN
  obtain rfl := eq_of_heq hr
  obtain rfl := Subsingleton.elim instY instY'
  obtain rfl := Subsingleton.elim instA instA'
  obtain rfl := eq_of_heq hfield
  obtain rfl := eq_of_heq hfit
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hφ
  obtain rfl := eq_of_heq hdepth
  obtain rfl := eq_of_heq hS
  obtain rfl := eq_of_heq hlast
  obtain rfl := eq_of_heq hslot
  obtain rfl := eq_of_heq hwind
  obtain rfl := eq_of_heq hshift
  obtain rfl := eq_of_heq horder
  obtain rfl := eq_of_heq hx
  rfl

end ResetEntry

set_option maxHeartbeats 400000 in
/-- **The bank of an issued extension at given data.** If the given entries `x'` are the
observations `obs` of the issued entries with the same units, and the given data are those of
the extension (window, sizes, fit, tree, constants, embedding, depths of the route, last
action, slots, winds, shifts, order), the extension's bank is the bank compiled from them. -/
theorem ResetExtension.bank_heq {F : OccurrenceFormat} {k J α : ℝ} {A : Type} [Fintype A]
    {B : Type} {index : A ≃ B} {x : B → F.Entry k J α} {route : DayRoute F x}
    {m nRaw W : ℕ} [NeZero W] {sizes : ℕ → ℕ} [∀ z, NeZero (sizes z)]
    {N : ℕ} {order : Fin N ≃ A × Fin W}
    (u : ResetExtension index x route m nRaw W sizes order)
    (obs : ∀ j : A, Σ p : HRead (u.issued j).data.moving, p.moving.Chart F.Y)
    (same : ∀ j : A, HRead.SameUnits (B := (u.issued j).data.B)
      (k := k) (J := J) (α := α) (v := (u.issued j).data.moving) (ι := (u.issued j).data.ι)
      (u.issued j).left F.η (m + 3) nRaw u.φ route.p (obs j) (u.issued j).original)
    {k' J' α' η' : ℝ} {n' : ℕ} {M' : Reg ℕ} {i' : ℕ} {m₁ m₁' : Menu} {R' : Type}
    {r' : R' → List ℝ} {Y' L' : Type} [instY' : Fintype Y'] [instL' : Field L']
    [NumberField L'] {A' : Type} [Fintype A'] {P' : ℕ} [NeZero P'] {d' : ℕ → ℕ}
    [∀ i, NeZero (d' i)] {t' C' ζ' : ℝ} {fit' : Fits (Sum.elim (pairSites k' m₁ m₁') r') t'}
    {F' : SignalTerms.Tree R'} {q' : ℕ} {hc' : 0 < C'} {K' : ℝ} {hz' : 0 < ζ'}
    {φ' : L' →+* qbar} {depth' : Y' → ℕ+} {S' : Y' → ℝ} {last' : GrowthBudget L' depth'}
    {o' : ℕ} {slot' : Y' ↪ Fin o'} {wind' : Y' → ℕ+} {shift' : Y' → Circle} {N' : ℕ}
    {order' : Fin N' ≃ A' × Fin P'} {x' : A' → ResetEntry k' J' α' η' n' M' i' m₁ m₁' r' Y' L'}
    (hk : k = k') (hJ : J = J') (hα : α = α') (hη : F.η = η') (hn : m + 3 = n')
    (hM : u.mode = M') (hi : nRaw = i') (hm : F.m = m₁) (hm' : F.m' = m₁') (hR : F.R = R')
    (hr : HEq F.r r') (hY : F.Y = Y') (hL : F.L = L') (hfield : HEq F.field instL')
    (hA : A = A') (hP : W = P') (hd : sizes = d') (ht : u.t = t') (hC : u.C = C')
    (hζ : u.ζ = ζ') (hfit : HEq u.fit fit') (hF : HEq u.tree F') (hq : u.q = q')
    (hK : u.K = K') (hφ : HEq u.φ φ') (hdepth : HEq route.p depth') (hS : HEq route.S S')
    (hlast : HEq u.last last') (ho : route.o = o') (hslot : HEq route.slot slot')
    (hwind : HEq route.wind wind') (hshift : HEq route.shift shift') (hN : N = N')
    (horder : HEq order order') (hx : HEq (fun j => (u.issued j).atObservation (obs j)) x') :
    HEq u.bank
      (ResetEntry.banks P' d' fit' F' q' hc' K' hz' φ' S' last' slot' wind' shift' order' x') := by
  have h := ResetEntry.banks_atObservation W sizes u.fit u.tree u.q u.hc u.K u.hz u.φ route.S
    u.last route.slot route.wind route.shift order u.issued obs same
  unfold ResetExtension.bank
  rw [← h]
  exact ResetEntry.banks_heq hk hJ hα hη hn hM hi hm hm' hR hr hY hL hfield hA hP hd ht hC hζ
    hfit hF hq hK hφ hdepth hS hlast ho hslot hwind hshift hN horder hx

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
