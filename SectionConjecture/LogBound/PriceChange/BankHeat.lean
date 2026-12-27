import SectionConjecture.LogBound.PriceChange.Charts
import SectionConjecture.LogBound.PriceChange.SeedColumns
import SectionConjecture.LogBound.PriceChange.Joint
import SectionConjecture.LogBound.OperandSheets.Banks

/-!
# Heating the bank of a physical instruction

Trmean 37–88 and Proof-TemplateProducts §§4–5. The first active
wire, the belt and every padding slot are at zero. The remaining
wire is at the chosen temperature times the original pace. Thus
there are at most two distinct flags at every depth.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open Tensor Schanuel Presentation Circuit Window
open Filter PriceRows CostedLists
open scoped Classical

namespace ArchProducts

/-- A single wire at zero or at the chosen temperature has only those two sites. -/
theorem atom_sites {X : Type} [Fintype X] [Nonempty X] {z t : ℝ}
    (h : z = 0 ∨ z = t) : (Scored.Wire.atom z X).gen.portLayout.sites ⊆ {0, t} := by
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (PortLayout.mem_sites ..).mp hy with hy | hy
  · exact Or.inl hy
  · have he : y = z := Layout.supp_atom z X hy
    exact he.symm ▸ h

/-- A product of wires with the same two allowed sites has no further sites. -/
theorem prod_sites {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {g : Scored.Wire X} {f : Scored.Wire Y} {t : ℝ}
    (hg : g.gen.portLayout.sites ⊆ {0, t}) (hf : f.gen.portLayout.sites ⊆ {0, t}) :
    (g.prod f).gen.portLayout.sites ⊆ {0, t} := by
  intro y hy
  rcases (PortLayout.mem_sites ..).mp hy with rfl | hy
  · exact Finset.mem_insert_self ..
  rcases Layout.supp_prod g.gen.portLayout.net f.gen.portLayout.net hy with ha | hb
  · exact hg ((PortLayout.mem_sites ..).mpr (.inr ha))
  · exact hf ((PortLayout.mem_sites ..).mpr (.inr hb))

variable {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    [Presentation.Sound] [HasCellAction] [HasInterchange]
    (T : GHZ.System W) (hx : X.Warm) (t : ℝ) (n : ℕ) (i : ι)

/-- Every copy except the initial slot is unheated. -/
theorem bank_sites : ((bank T hx t n).wire i).gen.portLayout.sites ⊆ {0, t * W.eps i} := by
  induction n with
  | zero => exact atom_sites (.inr rfl)
  | succ n ih => exact prod_sites ih (atom_sites (.inl rfl))

/-- The doubled input at zero first temperature and the original belt
have no additional flags. Pulling back prices keeps the sites. -/
theorem pull_belt_sites {p' : ∀ j, ThermalPrice.Thermal (W.t j)}
    (he : ∀ᶠ j in W.U, W.price j = p' j) (G : GHZ.System (PriceChange.modify W p'))
    (B : ThermalReg W.thermalScale) :
    (((ScanReading.Product.origin W B).prod
      (PriceChange.pullProduct he (both G hx 0 t n))).bank i).sites ⊆ {0, t * W.eps i} :=
  prod_sites (atom_sites (.inl rfl))
    (prod_sites (atom_sites (.inl (zero_mul _))) (bank_sites G hx t n i))

end ArchProducts

namespace PriceChange.Columns.Charts

open OAI.Analysis.Harmonic CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open LeafPlacement LeafTemplates FinitePanels

local instance bankSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)

/-- The sites of the compiled pair on the actual physical board. -/
theorem code_sites : ((v.code hS).bank i).sites ⊆ {0, t * c.F.W.eps i} :=
  ArchProducts.pull_belt_sites v.warm t q i v.agree v.system (beltP P c.w.m)

/-- Two flags suffice even when the instruction contains many copies.
The signal determines the clipping levels but does not enter this bound. -/
theorem heated {E : Envelope} (hk : 2 ≤ k) (b l : ℕ)
    (hs : c.F.W.eps i ≤ tick b) (hE : 2 ≤ E.F) (ht : t ≤ k * E.F) :
    ((v.code hS).bank i).Heated (units hk b l) E.F := by
  refine ⟨c.F.W.eps i, {0, t}, (abs_of_pos (c.F.W.eps_pos i)).trans_le hs, ?_, ?_, ?_⟩
  · have hc : ({0, t} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    exact (Nat.cast_le.mpr hc).trans (by norm_num; exact hE)
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact abs_zero.le.trans (fit.1.le.trans ht)
    · rw [Finset.mem_singleton.mp hy, abs_of_pos fit.1]
      exact ht
  · simpa only [Finset.image_insert, Finset.image_singleton, zero_mul] using v.code_sites hS i

end PriceChange.Columns.Charts

namespace PriceChange

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open CAT HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open SeedEstimates PriceBounds FinitePanels BoundaryCosts.Physical
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks LeafPlacement LeafTemplates
open PeriodBounds.ExactCosts Arith
open scoped Alphabet Grid

local instance sampleHeatSky : InterpolationSystem := recovery.sky

attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] {k ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w ε}
    {p : SamplingData (a := a) s e} {cal : WindowCalendar w k e}
    {l n : ℕ} {b : (fest I M).Cast} {hb : b.n = l + 3} {φ : Phases n} {D : s.Disk b}
    {f : Factors ((p.sample cal l b hb φ).chart D)} {z : UnitAddTorus (Fin n)}
    {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns f z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    {R₀ : Roof qbar Set.univ} {E : Envelope}

/-- The companion identifies the original pace with the tick on every
day. The two flags already fit in the allowance for the two fills. -/
theorem seed_heated (v : Columns.Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S)
    (d : ThermalSamples.Companion R₀ a)
    (hE : ((pairDesign fit F q hc K hz).pair.letters : ℝ) + 2 ≤ E.F)
    (ht : t ≤ k * E.F) (i : ((p.sample cal l b hb φ).chart D).ι) :
    ((v.code hS).bank i).Heated (units a.c.large i l) E.F :=
  v.heated hS i a.c.large i l (congrFun (d.step.symm.trans a.c.step) i).le
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hE) ht

end PriceChange

end
end SectionConjecture.LogBound
