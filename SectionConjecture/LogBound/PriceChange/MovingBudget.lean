import SectionConjecture.LogBound.PriceChange.WirePit

/-!
# The common-field budget of the actual moving wires

Trchoice §23.1 and trwindow 209–221. Fix a finite coefficient test for
the vertices before selecting a page or any label actions. Over a field
also containing the coefficients of the substituted series, each wire
keeps its prescribed zero slopes outside the cusp. Only the cusp pole
allowance depends on the number of modes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open FullRows LeafPlacement MovingGates
open scoped Grid Alphabet Classical

local instance movingBudgetSky : InterpolationSystem := recovery.sky

variable {F : Type} [Field F] [NumberField F]

namespace Wire

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)

/-- A finite field test for the markings of this route. -/
def routeTest : Finset qbar := (Route.field_test p.M p.U p.r).choose

/-- Keep a non-cusp slope at zero whenever all embeddings over the
place have zero slope there. -/
def zeroSlots (q : Option Nat.Primes) : Finset p.A :=
  Finset.univ.filter fun j => j ≠ p.s.ι none ∧
    ∀ v : Arith.Emb qbar, v.base = q → p.v.h v j = 0

theorem zeroSlots_spec (v : Arith.Emb qbar) (j : p.A) (hj : j ∈ p.zeroSlots v.base) :
    p.v.h v j = 0 :=
  (Finset.mem_filter.mp hj).2.2 v rfl

theorem cusp_not_mem_zeroSlots (q : Option Nat.Primes) : p.s.ι none ∉ p.zeroSlots q :=
  fun h => (Finset.mem_filter.mp h).2.1 rfl

local notation "price₀" => stored_gate_subst_zero_allLabels p.lit p.fits p.C
  p.zeroSlots p.zeroSlots_spec p.cusp_not_mem_zeroSlots

/-- The same fare is used for all labels, shear permutations and orders. -/
def gateFare : CompositeHeights.Fare := (price₀).choose

variable (φ : F →+* qbar)

/-- The coefficients of the moved inputs are the additional field data. -/
def InputsOver : Prop :=
  ∀ j ∈ p.s.moved, ∀ a, (p.s.U j).coeff a ∈ Set.range φ

def wireWage : CompositeHeights.Wage F :=
  let h := p.gateFare.2.envelope
  mint p.v φ h.choose h.choose_spec.1 h.choose_spec.2.1

theorem wireWage_total : (p.wireWage φ).total ≤ Arith.Emb.mean qbar p.v.s.val :=
  minted_total (nn := p.gateFare.2.envelope.choose_spec.1)
    (sm := p.gateFare.2.envelope.choose_spec.2.1)

def wireBudget (D : ℕ) : GrowthBudget F p.e :=
  paidZero (p.wireWage φ) p.e (p.s.ι none)
    (2 * (30 * p.r.n * ((p.C + 1) * D)) + p.gateFare.1) p.zeroSlots

theorem wireBudget_pole (D : ℕ) :
    (p.wireBudget φ D).m = pin p.e (p.s.ι none)
      (2 * (30 * p.r.n * ((p.C + 1) * D)) + p.gateFare.1) := rfl

theorem wireBudget_zero (D : ℕ) (q : Option Nat.Primes) (τ : F →+* Arith.completedAt q)
    (j : p.A) (hj : j ≠ p.s.ι none)
    (hz : ∀ v : Arith.Emb qbar, v.base = q → p.v.h v j = 0) :
    (p.wireBudget φ D).h q τ j = 0 :=
  ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hz⟩ : j ∈ p.zeroSlots q)

/-- Store the full substituted gate and its inverse on the actual labels. -/
theorem full_stored (cover : ↑p.routeTest ⊆ Set.range φ) (inputs : p.InputsOver φ)
    (l : ℕ → ℕ) (i D : ℕ) :
    Stored φ (p.wireBudget φ D) (p.full l i D) := by
  have hc := (Route.field_test p.M p.U p.r).choose_spec φ cover p.γ
  have h := p.gateFare.2.envelope
  exact (price₀).choose_spec (p.ρ l i) (p.shear l i) D φ hc inputs
    h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2

end Wire

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k J ε : ℝ}

namespace Moving

variable (v : Moving ι k J ε)

/-- One finite marking test for the full family. -/
def routeTest : Finset qbar := Finset.univ.biUnion fun j => (v.r j).routeTest

theorem routeTest_subset (j : B × Fin v.N) : (v.r j).routeTest ⊆ v.routeTest :=
  fun _ h => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩

end Moving

namespace Paired

variable [OriginalSpaceLaws] {η e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {H : ℝ} {M : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M)
    (φ : F →+* qbar) (n i : ℕ)

def wireBudgets (j : B × Fin v.moving.N) : GrowthBudget F (v.moving.r j).e :=
  (v.moving.r j).wireBudget φ (TensorBand.tone k η n i)

/-- Budget for the entire moving preparation over the common alphabet. -/
def movingBudget : GrowthBudget F v.moving.commonOrders :=
  v.moving.commonBudget (v.wireBudgets φ n i) v.moving.prep.pile

theorem movingBudget_pit {r : ℕ} (hn : n = r + 3) :
    ∀ᶠ i in a.c.pod.b.U, VolumeComparison.tick i *
      (5 * (v.movingBudget φ n i).pit v.moving.commonDepths) ≤
      signal k r * (20 * DiagramBounds.size v.moving.prep.pile) :=
  v.moving_pit hn (fun j => (v.moving.r j).gateFare.1) (v.wireBudgets φ n)
    (fun _ j => (v.moving.r j).wireBudget_pole φ _)

variable (cover : ↑v.moving.routeTest ⊆ Set.range φ)
    (inputs : ∀ j, (v.moving.r j).InputsOver φ)

include cover inputs

theorem moving_stored_wire (j : B × Fin v.moving.N) :
    Stored φ (v.wireBudgets φ n i j)
      ((v.moving.r j).full (TensorBand.span n) i (TensorBand.tone k η n i)) :=
  (v.moving.r j).full_stored φ (fun _ hx => cover (v.moving.routeTest_subset j hx))
    (inputs j) _ _ _

/-- The moving storage hypothesis of `pairedUnits_paid` in the same order
as `fullUnit_common`, with the identity coefficient map on the full units. -/
theorem moving_stored {m : Menu} (hm : v.moving.prep.meal.menu = m) :
    ∀ l, Stored φ (v.movingBudget φ n i)
      (upU (RingHom.id qbar) (v.fullUnit v.moving.wireEmbedding n i
        (atSlot v.moving.prep.meal (LeafTemplates.same v.moving.prep.meal hm) l))) :=
  fun l => (v.fullUnit_stored_meal (v.wireBudgets φ n i) n i
    (v.moving_stored_wire φ n i cover inputs) hm l).upU_id

end Paired

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
