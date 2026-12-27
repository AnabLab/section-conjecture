import SectionConjecture.LogBound.SeedEstimates.SliceSources
import SectionConjecture.LogBound.LeafTemplates.JointDisplay
import SectionConjecture.LogBound.LeafTemplates.PairDisplay
import SectionConjecture.LogBound.PriceChange.Interpose
import SectionConjecture.LogBound.PriceChange.Joint

/-!
# Both actual menus with the extra Taylor mode

Trwindow 209–221 and trcal 449–478. The moving and scalar slots
are paired in menu order. The unused scalar modes begin at the
origin. Keep the joint reference coupling throughout the change
of thermal prices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Paired

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

open PriceBounds FinitePanels BoundaryCosts.Physical LeafPlacement
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [laws : Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B₀ : Type} [Fintype B₀] {ι : B₀ → Type} [∀ j, Finite (ι j)]
    {H : ℝ} {M₀ : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M₀)
    (b : (fest I (melodies k η)).Cast) {m m' : Menu}
    (h : v.moving.prep.meal.menu = m) (h' : v.scalar.prep.meal.menu = m')

open PeriodBounds.ExactCosts Arith
open LeafTemplates ArchProducts
open PriceChange (pairDesign pairSites)

local notation "X₀" => RecoveryOrders.table (fest I (melodies k η)) b.n
  (v.moving.Y × v.moving.prep.W) v.moving.prep.pile
local notation "Y₀" => RecoveryOrders.table (fest I (melodies k v.η')) b.n
  (v.scalar.Y × v.scalar.prep.W) v.scalar.prep.pile

/-- The unpadded inputs of the issued preparations. The first is
definitionally the input of `calibratedSource`. -/
abbrev movingInput (l : Slot (layout m)) : Hall a.c.pod.C X₀ :=
  (calibratedSource v b (same v.moving.prep.meal h) l).x

/-- The matching input of the scalar preparation. -/
abbrev scalarInput (l : Slot (layout m')) : Hall a.c.pod.C Y₀ :=
  LeafPlacement.before ((fest I (melodies k v.η')).K b.n) a.c.pod.C
    (atSlot v.scalar.prep.meal (same v.scalar.prep.meal h') l)

omit [Arena.Facts] in
/-- The two menus give the exact concatenated list before the
insertion of the unused modes. -/
theorem menu_display (i : Slot (layout m)) (j : Slot (layout m')) :
    Displays (movingInput v b h i ⊠ scalarInput v b h' j) (pairSites k m m' (i, j)) :=
  pair_display (fest I (melodies k η)) (fest I (melodies k v.η'))
    v.moving.prep v.scalar.prep b.n h h' i j

variable {R₀ : Roof qbar Set.univ} (d : ThermalSamples.Companion R₀ a)
    {R : Type} {t C ζ : ℝ} {u : R → List ℝ}
    (hf : Fits (Sum.elim (pairSites k m m') u) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (M : Safe a.c.pod.C.mood)

local notation "send" => PriceChange.cell (W := a.c.pod.W) (p' := d.price) d.agree
local notation "plan" => pairDesign hf F q hc K hz
local notation "joint" => Safe.post X₀ ◇ M.post ◇ Safe.post Y₀
local notation "insert₀" => LeafLinks.interpose (W := a.c.pod.W)
  (X := Safe.post X₀) (Y := Safe.post Y₀) M.post

omit [Arena.Facts] in
/-- The chart for every input of the issued product design, with
the same mode inserted into the physical and the reference states. -/
theorem menu_inputs (G : GHZ.System d.sample.c.pod.W) (hm : M.post.Warm)
    (y : R → Hall a.c.pod.C (X₀ ◇ Y₀)) (hY : ∀ j, Displays (y j) (u j)) :
    ∃ (D : ∀ l, Fin ((plan).g l) → ThermalReg a.c.pod.W.thermalScale)
      (_cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, (joint) i ≃ ∀ j, D l j i),
      (∀ l j, (D l j).Warm) ∧
      ∀ l, send (Sum.elim (fun i => (movingInput v b h i.1).toCell ⊠
          cellO a.c.pod.W M.post ⊠ (scalarInput v b h' i.2).toCell)
        (fun j => (insert₀) (y j).toCell) l) =
        run (MatrixIso.perm (X := row (D l)) (Y := joint) fun i => (π l i).symm)
          (templates G (D l) fun j => ((plan).θ l j : ℝ) * t) :=
  PriceChange.interposed_columns (X := X₀) (Y := Y₀) laws.out d.laws.out G d.step d.agree
    hf F q hc K hz M
    (LeafLinks.table_warm (c := a.c) I η b.n (v.moving.Y × v.moving.prep.W) v.moving.prep.pile)
    hm
    (LeafLinks.table_warm (c := a.c) I v.η' b.n (v.scalar.Y × v.scalar.prep.W) v.scalar.prep.pile)
    (movingInput v b h) (scalarInput v b h') y (menu_display v b h h') hY

open PassiveWindows

/-- A joint cast provides the reference without separating its two
pages. The ordered list of widths includes both ancillary expressions. -/
abbrev castSites (k₀ : ℝ) (x : SeedExpr (v.moving.Y × v.scalar.Y)) : List ℝ :=
  heat k₀ x.form ++ (heat k₀ v.moving.prep.anc.form ++ heat k₀ v.scalar.prep.anc.form)

omit [Arena.Facts] in
/-- The reference list scales together with the two preparation lists. -/
theorem castSites_scale (x : SeedExpr (v.moving.Y × v.scalar.Y)) :
    castSites v k x = (castSites v 1 x).map (k * ·) :=
  PriceChange.widths_scale k (.known .one
    (.tensor x.form (.tensor v.moving.prep.anc.form v.scalar.prep.anc.form)))

omit [Arena.Facts] in
/-- A common temperature at unit scale for all three lists. -/
theorem cast_temperature [Finite R] (x : R → SeedExpr (v.moving.Y × v.scalar.Y)) (T₀ : ℝ) :
    ∃ T ≥ T₀, Fits (Sum.elim (pairSites 1 m m') (fun j => castSites v 1 (x j))) T :=
  PriceChange.pair_temperature zero_le_one m m' _
    (fun j => joint_nonneg zero_le_one (x j).form v.moving.prep.anc.form
      v.scalar.prep.anc.form) T₀

omit [Arena.Facts] in
/-- With the installed references of `CentreTest.paid`, both displays
come from the issued preparations, with the unused modes at the origin. -/
theorem cast_inputs (G : GHZ.System d.sample.c.pod.W) (hm : M.post.Warm)
    (x : R → SeedExpr (v.moving.Y × v.scalar.Y))
    (y : R → Hall a.c.pod.C (X₀ ◇ Y₀))
    (hy : ∀ j, y j = JointCast.warm (fest I (melodies k η)) (fest I (melodies k v.η'))
      v.moving.prep v.scalar.prep b.n (x j))
    (hu : ∀ j, u j = castSites v k (x j)) :
    ∃ (D : ∀ l, Fin ((plan).g l) → ThermalReg a.c.pod.W.thermalScale)
      (_cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, (joint) i ≃ ∀ j, D l j i),
      (∀ l j, (D l j).Warm) ∧
      ∀ l, send (Sum.elim (fun i => (movingInput v b h i.1).toCell ⊠
          cellO a.c.pod.W M.post ⊠ (scalarInput v b h' i.2).toCell)
        (fun j => (insert₀) (y j).toCell) l) =
        run (MatrixIso.perm (X := row (D l)) (Y := joint) fun i => (π l i).symm)
          (templates G (D l) fun j => ((plan).θ l j : ℝ) * t) :=
  menu_inputs v b h h' d hf F q hc K hz M G hm y fun j => by
    rw [hy j, hu j]
    exact joint_display (fest I (melodies k η)) (fest I (melodies k v.η'))
      v.moving.prep v.scalar.prep b.n (x j)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Paired
