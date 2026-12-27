import SectionConjecture.LogBound.PriceChange.FixedPanel
import SectionConjecture.LogBound.PassiveWindows.GeometricPost

/-!
# A fixed digit panel with a moving output change

Trcal 153–189, trmark 306–319 and trmean 23–35. Use a single
nominated reference and undo the internal moving change in the
final gate. All active and passive register sizes stay fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance resetRefSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

set_option maxHeartbeats 400000 in
/-- Change coordinates at both outputs, keeping the two inputs, the
compiled digits, and the price of the endpoint comparison. -/
def Panel.change_last {w : Regime} {k : ℝ} {P n : ℕ} [NeZero P]
    {c : ProductDisks.Chart w k P n} {z : UnitAddTorus (Fin n)}
    {R : Type} {m m' : Menu} {t C ζ : ℝ} {u : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') u) t}
    {F : SignalTerms.Tree R} {q : ℕ} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ} {r : ℕ}
    {hs : 0 < signal k r} {ε D endpoint : ℝ}
    (p : Panel c z fit F q hc K hz r hs ε D endpoint)
    (U : p.j.register ⇝ p.j.register) (T' : Bool → p.j.register ⇝ p.j.register)
    (hT : ∀ i, T' i = p.T i ⨟ U) :
    Panel c z fit F q hc K hz r hs ε D endpoint :=
  { p with
    T := T'
    cost := by
      have h : (p.charts.issue hs T' idG).geometric p.f.b =
          (p.charts.issue hs p.T idG).geometric p.f.b :=
        (p.charts.issue hs p.T idG).geometric_post rfl U T' hT p.f.b
      rw [h]
      exact p.cost }

private theorem reset_interpose {ι : Type} {W : Env ι}
    {X Y : ThermalReg W.thermalScale} (M : ThermalReg W.thermalScale)
    (ρ : X ⇝ X) (x : Cell W (X ◇ Y)) :
    interpose M (run (ρ ⨷ idG) x) = run (ρ ⨷ idG) (interpose M x) := by
  unfold interpose
  circuit

private theorem reset_last {R : Type*} [GateSystem R] [Coherent R] {X Y B : R}
    (p : X ⇝ X) (g : Y ⇝ Y) (i : Bool) :
    (if i then idG else (p ⨷ g) ⨷ (idG : B ⇝ B)) =
      (if i then invG (p ⨷ (idG : Y ⇝ Y)) ⨷ idG else (idG ⨷ g) ⨷ idG) ⨟
        ((p ⨷ idG) ⨷ idG) := by
  cases i
  · change (p ⨷ g) ⨷ (idG : B ⇝ B) = ((idG ⨷ g) ⨷ idG) ⨟ ((p ⨷ idG) ⨷ idG)
    rw [par_seq_par, par_seq_par, id_seq, seq_id, id_seq]
  · change (idG : (X ◇ Y) ◇ B ⇝ (X ◇ Y) ◇ B) =
      (invG (p ⨷ (idG : Y ⇝ Y)) ⨷ idG) ⨟ ((p ⨷ idG) ⨷ idG)
    rw [par_seq_par, inv_seq_self, id_seq, par_id_id]

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice SeedEstimates PriceBounds PeriodBounds.ExactCosts Arith
open scoped Grid

attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B₀ : Type} [Fintype B₀] {ι : B₀ → Type} [∀ j, Finite (ι j)]
    {H : ℝ} {M₀ : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M₀)
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3) (φ : Phases n)
    (z : UnitAddTorus (Fin n)) (D : (v.seed he inner).Disk b)
    {m m' : Menu} (hm : v.moving.prep.meal.menu = m) (hm' : v.scalar.prep.meal.menu = m')
    {R : Type} {u : R → List ℝ} {t C ζ : ℝ}
    (fit : Fits (Sum.elim (pairSites k m m') u) t)
    (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    {R₀ : Roof qbar Set.univ} (d : ThermalSamples.Companion R₀ a)
    (hs : 0 < signal k r)

local notation "p₀" => ArchSlice.Paired.sampling v he inner
local notation "mark" => SamplingData.sample (p₀) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "movingJob" => job v.moving.ℓ v.move.gates v.moving.prep v.moving.q J v.moving.t
local notation "scalarJob" => job v.scalar.ℓ v.scalar.gates v.scalar.prep v.scalar.q J v.scalar.t

local notation "move₀" => fun i => before (RecoveryOrders.K (fest I (melodies k η)) b.n) a.c.pod.C
  (atSlot v.moving.prep.meal (same v.moving.prep.meal hm) i)
local notation "scalar₀" => fun i => before (RecoveryOrders.K (fest I (melodies k v.η')) b.n) a.c.pod.C
  (atSlot v.scalar.prep.meal (same v.scalar.prep.meal hm') i)

set_option maxHeartbeats 400000 in
/-- Use the prescribed digits for the nominated mixed reference.
The installation and its reading are still in the internal axes.
The two coincide after the last moving permutation. -/
def fixedResetPanel {ξ V : ℝ} (hξ : 0 < ξ) (a₀ : Installed (chart₀) r ξ V)
    (pick : R) (M : Safe a.c.pod.C.mood)
    (digits : DigitLayout (chart₀).X.toReg M.toReg (chart₀).Y.toReg (pairSites k m m') u)
    (ρ : ∀ i, Equiv.Perm ((chart₀).X i))
    (points : digits.Matches (C := a.c.pod.C) (move₀) (scalar₀) pick
      (run (R := Safe a.c.pod.C.mood) (X := Hall a.c.pod.C)
        (AdmissibleGate.perm (X := (chart₀).X) (Y := (chart₀).X) ρ ⨷
          (idG : (chart₀).Y ⇝ (chart₀).Y)) a₀.ref))
    (ho : (chart₀).c.l.Radius.ok M) (hw : M.post.Warm) (hm₀ : M.post.HasRate 0)
    (g : M.post ◇ (chart₀).Y.post ⇝ M.post ◇ (chart₀).Y.post)
    {N E : ℕ} (hD : ((movingJob) b.n).Form k b.n N) (hE : ((scalarJob) b.n).Form k b.n E)
    (hC : rateConstant k t (N + E) = C) (hK : gateAllowance m + gateAllowance m' ≤ K) :
    Panel (chart₀) z fit (.leaf pick) q hc K hz r hs ξ V (displacement a₀ M g) := by
  let c := chart₀
  let X := c.X.post ◇ M.post ◇ c.Y.post
  let B := ampR X q
  let post := MatrixIso.perm (X := c.X.post) (Y := c.X.post) ρ
  let U₁ : X ⇝ X := post ⨷ idG
  let R₁ : X ⇝ X := invG U₁
  let R₂ : X ◇ B ⇝ X ◇ B := R₁ ⨷ idG
  have send : run R₁ (interpose (W := c.F.W) (X := c.X.post) (Y := c.Y.post)
      M.post (digits.y pick a.c.pod.C).toCell) =
      interpose (W := c.F.W) (X := c.X.post) (Y := c.Y.post) M.post a₀.ref.toCell := by
    have hp : (digits.y pick a.c.pod.C).toCell =
        run (post ⨷ (idG : c.Y.post ⇝ c.Y.post)) a₀.ref.toCell :=
      (congrArg (fun x => x.toCell) points.1).trans
        (Zone.toCell_run (AdmissibleGate.perm (X := c.X) (Y := c.X) ρ ⨷
          (idG : c.Y ⇝ c.Y)) a₀.ref)
    rw [hp]
    have h := reset_interpose (W := c.F.W) (X := c.X.post) (Y := c.Y.post)
      M.post post a₀.ref.toCell
    exact (congrArg (run (X := Cell c.F.W) R₁) h).trans (run_inv (X := Cell c.F.W) U₁ _)
  let p := fixedReferencePanel v he inner cal hb φ z D hm hm' fit q hc K hz d hs hξ a₀
    pick M digits ⟨rfl, points.2⟩ R₁ R₂ rfl send ho hw hm₀ g hD hE hC hK
  let T' : Bool → X ◇ B ⇝ X ◇ B := fun i => if i then idG else (post ⨷ g) ⨷ idG
  exact p.change_last (U₁ ⨷ idG) T' (reset_last (B := B) post g)

end
end SectionConjecture.LogBound.PriceChange
