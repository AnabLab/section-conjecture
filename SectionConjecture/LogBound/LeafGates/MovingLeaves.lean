import SectionConjecture.LogBound.BoundaryCosts.MovingPlant
import SectionConjecture.LogBound.LeafGates.Sample

/-!
# Through-cloud rates for the complex moving leaves

Trcal 114–189 and trwindow 209–221. Use the gates of the same
two-variable slices on the whole sampled array. The passive angles
have already been chosen on the underlying marked wires.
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

open LeafGates

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {H : ℝ} {M : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M)

omit [Arena.Facts] in
/-- Each rate is paid by the room and the price of the original wire. -/
theorem rates (n : ℕ) :
    Rates (counter k (melodies k η) n) a.c.pod v.moving.ℓ (RingHom.id ℂ) (v.move.gates n) := by
  intro j
  let p := v.move.price
  have hr := (v.moving.r j).rates_of_room (retained a) (p.room j) p.large v.move.paid.pos
    p.nonneg (p.pay j)
  exact ⟨_, (signal_at v.moving.r (v.moving.slices p v.move.restrict) (retained a) j
    ((v.moving.r j).wet_of_room (p.room j)) hr).rates n⟩

omit [Arena.Facts] in
/-- One modulus applies before choosing the replica or calendar. -/
theorem gateModulus : GateModulus a.c v.moving.ℓ (RingHom.id ℂ) v.move.gates :=
  v.move.modulus v.move.price.large v.move.paid.pos v.move.price.room

variable
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

open PriceBounds FinitePanels BoundaryCosts.Physical LeafPlacement
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks

variable {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) {W : Rope Unit Unit} (h : layout v.moving.prep.meal = W)
    (z : UnitAddTorus (Fin n))

local notation "mark" => SamplingData.sample (ArchSlice.Paired.sampling v he inner) cal r b hb φ
local notation "info" => ArchSlice.Paired.sampling v he inner

/-- The three moving inputs of `Installed.template_costs` obtained
on one marking. `hg` is the evaluation of the point letters in the
sampled tree. All reference letters are allowed. -/
theorem calibrated {R : Type} (D : (v.seed he inner).Disk b)
    (q : Factors ((mark).chart D)) {Y : (mark).v.ι → Type} [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] (rel : ∀ i, ((mark).v.X ◇ q.t.reg) i ≃ Y i)
    (f : Slot W ⊕ R → Circle → (mark).v.s.P (mark).v.X)
    (samples : q.TreeSamples z (left W R) f)
    (x : Slot W → Hall (mark).v.F.C ((mark).v.X ◇ q.t.reg))
    (g : Slot W → Circle → (mark).v.X ◇ q.t.reg ⇝ (mark).v.X ◇ q.t.reg)
    (hf : ∀ l u, f (.inl l) u = (mark).v.s.place q.t (run (g l u) (x l)))
    (hg : ∀ l, ∀ᶠ i in (mark).v.F.b.U, ∀ u : Circle,
      (g l u).mat i = ((port (info) cal hb φ z u).evalM
        (store (info) cal hb φ h q.t rel l i).val).submatrix (rel i) (rel i))
    (hx : ∀ l, dist ((mark).v.s.place q.t (x l)) (start (mark) h l) ≤ ε / 32 * signal k b.n)
    (hs : 0 < signal k b.n) :
    ∃ f₀ : Slot W ⊕ R → Circle → (mark).v.s.P (mark).v.X,
      Nonempty (q.TreeSamples z (left W R) f) ∧
      (∀ u, (left W R).value (fun l => f₀ l u) = ((mark).chart D).f z u) ∧
      ∀ l u, dist (f l u) (f₀ l u) ≤ ε / 32 * signal k b.n :=
  LeafPlacement.columns (info) cal hb φ h z D q f samples x g hf
    (fun l => agreement (info) cal hb φ h z (v.rates b.n) q.t rel l (g l) (hg l))
    hx he hs

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Paired
