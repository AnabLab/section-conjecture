import SectionConjecture.LogBound.LeafLinks.Inputs
import SectionConjecture.LogBound.LeafLinks.Window

/-!
# The calibrated moving gates on the physical board

Trmean 53–58, trwindow 209–221 and trcal 114–189. Use one unpadded
unit for the entire moving leaf at a given page. Its two readings
come from the mesh of the issued preparation at the specified cast.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance calibratedSky : InterpolationSystem := recovery.sky

open SeedEstimates PriceBounds FinitePanels BoundaryCosts.Physical LeafPlacement
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [laws : Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} (v : Paired a I w η J ε e)
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

section Reading

variable (b : (fest I (melodies k η)).Cast) {W : Rope Unit Unit}
    (h : LeafPlacement.layout v.moving.prep.meal = W)

/-- The unpadded source used by `LeafColumns.physical`. -/
abbrev calibratedSource (l : Slot W) :=
  LeafColumns.moving (c := a.c) (L := v.moving.K) (g := v.moving.gates)
    (LeafGates.rates v he inner b.n) (v.moving.mesh.modulus (retained a) v.move.field)
    (atSlot v.moving.prep.meal h l)

/-- Collect the tags in the original coefficient field before adding the
identity on the tray or the padding for the Fourier array. -/
abbrev calibratedUnit (l : Slot W) (i : ℕ) :=
  LeafGates.collect ((fest I (melodies k η)).K b.n) i (fun j => v.moving.gates b.n j i)
    (atSlot v.moving.prep.meal h l)

/-- Both readings required by `all_readings`, at every phase on the
same selected pages of the actual thermal sample. -/
theorem calibrated_reads (l : Slot W) :
    ∀ᶠ i in a.c.pod.W.U, ∀ t : Spin,
      LeafGates.Reads (v.moving.ℓ.port v.moving.place t) (calibratedUnit v b h l i)
        (((calibratedSource v he inner b h l).f fun _ => t).mat i)
        (((calibratedSource v he inner b h l).f fun _ => t).back i) :=
  LeafGates.collect_reads (LeafGates.rates v he inner b.n) (atSlot v.moving.prep.meal h l)

end Reading

open LeafTemplates ArchProducts PassiveWindows Schanuel.Window

variable {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) {m : Menu} (h : v.moving.prep.meal.menu = m)
    (D : (v.seed he inner).Disk b)
    {R : Type} {t C ζ : ℝ} {u : R → List ℝ}
    (hf : Fits (Sum.elim (sites k m) u) t)
    (E : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)

local notation "mark" => SamplingData.sample (Paired.sampling v he inner) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "plan" => padMoving (design hf E q hc K hz)
local notation "occ" => Slot (LeafPlacement.layout m)
local notation "hw" => same v.moving.prep.meal h
local notation "src₀" => calibratedSource v he inner b hw
local notation "unit₀" => calibratedUnit v b hw
local notation "P₀" => Board.P (Sampling.board (Seeds.Realized.v (mark)))

set_option maxHeartbeats 400000 in
/-- Choose the reference inputs before the private angle and the tray.
Every sampled tree on these columns then gives the full archimedean
readings, with the collected moving units on the raw rows. -/
theorem calibrated_archLeaves
    (fixed : ∀ x y, φ.u.shift x φ.j = φ.u.shift y φ.j)
    (G : GHZ.System (mark).v.F.W) (hs : a.c.pod.b.step = a.c.pod.b.eps)
    (DR : ∀ l, Fin (u l).length → ThermalReg (mark).v.F.W.thermalScale)
    (hR : ∀ l j, (DR l j).Warm)
    (πR : ∀ l i, (mark).v.X.post i ≃ ∀ j, DR l j i) :
    ∃ x : R → Hall (mark).v.F.C (mark).v.X,
      let src : occ ⊕ R → LeafColumns.Source (mark).v.F (mark).v.X :=
        Sum.elim src₀ (fun j => LeafColumns.Source.fixed (x j))
      ∀ (z : UnitAddTorus (Fin n)) {p : Factors chart₀} {Jv F : Type} [Field F] [Fintype Jv]
        {Y : (chart₀).ι → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
        {units : (occ ⊕ R) → ∀ i, Air Jv F (Y i)} {port : Circle → Port Jv F .arch}
        (S : Factors.SampledLeaves p z (LeafPlacement.left (LeafPlacement.layout m) R) Y units port)
        (B : (chart₀).ι → Type) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
        (rel : ∀ i, (beltP P₀ (chart₀).w.m ◇ ((chart₀).X.post ◇ ampR (chart₀).X.post q)) i ≃ B i)
        {Q : ThermalReg (chart₀).F.W.thermalScale},
        let phase := fun u : Circle => BoundaryCosts.angles φ.u φ.j (z, u)
        (∀ l u, S.gate l u = LeafColumns.column (src l).tracks p.t (fun _ => phase u)) →
        (∀ l, S.x l = (src l).x ⊠ hallO (chart₀).F.C p.t.reg) →
        p.t.reg.post = ampR (chart₀).X.post q ◇ Q →
        let entry := fun i l => paddedPump (P₀ * (chart₀).w.m i) (Equiv.refl ((chart₀).X i))
          true false (rel i) (unit₀ l i)
        let b₀ := fun i => v.moving.ℓ.port v.moving.place (phase ((chart₀).angles z i))
        let U₀ := fun l => fourier chart₀ (src l) phase z
        ∃ (A : ∀ l, Fin ((plan).g l) → ThermalReg (chart₀).F.W.thermalScale)
          (cf : ∀ l j i, GHZ.Config (A l j i)) (π : ∀ l i, (chart₀).X.post i ≃ ∀ j, A l j i),
          (∀ l j, (A l j).Warm) ∧
            Nonempty (ArchLeaves S q (plan).θ G (chart₀).X.post t A cf π B entry
              (fun i l r => (rel i).permCongr (templatesPorts π cf q (l, some r) i))
              id b₀ rel (templatesGate U₀ (fun l => shearGate (π l) (cf l)) q)) := by
  obtain ⟨x, hpre⟩ := inputs v he inner cal hb φ h D hf E q hc K hz G hs DR hR πR
  refine ⟨x, ?_⟩
  intro src z p Jv F _ _ Y _ _ units port S B _ _ rel Q phase hg hx hd
  exact exists_archLeaves S (plan).θ G t φ.u φ.j v.moving.ℓ v.moving.place src₀ x unit₀
    B rel fixed (calibrated_reads v he inner b hw) hg hx hd hpre

end
end SectionConjecture.LogBound.LeafLinks
