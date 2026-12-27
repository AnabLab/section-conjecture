import SectionConjecture.LogBound.LeafGates.MovingLeaves
import SectionConjecture.LogBound.LeafLinks.Calibrated
import SectionConjecture.LogBound.PriceChange.Both

/-!
# Actual columns of the complex moving slices

Trmean 53–58, trwindow 209–221 and trcal 114–189. Read the same
unpadded complex unit before any choice of tray or angle. Keep its
input in the original hall even when using the supported price
system for the digit estimates.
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
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

section Reading

variable (b : (fest I (melodies k η)).Cast) {W : Rope Unit Unit}
    (h : LeafPlacement.layout v.moving.prep.meal = W)

/-- Unpadded moving source of the slice at the selected replica. -/
abbrev calibratedSource (l : Slot W) :=
  LeafColumns.moving (c := a.c) (L := ℂ) (g := v.move.gates)
    (v.rates b.n) v.gateModulus
    (atSlot v.moving.prep.meal h l)

/-- Collect the complex tags before adding the identity on the tray
or the padding for the Fourier array. -/
abbrev calibratedUnit (l : Slot W) (i : ℕ) :=
  LeafGates.collect ((fest I (melodies k η)).K b.n) i (fun j => v.move.gates b.n j i)
    (atSlot v.moving.prep.meal h l)

omit [Arena.Facts] in
/-- Both readings required by `all_readings`, at every phase on the
same selected pages of the actual thermal sample. -/
theorem calibrated_reads (l : Slot W) :
    ∀ᶠ i in a.c.pod.W.U, ∀ t : Spin,
      LeafGates.Reads (v.moving.ℓ.port (RingHom.id ℂ) t) (calibratedUnit v b h l i)
        (((calibratedSource v b h l).f fun _ => t).mat i)
        (((calibratedSource v b h l).f fun _ => t).back i) :=
  LeafGates.collect_reads (v.rates b.n) (atSlot v.moving.prep.meal h l)

end Reading

section Physical

variable {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) {W : Rope Unit Unit} (h : layout v.moving.prep.meal = W)
    (z : UnitAddTorus (Fin n))

local notation "mark" => SamplingData.sample (ArchSlice.Paired.sampling v he inner) cal r b hb φ

/-- At every angle the moving tree equals the boundary function of
the chart. Use the actual sampled array as the finite operand. The
comparison also fixes the phase function for every reference. -/
theorem physical {R : Type} (x : R → Hall (mark).v.F.C (mark).v.X)
    (D : (v.seed he inner).Disk b) (q : Factors ((mark).chart D)) :
    let src : Slot W ⊕ R → LeafColumns.Source (mark).v.F (mark).v.X := Sum.elim
      (calibratedSource v b h) (fun j => LeafColumns.Source.fixed (x j))
    let θ := fun u : Circle => angles (mark).u (mark).j (z, u)
    let f := LeafColumns.phase (c := (mark).chart D) src θ q.t
    q.x = LeafColumns.array (c := (mark).chart D) src θ z (LeafPlacement.left W R) q.t →
      Nonempty (q.TreeSamples z (LeafPlacement.left W R) f) ∧
      (∀ u, (LeafPlacement.left W R).value (fun l => f l u) = ((mark).chart D).f z u) ∧
      (mark).v.s.bends q.t q.x = ((mark).chart D).A z := by
  intro src θ f hx
  have hs : Continuous θ :=
    (continuous_angles φ.u φ.j φ.shift).comp (continuous_const.prodMk continuous_id)
  let S := LeafColumns.samples (c := (mark).chart D) src θ z (LeafPlacement.left W R) q hs hx
  have hm (l : Slot W) (u : Circle) : f (.inl l) u = LeafPlacement.ideal (mark) h z l u := by
    unfold f LeafColumns.phase
    rw [LeafColumns.column_place]
    rfl
  have ht (u : Circle) :
      (LeafPlacement.left W R).value (fun l => f l u) = ((mark).chart D).f z u := by
    rw [LeafPlacement.left, PlacementMean.blocks]
    exact (congrArg (LeafPlacement.tree W).value (funext fun l => hm l u)).trans
      (LeafPlacement.target (mark) h z u)
  exact ⟨⟨S⟩, ht, q.bends_eq_of_array z (S.exact_array ht)⟩

/-- The moving tree alone, before pairing its leaves with the scalar
tree. This is the array used by `PriceChange.paired_control`. -/
theorem moving_tree (D : (v.seed he inner).Disk b) (q : Factors ((mark).chart D)) :
    let src := calibratedSource v b h
    let θ := fun u : Circle => angles (mark).u (mark).j (z, u)
    let f := LeafColumns.phase (c := (mark).chart D) src θ q.t
    q.x = LeafColumns.array (c := (mark).chart D) src θ z (LeafPlacement.tree W) q.t →
      Nonempty (q.TreeSamples z (LeafPlacement.tree W) f) ∧
      (∀ u, (LeafPlacement.tree W).value (fun l => f l u) = ((mark).chart D).f z u) ∧
      (mark).v.s.bends q.t q.x = ((mark).chart D).A z := by
  intro src θ f hx
  have hs : Continuous θ :=
    (continuous_angles φ.u φ.j φ.shift).comp (continuous_const.prodMk continuous_id)
  let S := LeafColumns.samples (c := (mark).chart D) src θ z (LeafPlacement.tree W) q hs hx
  have hm (l : Slot W) (u : Circle) : f l u = LeafPlacement.ideal (mark) h z l u := by
    unfold f LeafColumns.phase
    rw [LeafColumns.column_place]
    rfl
  have ht (u : Circle) :
      (LeafPlacement.tree W).value (fun l => f l u) = ((mark).chart D).f z u :=
    (congrArg (LeafPlacement.tree W).value (funext fun l => hm l u)).trans
      (LeafPlacement.target (mark) h z u)
  exact ⟨⟨S⟩, ht, q.bends_eq_of_array z (S.exact_array ht)⟩

end Physical

open LeafLinks (exists_archLeaves fourier sample_warm moving_display exists_reference
  padMoving padMoving_raw paddedPump)
open LeafTemplates ArchProducts PassiveWindows Schanuel.Window

variable {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) {m : Menu} (h : v.moving.prep.meal.menu = m)
    (D : (v.seed he inner).Disk b)
    {R : Type} {t C ζ : ℝ} {u : R → List ℝ}
    (hf : Fits (Sum.elim (sites k m) u) t)
    (E : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)

local notation "mark" => SamplingData.sample (ArchSlice.Paired.sampling v he inner) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "plan" => padMoving (design hf E q hc K hz)
local notation "occ" => Slot (LeafPlacement.layout m)
local notation "hw" => same v.moving.prep.meal h
local notation "src₀" => calibratedSource v b hw
local notation "unit₀" => calibratedUnit v b hw
local notation "P₀" => Board.P (Sampling.board (Seeds.Realized.v (mark)))

include D in
/-- Choose the reference points in the same hall as the moving leaves.
Together they give the digit charts required by `all_links`, for the
actual sources of `physical`. -/
theorem sampled_inputs (G : GHZ.System (mark).v.F.W) (hs : a.c.pod.b.step = a.c.pod.b.eps)
    (DR : ∀ l, Fin (u l).length → ThermalReg (mark).v.F.W.thermalScale)
    (hR : ∀ l j, (DR l j).Warm)
    (πR : ∀ l i, (mark).v.X.post i ≃ ∀ j, DR l j i) :
    ∃ x : R → Hall (mark).v.F.C (mark).v.X,
      let src : occ ⊕ R → LeafColumns.Source (mark).v.F (mark).v.X := Sum.elim
        src₀ (fun j => LeafColumns.Source.fixed (x j))
      ∀ l, ∃ (A : Fin ((plan).g l) → ThermalReg (mark).v.F.W.thermalScale)
        (_cf : ∀ j i, GHZ.Config (A j i)) (π : ∀ i, (mark).v.X.post i ≃ ∀ j, A j i),
        (∀ j, (A j).Warm) ∧
          (src l).x.toCell =
            run (MatrixIso.perm (X := row A) (Y := (mark).v.X.post) fun i => (π i).symm)
              (templates G A fun j => ((plan).θ l j : ℝ) * t) := by
  choose x hx using fun l => exists_reference (X := (mark).v.X) laws.out G hs
    (DR l) (hR l) (πR l) (fun j => ((plan).θ (.inr l) j : ℝ) * t)
    (fun j => mul_nonneg ((plan).θ (.inr l) j).2.1 hf.1.le)
  refine ⟨x, ?_⟩
  intro src
  rintro (l | l)
  · exact LeafLinks.moving (ArchSlice.Paired.sampling v he inner) cal hb φ h D
      hf E q hc K hz G hs l
  · exact ⟨DR l, fun j i => Classical.choice ((hR l j).dyadic.nonempty_config i),
      πR l, hR l, hx l⟩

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
        let b₀ := fun i => v.moving.ℓ.port (RingHom.id ℂ) (phase ((chart₀).angles z i))
        let U₀ := fun l => fourier chart₀ (src l) phase z
        ∃ (A : ∀ l, Fin ((plan).g l) → ThermalReg (chart₀).F.W.thermalScale)
          (cf : ∀ l j i, GHZ.Config (A l j i)) (π : ∀ l i, (chart₀).X.post i ≃ ∀ j, A l j i),
          (∀ l j, (A l j).Warm) ∧
            Nonempty (ArchLeaves S q (plan).θ G (chart₀).X.post t A cf π B entry
              (fun i l r => (rel i).permCongr (templatesPorts π cf q (l, some r) i))
              id b₀ rel (templatesGate U₀ (fun l => shearGate (π l) (cf l)) q)) := by
  obtain ⟨x, hpre⟩ := sampled_inputs v he inner cal hb φ h D hf E q hc K hz G hs DR hR πR
  refine ⟨x, ?_⟩
  intro src z p Jv F _ _ Y _ _ units port S B _ _ rel Q phase hg hx hd
  exact exists_archLeaves S (plan).θ G t φ.u φ.j v.moving.ℓ (RingHom.id ℂ) src₀ x unit₀
    B rel fixed (calibrated_reads v b hw) hg hx hd hpre

open PeriodBounds.ExactCosts Arith

variable {R₀ : Roof qbar Set.univ} (d : ThermalSamples.Companion R₀ a)

local notation "send" => PriceChange.cell (W := a.c.pod.W) (p' := d.price) d.agree

include D in
/-- Digit witnesses for the actual sampled leaves, with the original
hall and the supported system in the same assertion. -/
theorem supported_inputs (G : GHZ.System d.sample.c.pod.W)
    (DR : ∀ l, Fin (u l).length → ThermalReg (mark).v.F.W.thermalScale)
    (hR : ∀ l j, (DR l j).Warm)
    (πR : ∀ l i, (mark).v.X.post i ≃ ∀ j, DR l j i) :
    ∃ x : R → Hall (mark).v.F.C (mark).v.X,
      let src : occ ⊕ R → LeafColumns.Source (mark).v.F (mark).v.X := Sum.elim
        src₀ (fun j => LeafColumns.Source.fixed (x j))
      ∀ l, ∃ (A : Fin ((plan).g l) → ThermalReg (mark).v.F.W.thermalScale)
        (_cf : ∀ j i, GHZ.Config (A j i)) (π : ∀ i, (mark).v.X.post i ≃ ∀ j, A j i),
        (∀ j, (A j).Warm) ∧
          send (src l).x.toCell =
            run (MatrixIso.perm (X := row A) (Y := (mark).v.X.post) fun i => (π i).symm)
              (templates G A fun j => ((plan).θ l j : ℝ) * t) := by
  choose x hx using fun l => PriceChange.reference_register (X := (mark).v.X) laws.out G
    d.step d.agree
    (DR l) (hR l) (πR l) (fun j => ((plan).θ (.inr l) j : ℝ) * t)
    (fun j => mul_nonneg ((plan).θ (.inr l) j).2.1 hf.1.le)
  refine ⟨x, ?_⟩
  intro src
  rintro (l | l)
  · have warm := sample_warm (ArchSlice.Paired.sampling v he inner) cal r b hb φ D
    obtain ⟨A, cf, π, hA, hπ⟩ := PriceChange.moving_register (X := (mark).v.X) laws.out
      d.laws.out G d.step d.agree warm
      (show ∀ t ∈ sites k m l, 0 ≤ t from widths_nonneg (by linarith [a.c.large]) _)
      (moving_display (a := a) (I := I) (s := v.seed he inner) (b := b) h l)
    refine ⟨A, cf, π, hA, ?_⟩
    rw [← funext (padMoving_raw hf E q hc K hz l)] at hπ
    exact hπ
  · exact ⟨DR l, fun j i => Classical.choice ((hR l j).dyadic.nonempty_config i),
      πR l, hR l, hx l⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Paired
