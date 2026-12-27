import SectionConjecture.LogBound.BoundaryCosts.PairedSlices
import SectionConjecture.LogBound.PriceChange.PhysicalPump

/-!
# Full algebraic leaves at the rotating slice ports

Trcal 60–63, trwindow 209–221 and trmean 53–76. Rename the full
wire units into a shared alphabet before collecting the arithmetic
leaf. Keep the passive arguments fixed on this alphabet while moving
the common sample argument. The analytic restriction is used only at
evaluation, including for the inverse matrix.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open FullRows LeafLinks
open scoped Grid Alphabet

local instance slicePumpSky : InterpolationSystem := recovery.sky

namespace LeafGates

variable [Digit] {ι : Type} {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X]
    {d : Pile} (K : ArithmeticPlans ι) (i : ι)
    {J L F E : Type} [Fintype J] [Fintype L] [Field F] [Field E]
    (p : Port J F .arch) (q : Port L E .arch)
    (g : Tags K i P (Puiseux J F)) (h : Tags K i P (Puiseux L E))

/-- Individual tags may be evaluated over different coefficient fields.
Matching both matrices survives every operation of the same leaf. -/
theorem collect_same (x : SeedLeaf P X d)
    (read : ∀ z, ∃ A B, Reads p (g z) A B ∧ Reads q (h z) A B) :
    ∃ A B, Reads p (collect K i g x) A B ∧ Reads q (collect K i h x) A B := by
  induction x with
  | known => exact ⟨1, 1, Reads.one, Reads.one⟩
  | shot z e =>
    obtain ⟨_, _, a, b⟩ := read z
    rw [collect, collect]
    exact ⟨_, _, a.relabel _, b.relabel _⟩
  | tensor x y hx hy =>
    obtain ⟨_, _, a, b⟩ := hx
    obtain ⟨_, _, c, d⟩ := hy
    rw [collect, collect]
    exact ⟨_, _, (a.tensor c).relabel _, (b.tensor d).relabel _⟩
  | perm e x hx =>
    obtain ⟨_, _, a, b⟩ := hx
    rw [collect, collect]
    exact ⟨_, _, a.relabel _, b.relabel _⟩

end LeafGates

namespace SeedEstimates.ArchSlice

open LeafGates

variable {J : Type} [Fintype J]

namespace Wire

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (w : Wire L ℓ σ)
    (f : J → ℂ) (e : w.A ↪ J) (θ : Spin)

/-- Compare the shot of the full wire and the shot of its two-variable slice. -/
theorem renamed_reads (g : w.Slice) (wet : w.Wet) (p : Port J qbar .arch)
    (hp : p.σ = σ) (he : p.z ∘ e = w.palette θ) (l : ℕ → ℕ) (i D : ℕ) :
    ∃ A B, Reads p (renameGate e (w.full l i D)) A B ∧
      Reads (ℓ.port (RingHom.id ℂ) θ) (g.g l i D) A B := by
  have ha : AbsoluteGate p.σ (p.z ∘ e) (w.full l i D) := by
    rw [hp, he]
    exact AbsoluteGate.moving (M := w.M) (w.ρ l i) D (w.C * D) (w.shear l i) (wet θ)
  have hb := ha.rename e
  have hs := g.ok θ l i D
  refine ⟨w.actual θ l i D, Puiseux.evalM σ (w.palette θ) ((w.full l i D)⁻¹).val,
    ⟨hb.1, hb.2, ?_, ?_⟩, ⟨hs.1.abs, hs.2.abs, g.fwd θ l i D, g.rev θ l i D⟩⟩
  · change Puiseux.evalM p.σ p.z (renameGate e (w.full l i D)).val = _
    simp only [renameGate_val, Puiseux.evalM_rename, hp, he, actual]
  · change Puiseux.evalM p.σ p.z ((renameGate e (w.full l i D))⁻¹).val = _
    rw [renameGate_inv_val, Puiseux.evalM_rename, hp, he]

/-- Change only the sampling argument. -/
def rotated {n : ℕ} (u : Fin n) : Spin :=
  Function.update θ true (θ true * Window.sample u)

omit [Fintype J] in
/-- A base palette identity gives the palette identity on the entire
belt. The cusp phase has order one in this Fourier pump. -/
theorem palette_sample [DecidableEq J] {js : J} (jc : J)
    (he : f ∘ e = w.palette θ) (hj : e (w.axis true) = js)
    {n : ℕ} (u : Fin n) :
    FourierPump.read js jc 1 f u (0 : Fin 1) ∘ e = w.palette (rotated θ u) := by
  funext y
  have hy : f (e y) = w.palette θ y := congrFun he y
  simp only [Function.comp_apply, FourierPump.read, hy]
  by_cases h : y = w.axis true
  · subst y
    rw [ite_eq_left hj, w.active, w.active]
    simp [Puiseux.tint, rotated, mul_assoc]
  · have hj' : e y ≠ js := fun h' => h (e.injective (h'.trans hj.symm))
    rw [ite_eq_right hj']
    by_cases hc : y = w.axis false
    · subst y
      simp [palette, Puiseux.tint, rotated]
    · simp [palette, Puiseux.tint, rotated, h, hc]

end Wire

namespace Paired

variable [OriginalSpaceLaws] {k η T ε t H : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {price : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ price} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {M : ℕ} (v : ArchSlice.Paired a ι I w η T ε t H M)
    (ψ : ∀ z, (v.moving.r z).A ↪ J) (n i : ℕ)
    {X : Type} [PeriodBounds.Alphabet X] {d : Pile}
    (x : SeedLeaf (v.moving.p.inputsOf ι) X d)

local notation "K₀" => counter k (melodies k η) n

/-- The arithmetic unit in the common variables. Every shot uses
the actual labels and jet order of the moving gate on this page. -/
def fullUnit :=
  collect K₀ i (P := v.moving.p.inputsOf ι)
    (fun z => renameGate (ψ z)
      ((v.moving.r z).full (TensorBand.span n) i (TensorBand.tone k η n i))) x

local notation "slice₀" => collect K₀ i (P := v.moving.p.inputsOf ι)
  (fun z => v.move.gates n z i) x

/-- The whole leaf agrees before rotation at any compatible phase. -/
theorem fullUnit_reads (p : Port J qbar .arch) (θ : Spin)
    (hp : p.σ = v.moving.σ) (he : ∀ z, p.z ∘ ψ z = (v.moving.r z).palette θ) :
    ∃ A B, LeafGates.Reads p (v.fullUnit ψ n i x) A B ∧
      LeafGates.Reads (v.moving.ℓ.port (RingHom.id ℂ) θ) (slice₀) A B := by
  unfold fullUnit
  apply collect_same
  intro z
  exact (v.moving.r z).renamed_reads (ψ z) θ (v.moving.slices v.move.price v.move.restrict z)
    ((v.moving.r z).wet_of_room (v.move.price.room z)) p hp (he z)
    (TensorBand.span n) i (TensorBand.tone k η n i)

/-- Absolute convergence and all the equalities in `ReadsBelt.of_samples`.
The hypotheses involve only the unrotated coordinates of the issued wires. -/
theorem fullUnit_samples [DecidableEq J] (p : Port J qbar .arch) (θ : Spin)
    {js : J} (jc : J) (hp : p.σ = v.moving.σ)
    (he : ∀ z, p.z ∘ ψ z = (v.moving.r z).palette θ)
    (hj : ∀ z, ψ z ((v.moving.r z).axis true) = js) (N : ℕ) :
    AbsoluteGate p.σ p.z (v.fullUnit ψ n i x) ∧
      ∀ u : Fin N, (samplePort N js jc p u).evalM (v.fullUnit ψ n i x).val =
        (samplePort N true false (v.moving.ℓ.port (RingHom.id ℂ) θ) u).evalM (slice₀).val := by
  obtain ⟨_, _, hr, _⟩ := v.fullUnit_reads ψ n i x p θ hp he
  refine ⟨⟨hr.abs, hr.abs_inv⟩, fun u => ?_⟩
  have hu : samplePort N true false (v.moving.ℓ.port (RingHom.id ℂ) θ) u =
      v.moving.ℓ.port (RingHom.id ℂ) (Wire.rotated θ u) := by
    apply samplePort_tinted <;> simp [Wire.rotated]
  obtain ⟨_, _, ha, hb⟩ := v.fullUnit_reads ψ n i x (samplePort N js jc p u)
    (Wire.rotated θ u) hp
    (fun z => (v.moving.r z).palette_sample p.z (ψ z) θ jc (he z) (hj z) u)
  rw [hu]
  exact ha.mat.trans hb.mat.symm

end Paired
end SeedEstimates.ArchSlice

end
end SectionConjecture.LogBound
