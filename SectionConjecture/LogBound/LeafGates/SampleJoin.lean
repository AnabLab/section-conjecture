import SectionConjecture.LogBound.LeafColumns.Array
import SectionConjecture.LogBound.BoundaryCosts.SampledLeaves
set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

open SeedEstimates

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} (v : Paired a I w η J ε e)
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

open PriceBounds FinitePanels BoundaryCosts.Physical LeafPlacement
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks

variable {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) {W : Rope Unit Unit} (h : layout v.moving.prep.meal = W)
    (z : UnitAddTorus (Fin n))

local notation "mark" => SamplingData.sample (Paired.sampling v he inner) cal r b hb φ
local notation "info" => Paired.sampling v he inner

open LeafColumns

def sampleJoinGoal {R : Type} (x : R → Hall (mark).v.F.C (mark).v.X)
    (D : (v.seed he inner).Disk b)
    (q : Factors ((mark).chart D)) {Y : (mark).v.ι → Type} [fi : ∀ i, Fintype (Y i)]
    [de : ∀ i, DecidableEq (Y i)] (rel : ∀ i, ((mark).v.X ◇ q.t.reg) i ≃ Y i) : Prop :=
  let src : Slot W ⊕ R → LeafColumns.Source (mark).v.F (mark).v.X := Sum.elim
    (fun l => LeafColumns.moving (c := a.c) (L := v.moving.K) (g := v.moving.gates)
      (rates v he inner b.n) (v.moving.mesh.modulus (retained a) v.move.field)
      (atSlot v.moving.prep.meal h l)) (fun j => LeafColumns.Source.fixed (x j))
  let θ := fun u : Circle => angles (mark).u (mark).j (z, u)
  let units : Slot W ⊕ R → ∀ i, Air Bool v.moving.K (Y i) :=
    Sum.elim (store (info) cal hb φ h q.t rel) (fun _ _ => 1)
  q.x = LeafColumns.array (c := (mark).chart D) src θ z (left W R) q.t →
    ∃ S : @Factors.SampledLeaves _ _ _ _ _ q z _ (left W R) Bool v.moving.K _ _ Y fi de
        units (port (info) cal hb φ z),
      letI : ∀ i : ((mark).chart D).ι, Fintype (Y i) := fi
      letI : ∀ i : ((mark).chart D).ι, DecidableEq (Y i) := de
      S.rel = rel ∧ (∀ l, S.x l = (src l).x ⊠ hallO (mark).v.F.C q.t.reg) ∧
        (∀ l u, S.gate l u = LeafColumns.column (src l).tracks q.t (fun _ => θ u)) ∧
        S.f = LeafColumns.phase (c := (mark).chart D) src θ q.t

omit [OriginalSpaceLaws] [Arena.Facts] in
/-- Reindexing a square matrix along an equivalence and then restricting it along the same
equivalence gives the matrix back. -/
private theorem submatrix_reindex_self {A B α : Type*} (e : A ≃ B) (M : Matrix A A α) :
    (Matrix.reindex e e M).submatrix e e = M := by
  ext i j
  simp

/-- **The sampled leaves of one marking** (trwindow 209–221, trmean 37–109,
Proof-TemplateProducts §§2, 6). On the tray of `q`, every leaf of the left tree carries its
unpadded source padded by origins and the constant-phase column gate at the marked angle; the
column and belt gates, continuity and placement are those of `LeafColumns.samples`. The point
letters are evaluated from the stored moving units (`stored`), the fixed letters from the
identity unit (`Reads.one`). -/
theorem sample_join {R : Type} (x : R → Hall (mark).v.F.C (mark).v.X)
    (D : (v.seed he inner).Disk b)
    (q : Factors ((mark).chart D)) {Y : (mark).v.ι → Type} [fi : ∀ i, Fintype (Y i)]
    [de : ∀ i, DecidableEq (Y i)] (rel : ∀ i, ((mark).v.X ◇ q.t.reg) i ≃ Y i) :
    sampleJoinGoal v he inner cal hb φ h z x D q rel := by
  unfold sampleJoinGoal
  intro src θ units hx
  have hθ : Continuous θ :=
    (continuous_angles (mark).u (mark).j φ.shift).comp (continuous_const.prodMk continuous_id)
  have hr := rates v he inner b.n
  let _ : ∀ i : ((mark).chart D).ι, Fintype (Y i) := fi
  let _ : ∀ i : ((mark).chart D).ι, DecidableEq (Y i) := de
  refine ⟨{
    rel := rel
    x := fun l => (src l).x ⊠ hallO (mark).v.F.C q.t.reg
    gate := fun l u => LeafColumns.column (src l).tracks q.t (fun _ => θ u)
    absolute := ?_
    eval := ?_
    u := fun l j => LeafColumns.column (src l).tracks q.t
      (fun i => θ (((mark).chart D).α z * ((mark).chart D).τ i * Window.sample (j i)))
    hu := fun _ _ _ => rfl
    v := fun l => ((src l).tracks.tensor (LeafColumns.Tracks.identity _ q.t.reg)).belt
      ((mark).chart D).w.all
      (fun i j => θ (((mark).chart D).α z * ((mark).chart D).τ i * Window.sample j))
    hv := fun _ _ => rfl
    hx := hx
    continuous := fun l =>
      LeafColumns.continuous (src l).tracks q.t (src l).x (src l).fluid hθ
    placed := fun l =>
      LeafColumns.placed (src l).tracks q.t (src l).x (src l).fluid hθ ((mark).chart D).w.all
        (fun i j => ((mark).chart D).α z * ((mark).chart D).τ i * Window.sample j) },
    rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩
  · rintro (l | j)
    · filter_upwards [stored (info) cal hb φ h z hr q.t rel l] with i hi u
      exact ⟨(hi u).abs, (hi u).abs_inv⟩
    · exact Filter.Eventually.of_forall fun _ _ => ⟨Reads.one.abs, Reads.one.abs_inv⟩
  · rintro (l | j)
    · filter_upwards [stored (info) cal hb φ h z hr q.t rel l] with i hi u
      exact ((congrArg (fun A => A.submatrix (rel i) (rel i)) (hi u).mat).trans
        (submatrix_reindex_self (rel i) _)).symm
    · refine Filter.Eventually.of_forall fun (i : (mark).v.ι) u => ?_
      have h₁ : (port (info) cal hb φ z u).evalM (units (.inr j) i).val = 1 := Reads.one.mat
      have h₂ : ((port (info) cal hb φ z u).evalM (units (.inr j) i).val).submatrix (rel i)
          (rel i) = 1 := by
        rw [h₁, Matrix.submatrix_one_equiv]
      exact Matrix.one_kronecker_one.trans h₂.symm

end
end SectionConjecture.LogBound.LeafGates
