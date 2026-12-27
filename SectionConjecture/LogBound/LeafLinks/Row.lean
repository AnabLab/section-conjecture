import SectionConjecture.LogBound.LeafLinks.Prism
import SectionConjecture.LogBound.LeafLinks.Sampled

/-!
# Evaluation of an actual sampled row

Trwindow.tex 209–221 and trmean.tex 53–58. Follow the chart's own starting
angle and the full belt of samples at each page. For the moving leaf use
the arithmetic reading of the whole leaf at one phase, keeping the cusp
argument fixed through the rotations. The reference leaf is the identity.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Filter OAI.Analysis.MatrixNorm OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice Window
open HodgeBounds.FourierGates SurfaceEnergy.JetCost
open Construction JointPlan Flags VolumeComparison
open ProductDisks BoundaryCosts PassiveWindows ArchProducts
open scoped Classical

local instance : InterpolationSystem := recovery.sky

private theorem gate_row {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    {P N : ℕ} [NeZero P] [NeZero N] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (e : P = N) (g : beltP N m ◇ X ⇝ beltP N m ◇ X)
    (M : ∀ i, Circle → Matrix (X i) (X i) ℂ)
    (h : ∀ i, g.mat i = rowBlockDiagonal fun j : Fin (N * m i) => M i (Window.sample j)) :
    ∀ i, (gate (W := W) (X := X) (m := m) e g).mat i =
      rowBlockDiagonal fun j : Fin (P * m i) => M i (Window.sample j) := by
  subst N
  exact h

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ}
    (c : ProductDisks.Chart w k P d) (x : LeafColumns.Source c.F c.X)
    (θ : Circle → Spin) (z : UnitAddTorus (Fin d))

/-- Each block is the actual motion at the angle of this sample, in
the width used by the arithmetic bank. -/
theorem sampled_mat (i : c.ι) :
    (sampled c x θ z).mat i = rowBlockDiagonal fun j : Fin (P * c.w.m i) =>
      (x.f fun _ => θ (c.angles z i * Window.sample j)).mat i :=
  gate_row (W := c.F.W) (X := c.X.post) (m := c.w.m) (width c)
    (AdmissibleGate.toDoor (active c x θ z))
    (fun i t => (x.f fun _ => θ (c.angles z i * t)).mat i) (fun _ => rfl) i

/-- The reference gate fixes the entire sample register. -/
theorem sampled_fixed (y : Hall c.F.C c.X) :
    sampled c (LeafColumns.Source.fixed y) θ z = idG := by
  apply MatrixIso.ext
  funext i
  rw [sampled_mat]
  exact rowBlockDiagonal_one

variable {K : Type} [Field K] {B : c.ι → Type} [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (B i)] (n : ℕ)
    (rel : ∀ i, (beltP P c.w.m ◇ (c.X.post ◇ ampR c.X.post n)) i ≃ B i)

/-- The identity unit gives the reference case of `ArchLeaves.eval` on
every page, for any numbering of its ports. -/
theorem sampled_fixed_eval {J : Type} [Fintype J] (p : c.ι → Port J K .arch)
    (y : Hall c.F.C c.X) (i : c.ι) :
    (invG assocG ⨟ ((invG (dftGate (fun i => P * c.w.m i) ⨷ idG) ⨟
      sampled c (LeafColumns.Source.fixed y) θ z ⨟
      (dftGate (fun i => P * c.w.m i) ⨷ idG)) ⨷ idG) ⨟ assocG :
      beltP P c.w.m ◇ (c.X.post ◇ ampR c.X.post n) ⇝ _).mat i =
      ((p i).evalM (1 : Air J K (B i)).val).submatrix (rel i) (rel i) := by
  rw [sampled_fixed, id_seq, inv_seq_self, par_id_id, id_seq, inv_seq_self,
    MatrixIso.mat_idG, FullRows.evalM_one_submatrix]

variable {m : ℕ} (v : Roots d m) (j : Fin m) (ℓ : PrescribedBranch K) (σ : K →+* ℂ)
    (U : ∀ i, Air Bool K (c.X i))
    (reads : ∀ᶠ i in c.F.W.U, ∀ t : Spin, LeafGates.Reads (ℓ.port σ t) (U i)
      ((x.f fun _ => t).mat i) ((x.f fun _ => t).back i))
    (fixed : ∀ a b, v.shift a j = v.shift b j)

local notation "phase" => (fun a : Circle => BoundaryCosts.angles v j (z, a))
local notation "base" => (fun i => ℓ.port σ (phase (c.angles z i)))

include fixed reads in
/-- The single-sample readings, evaluated on the full row of rotations.
Only the private shift at the selected marking must be constant. -/
theorem sampled_row :
    ∀ᶠ i in c.F.W.U, (sampled c x phase z).mat i =
      rowBlockDiagonal fun l : Fin (P * c.w.m i) =>
        (samplePort (P * c.w.m i) true false (base i) l).evalM (U i).val := by
  filter_upwards [reads] with i hi
  rw [sampled_mat]
  apply congrArg rowBlockDiagonal
  funext l
  let a := c.angles z i
  have hp : samplePort (P * c.w.m i) true false (base i) l =
      ℓ.port σ (phase (a * Window.sample l)) := by
    apply samplePort_tinted
    · rfl
    · change v.shift (a * Window.sample l) j * _ = v.shift a j * _
      rw [fixed (a * Window.sample l) a]
  rw [hp]
  exact (hi _).mat.symm

include fixed in
/-- The two fields `ArchLeaves.absolute` and `ArchLeaves.eval` for all the
moving and reference leaves in the chart. The hypothesis on the unpadded
moving units is the conclusion of `LeafGates.collect_reads`. -/
theorem all_readings {I R : Type} (s : I → LeafColumns.Source c.F c.X)
    (y : R → Hall c.F.C c.X) (G : I → ∀ i, Air Bool K (c.X i))
    (hr : ∀ l, ∀ᶠ i in c.F.W.U, ∀ t : Spin, LeafGates.Reads (ℓ.port σ t) (G l i)
      (((s l).f fun _ => t).mat i) (((s l).f fun _ => t).back i)) :
    let src : I ⊕ R → LeafColumns.Source c.F c.X :=
      Sum.elim s (fun a => LeafColumns.Source.fixed (y a))
    let entry := fun i l => paddedPump (P * c.w.m i) (Equiv.refl (c.X i)) true false
      (rel i) (G l i)
    (∀ l : I ⊕ R, ∀ᶠ i in c.F.W.U,
      (base i).Absolute (Sum.elim (entry i) (fun _ => 1) l).val ∧
      (base i).Absolute (Sum.elim (entry i) (fun _ => 1) l).inv) ∧
    (∀ l : I ⊕ R, ∀ᶠ i in c.F.W.U,
      (invG assocG ⨟ ((invG (dftGate (fun i => P * c.w.m i) ⨷ idG) ⨟
        sampled c (src l) phase z ⨟ (dftGate (fun i => P * c.w.m i) ⨷ idG)) ⨷ idG) ⨟ assocG :
        beltP P c.w.m ◇ (c.X.post ◇ ampR c.X.post n) ⇝ _).mat i =
        ((base i).evalM (Sum.elim (entry i) (fun _ => 1) l).val).submatrix (rel i) (rel i)) := by
  intro src entry
  constructor
  · rintro (l | l)
    · filter_upwards [hr l] with i hi
      have ha := hi (phase (c.angles z i))
      exact paddedPump_absolute (P * c.w.m i) (Equiv.refl (c.X i)) true false
        (rel i) (base i) (G l i) ⟨ha.abs, ha.abs_inv⟩
    · exact .of_forall fun _ => ⟨Puiseux.absoluteM_one, Puiseux.absoluteM_one⟩
  · rintro (l | l)
    · refine paddedPump_eval (W := c.F.W) (X := c.X.post) (A := ampR c.X.post n)
        (Y := fun i => c.X i) (B := B) (fun i => P * c.w.m i) (fun i => Equiv.refl _)
        (js := true) (jc := false) (by decide) base (G l) (sampled c (s l) phase z) rel ?_ ?_
      · exact (hr l).mono fun i hi => (hi (phase (c.angles z i))).abs
      · exact sampled_row c (s l) z v j ℓ σ (G l) (hr l) fixed
    · exact .of_forall (sampled_fixed_eval c phase z n rel base (y l))

end
end SectionConjecture.LogBound.LeafLinks
