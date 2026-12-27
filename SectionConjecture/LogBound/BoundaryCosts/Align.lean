import SectionConjecture.LogBound.BoundaryCosts.PhysicalCalibration
import SectionConjecture.LogBound.BoundaryCosts.CenteredModes

/-!
# Restoring the final scalar transport on the split representative

Trwindow 132–165, 314–355 and trcal 449–495. The two geometric operands
can each occupy active and passive wires jointly. Lift the three scalar
gates on the active wires, keeping all the tray factors in place.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts.Physical.Installed

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags
open ProductDisks PassiveWindows FinitePanels
open Schanuel.Pairing WindowErrors
open scoped Kronecker

local instance : InterpolationSystem := recovery.sky
attribute [local instance] Arch.nonzero

section Wires

variable {ι : Type} {W : Env ι} {X Y Z M N : ThermalReg W.thermalScale}

private theorem beside_move (g : Y ⇝ Y) (x : Cell W (X ◇ M)) (y : Cell W (Y ◇ N)) :
    run ((idG ⨷ g) ⨷ idG) (run weaveG (x ⊠ y)) =
    run weaveG (x ⊠ run (g ⨷ idG) y) := by
  unfold weaveG wakeG
  circuit

private theorem enlarging (g : Y ⇝ Y) (u : M ◇ N ⇝ Z)
    (x y : Cell W (Y ◇ M)) (e : Cell W N) :
    dist (run (g ⨷ idG) (run (assocG ⨟ (idG ⨷ u)) (x ⊠ e)))
      (run (assocG ⨟ (idG ⨷ u)) (y ⊠ e)) =
    dist (run (g ⨷ idG) x) y := by
  rw [show run (g ⨷ idG) (run (assocG ⨟ (idG ⨷ u)) (x ⊠ e)) =
    run (assocG ⨟ (idG ⨷ u)) (run (g ⨷ idG) x ⊠ e) by circuit, dist_run, dist_pack_right]

private theorem three (J D₁ D₂ : Y ⇝ Y) (x x₁ x₂ y : Cell W (Y ◇ N)) :
    dist (run ((J ⨟ D₁ ⨟ D₂) ⨷ idG) x) y ≤
      dist (run (J ⨷ idG) x) x₁ + dist (run (D₁ ⨷ idG) x₁) x₂ +
      dist (run (D₂ ⨷ idG) x₂) y := by
  have e : (J ⨟ D₁ ⨟ D₂) ⨷ (idG : N ⇝ N) =
      (J ⨷ idG) ⨟ (D₁ ⨷ idG) ⨟ (D₂ ⨷ idG) := by
    apply MatrixIso.ext
    funext i
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e, run_seq, run_seq]
  refine (dist_triangle _ (run (D₂ ⨷ idG) x₂) _).trans (add_le_add ?_ le_rfl)
  rw [dist_run]
  exact (dist_triangle _ (run (D₁ ⨷ idG) x₁) _).trans_eq (by rw [dist_run])

variable {T : ThermalReg W.thermalScale}

/-- The layout can be read from raw matrices, with a common scalar
shift. The factors of that raw matrix need not be admissible gates. -/
private theorem move_through (j : Z ◇ T ⇝ (X ◇ Y) ◇ M ◇ N)
    (r : Z ⇝ Z) (g : Y ⇝ Y) (s : ℝ)
    (U : Mats (X ◇ Y).toFrame Z) (V : Mats (M ◇ N).toFrame T)
    (hj : ∀ᶠ i in W.U, (Real.exp (s / W.t i) : ℂ) • j.mat i = U i ⊗ₖ V i)
    (hr : ∀ᶠ i in W.U, U i * r.mat i = ((1 : Matrix (X i) (X i) ℂ) ⊗ₖ g.mat i) * U i)
    (a : Cell W (Z ◇ T)) :
    run j (run (r ⨷ idG) a) = run ((idG ⨷ g) ⨷ idG) (run j a) := by
  rw [← run_seq, ← run_seq]
  refine (Cell.pushes_run _ a).unique ((Cell.pushes_run _ a).congr' (MatrixIso.surj _) ?_)
  filter_upwards [hj, hr] with i hi h
  apply (smul_right_injective (Matrix ((X ◇ Y) i × (M ◇ N) i) ((Z ◇ T) i) ℂ)
    (show (Real.exp (s / W.t i) : ℂ) ≠ 0 by exact_mod_cast (Real.exp_pos _).ne'))
  dsimp only
  rw [← Matrix.mul_smul, ← Matrix.smul_mul _ (j.mat i), hi]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h]

private theorem install_step (j : Z ◇ T ⇝ (X ◇ Y) ◇ M ◇ N)
    (a b : Z ⇝ Z) (g : Y ⇝ Y) (s : ℝ)
    (U : Mats (X ◇ Y).toFrame Z) (V : Mats (M ◇ N).toFrame T)
    (hj : ∀ᶠ i in W.U, (Real.exp (s / W.t i) : ℂ) • j.mat i = U i ⊗ₖ V i)
    (hr : ∀ᶠ i in W.U, U i * (a ⨟ invG b).mat i =
      ((1 : Matrix (X i) (X i) ℂ) ⊗ₖ g.mat i) * U i)
    (x : Cell W (X ◇ M)) (y : Cell W (Y ◇ N)) :
    run (invG j ⨟ (a ⨷ idG) ⨟ j) (run weaveG (x ⊠ y)) =
    run (invG j ⨟ (b ⨷ idG) ⨟ j) (run weaveG (x ⊠ run (g ⨷ idG) y)) := by
  have h := move_through j (a ⨟ invG b) g s U V hj hr (run (invG j) (run weaveG (x ⊠ y)))
  rw [run_inv', beside_move] at h
  have e : ((a ⨟ invG b) ⨷ (idG : T ⇝ T)) ⨟ (b ⨷ idG) = a ⨷ idG := by
    apply MatrixIso.ext
    funext i
    simp only [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, MatrixIso.forward, Matrix.one_mul]
  rw [← h, run_seq, run_seq]
  conv_rhs => rw [run_seq, run_seq, run_inv, ← run_seq _ (b ⨷ idG), e]

end Wires

variable {k : ℝ} {w : Regime} {n P : ℕ} [NeZero P] {v : ProductDisks.Chart w k P n}
  {p : Factors v} {α : Type} {u u' : Term α} (A : Terms u u' p)

local notation "Left" => v.X.post
local notation "Right" => v.Y.post
local notation "Aux" => p.t.reg.post ◇ p.q.reg.post

/-- Change from the active program basis to the two geometric wires,
act on the scalar wire only, and return to the program basis. -/
def scalarChange (U : A.X ⇝ Left ◇ Right) (g : Right ⇝ Right) : A.X ⇝ A.X :=
  U ⨟ (idG ⨷ g) ⨟ invG U

/-- The actual split operand aligns after the common terminal gate.
No factorization of the moving or scalar cells through their trays is
needed. The passive basis is allowed to mix the two trays. -/
theorem align (U : A.X ⇝ Left ◇ Right) (V : A.S ⇝ Aux)
    (g : Right ⇝ Right)
    (hj : A.j = U ⨷ V)
    (ht : A.T false = scalarChange A U g ⨟ A.T true ⨟ A.Q) :
    run (restore A.program A.j) (beside p p.b.toCell) =
      run A.terminal (beside p (run (g ⨷ (idG : p.q.reg.post ⇝ p.q.reg.post)) p.b.toCell)) := by
  rw [restore, Terms.terminal, hj]
  change run (invG (U ⨷ V) ⨟ (A.T false ⨷ idG) ⨟ (U ⨷ V))
      (run weaveG (p.y.toCell ⊠ p.b.toCell)) =
    run (invG (U ⨷ V) ⨟ ((A.T true ⨟ A.Q) ⨷ idG) ⨟ (U ⨷ V))
      (run weaveG (p.y.toCell ⊠ run (g ⨷ (idG : p.q.reg.post ⇝ p.q.reg.post)) p.b.toCell))
  rw [ht, scalarChange, ← beside_move]
  circuit

/-- The same identity on the cloud, allowing a matrix presentation of
the active basis change and a shared volume shift in the raw layout.
The terminal transfer has to be removed in reverse order. -/
theorem align_of_matrices (g : Right ⇝ Right) (s : ℝ)
    (U : Mats (Left ◇ Right).toFrame A.X) (V : Mats (Aux).toFrame A.S)
    (hj : ∀ᶠ i in v.F.W.U, (Real.exp (s / v.F.W.t i) : ℂ) • A.j.mat i = U i ⊗ₖ V i)
    (ht : ∀ᶠ i in v.F.W.U, U i * (A.T false ⨟ invG (A.T true ⨟ A.Q)).mat i =
      ((1 : Matrix (Left i) (Left i) ℂ) ⊗ₖ g.mat i) * U i) :
    run (restore A.program A.j) (beside p p.b.toCell) =
      run A.terminal (beside p (run (g ⨷ (idG : p.q.reg.post ⇝ p.q.reg.post)) p.b.toCell)) :=
  install_step (X := Left) (Y := Right) (M := p.t.reg.post) (N := p.q.reg.post)
    A.j (A.T false) (A.T true ⨟ A.Q) g s U V hj ht p.y.toCell p.b.toCell

/-- Extend a scalar gate to the whole scalar operand, fixing its tray. -/
abbrev onTray (p : Factors v) (g : Right ⇝ Right) :
    (v.Y ◇ p.q.reg).post ⇝ (v.Y ◇ p.q.reg).post :=
  g ⨷ (idG : p.q.reg.post ⇝ p.q.reg.post)

omit [NeZero P] in
private theorem onTray_seq (g h : Right ⇝ Right) :
    onTray p (g ⨟ h) = onTray p g ⨟ onTray p h := by
  apply MatrixIso.ext
  funext i
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Alignment with the three separate gates of the scalar Taylor estimate. -/
theorem align_taylor (U : A.X ⇝ Left ◇ Right) (V : A.S ⇝ Aux)
    (J D₁ D₂ : Right ⇝ Right)
    (hj : A.j = U ⨷ V)
    (ht : A.T false = scalarChange A U (J ⨟ D₁ ⨟ D₂) ⨟ A.T true ⨟ A.Q) :
    run (restore A.program A.j) (beside p p.b.toCell) =
      run A.terminal (beside p (run (onTray p J ⨟ onTray p D₁ ⨟ onTray p D₂) p.b.toCell)) := by
  rw [← onTray_seq, ← onTray_seq]
  exact align A U V _ hj ht

/-- A marker shift on the common split representative stays on the
transported scalar, even when the representative uses its tray. -/
theorem align_shift (U : A.X ⇝ Left ◇ Right) (V : A.S ⇝ Aux)
    (J D₁ D₂ : Right ⇝ Right)
    (hj : A.j = U ⨷ V)
    (ht : A.T false = scalarChange A U (J ⨟ D₁ ⨟ D₂) ⨟ A.T true ⨟ A.Q)
    (x : Cell v.F.W (v.Y ◇ p.q.reg).post) (s : ℝ) (hb : p.b.toCell = shift x s) :
    run (restore A.program A.j) (beside p p.b.toCell) =
      run A.terminal (beside p (shift (run (onTray p J ⨟ onTray p D₁ ⨟ onTray p D₂) x) s)) := by
  rw [align_taylor A U V J D₁ D₂ hj ht, hb]
  exact congrArg (fun z => run A.terminal (beside p z)) (run_shift_cell _ x s)

/-- Taylor bound with the layout read on the cloud tail. Only the active
matrix identity and a factorization of the shifted layout are needed. -/
theorem applied_taylor_of_matrices (y : Hall v.F.C (v.Y ◇ p.q.reg))
    (J D₁ D₂ : Right ⇝ Right) (x₁ x₂ : Cell v.F.W (v.Y ◇ p.q.reg).post)
    (s : ℝ) (U : Mats (Left ◇ Right).toFrame A.X) (V : Mats (Aux).toFrame A.S)
    (hj : ∀ᶠ i in v.F.W.U, (Real.exp (s / v.F.W.t i) : ℂ) • A.j.mat i = U i ⊗ₖ V i)
    (ht : ∀ᶠ i in v.F.W.U, U i * (A.T false ⨟ invG (A.T true ⨟ A.Q)).mat i =
      ((1 : Matrix (Left i) (Left i) ℂ) ⊗ₖ (J ⨟ D₁ ⨟ D₂).mat i) * U i) :
    applied A y ≤ dist (run (onTray p J) p.b.toCell) x₁ + dist (run (onTray p D₁) x₁) x₂ +
      dist (run (onTray p D₂) x₂) y.toCell := by
  apply applied_taylor A y _ _ _ x₁ x₂
  rw [← onTray_seq, ← onTray_seq]
  exact align_of_matrices A _ s U V hj ht

open SourceReference

omit [NeZero P] in
private theorem dist_after_thru {q q' : v.v.Tray} (h : q ≤ q')
    (g : Right ⇝ Right) (x y : Hall v.F.C (v.Y ◇ q.reg)) :
    dist (run (g ⨷ (idG : q'.reg.post ⇝ q'.reg.post)) (thru h x).toCell)
      (thru h y).toCell =
    dist (run (g ⨷ (idG : q.reg.post ⇝ q.reg.post)) x.toCell) y.toCell := by
  rw [thru, thru, Zone.toCell_run, Zone.toCell_run, Zone.toCell_pack, Zone.toCell_pack]
  exact enlarging (W := v.F.W) (Y := Right) (M := q.reg.post)
    (N := (Supply.Tray.ramp h).reg.post) (Z := q'.reg.post)
    g (AdmissibleGate.toDoor (Supply.Tray.ramp h).gate)
    x.toCell y.toCell (hallO v.F.C (Supply.Tray.ramp h).reg).toCell

variable {R : SourceReference v} {δ : ℝ} {s : ScalarInputs R δ}
    {t : v.s.Tray} {q : v.v.Tray} {ht : R.t ≤ t} {hq : s.q ≤ q}
    {z : UnitAddTorus (Fin n)} {x : Hall v.F.C (v.w.Belt v.F ◇ v.X ◇ t.reg)}

/-- Use the chosen split scalar of the spool before enlarging its tray.
The endpoint comes from the chosen reference on the same diagram. -/
theorem applied_spool (B : Terms u u' (spool s ht hq z x))
    (g : Right ⇝ Right)
    (h : run (restore B.program B.j) (beside (spool s ht hq z x) (thru hq s.split).toCell) =
      run B.terminal (beside (spool s ht hq z x)
        (run (g ⨷ (idG : q.reg.post ⇝ q.reg.post)) (thru hq s.split).toCell))) :
    applied B (thru (s.le.trans hq) R.b) =
      dist (run (g ⨷ (idG : s.q.reg.post ⇝ s.q.reg.post)) s.split.toCell)
        (thru s.le R.b).toCell := by
  have he : thru (s.le.trans hq) R.b = thru hq (thru s.le R.b) := by
    apply (Whole.iso_place v.F.C v.c.l q).injective
    exact (place_thru (s.le.trans hq) R.b).trans
      ((place_thru hq (thru s.le R.b)).trans (place_thru s.le R.b)).symm
  erw [he, applied_eq B _ _ h]
  exact dist_after_thru hq g s.split (thru s.le R.b)

/-- At the actual finite spool, the three Taylor errors can be computed
on the common scalar tray chosen before the phase, even when the program
uses larger trays. The matrix hypotheses are on the installed program. -/
theorem applied_spool_taylor (B : Terms u u' (spool s ht hq z x))
    (J D₁ D₂ : Right ⇝ Right) (x₁ x₂ : Cell v.F.W (v.Y ◇ s.q.reg).post)
    (r : ℝ) (U : Mats (Left ◇ Right).toFrame B.X)
    (V : Mats (t.reg.post ◇ q.reg.post).toFrame B.S)
    (hj : ∀ᶠ i in v.F.W.U, (Real.exp (r / v.F.W.t i) : ℂ) • B.j.mat i = U i ⊗ₖ V i)
    (hT : ∀ᶠ i in v.F.W.U, U i * (B.T false ⨟ invG (B.T true ⨟ B.Q)).mat i =
      ((1 : Matrix (Left i) (Left i) ℂ) ⊗ₖ (J ⨟ D₁ ⨟ D₂).mat i) * U i) :
    applied B (thru (s.le.trans hq) R.b) ≤
      dist (run (J ⨷ (idG : s.q.reg.post ⇝ s.q.reg.post)) s.split.toCell) x₁ +
      dist (run (D₁ ⨷ (idG : s.q.reg.post ⇝ s.q.reg.post)) x₁) x₂ +
      dist (run (D₂ ⨷ (idG : s.q.reg.post ⇝ s.q.reg.post)) x₂) (thru s.le R.b).toCell := by
  have ha := align_of_matrices B (J ⨟ D₁ ⨟ D₂) r U V hj hT
  exact (applied_spool B (J ⨟ D₁ ⨟ D₂) ha).trans_le
    (three (W := v.F.W) (Y := Right) (N := s.q.reg.post)
      J D₁ D₂ s.split.toCell x₁ x₂ (thru s.le R.b).toCell)

end
end SectionConjecture.LogBound.BoundaryCosts.Physical.Installed
