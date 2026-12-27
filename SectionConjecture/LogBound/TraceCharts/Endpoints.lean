import SectionConjecture.LogBound.InternalSheets.GateEndpoints
import SectionConjecture.LogBound.TraceCharts.ComplexWindow

/-!
# The complex window at the actual endpoints

Lemma 22.4, trmean 190–237 and 239–255, for `he` of `SignedSamples.fibre_of_gates`. At an actual
endpoint, `Cover.Assigned` asks that the window of every lift evaluates its marked row
(`SheetRow.Evaluates`). This file reduces that to the point gates.

* `evaluates_complexWindow`: the complex window (`complexWindow`) evaluates a marked row as soon as
  its point gates are the tinted evaluations of the point gates of the row. The permutations, the
  identity and the projections evaluate to themselves.
* `evalM_leafGate`: at an argument of absolute convergence, the evaluation of a leaf gate
  (`FullRows.leafGate`) is the complex leaf gate (`leafUnit`) of the evaluations of its sampled
  operator at all phased arguments (`FourierPump.pump_eval`, which needs `js ≠ jc`).
* `evalUnit_sampledOp`, `evalM_point`: the evaluation of a sampled operator is the tensor product
  of the evaluations of the moving gate and the seed gate; so the tinted evaluation of a point
  gate that is, over `qbar`, the leaf gate of a sampled operator is the complex leaf gate of the
  evaluated moving and seed gates (`tinted_evalM` passes between the two evaluations).
* `evalUnit_gate`: the evaluated moving gate is the gate of the evaluated markings
  (`MovingGates.evalM_gate`).

What is left for `he` is the identification of these evaluated markings with the complex points
recorded by the lifts of the cover, which comes with the construction of the cover itself.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Groups Matrix
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit Scored Stack Pivot InternalSheets FullRows HodgeBounds FourierGates
open scoped Classical Kronecker

section Window

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X}
  {I J L K : Type} [Fintype L] [Field K] [NumberField K] {θ : ℝ}
  {u v : Term (Atom I J)} {D : Branch (Atom I J)}

omit [NumberField K] in
/-- The evaluation at a tinted port is the evaluation at the tinted arguments. -/
theorem tinted_evalM (σ : K →+* ℂ) (e : L → ℕ+) (S : L → ℝ) (θ' : L → Circle) {Y Z : Type}
    (M : Matrix Y Z (Puiseux L K)) :
    (Port.tinted σ e S θ').evalM M = evalM σ (tint e S θ') M :=
  rfl

omit [NumberField K] in
/-- The evaluation of a coordinate projection at any port is the complex projection. -/
theorem evalM_proj {P : Type} [DecidableEq P] (p : Port L K .arch) (S : Set P)
    [DecidablePred (· ∈ S)] :
    p.evalM (proj (Puiseux L K) S) = proj ℂ S := by
  rw [← proj_map HahnSeries.C S, Port.evalM_C, proj_map]

/-- **The complex window evaluates the marked row** if its point gates are the tinted evaluations
of the point gates of the row, in the same plain numbering `r`. -/
theorem evaluates_complexWindow (a : SheetRow B u v L K) (i : K →+* qbar) (e : L → ℕ+)
    (S : L → ℝ) (z : Palette qbar θ L) (q : ℝ) (pt : I → (Matrix B.Leg B.Leg ℂ)ˣ)
    (r : X ≃ B.Leg) (hr : B.W.Plain r)
    (hp : ∀ c, AbsoluteGate (z.1.1.comp i) (tint e S z.2) (a.point c))
    (hpt : ∀ c, (pt c).val = (Port.tinted (z.1.1.comp i) e S z.2).evalM (a.point c).val) :
    a.Evaluates (complexWindow (t := θ) (A := Branch.compile u) (C := D) pt a.perm r a.present
      a.future a.C₁ a.C₂ q) i e S z q := by
  refine ⟨rfl, rfl, hp, r, hr, fun c => ?_, ?_, ?_⟩
  · rw [complexWindow_V]
    cases c with
    | point c => simp only [complexAtom, atomGate, hpt]
    | ref j => simp only [complexAtom, atomGate, glPerm_val, Port.evalM_pmat]
    | base => simp only [complexAtom, atomGate, Units.val_one, Port.evalM_one]
  · simp only [complexWindow, Bool.false_eq_true, ite_false, evalM_proj]
  · simp only [complexWindow, ite_true, evalM_proj]

end Window

section Leaf

variable {J K X A P : Type} [Field K] [Fintype J] [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]

/-- The evaluation of a gate converging absolutely at `z`, as a complex unit. -/
def evalUnit (σ : K →+* ℂ) (z : J → ℂ) (g : Air J K X) (hg : AbsoluteGate σ z g) :
    (Matrix X X ℂ)ˣ where
  val := evalM σ z g.val
  inv := evalM σ z g.inv
  val_inv := by rw [← evalM_mul hg.1 hg.2, g.val_inv, evalM_one]
  inv_val := by rw [← evalM_mul hg.2 hg.1, g.inv_val, evalM_one]

theorem evalUnit_val (σ : K →+* ℂ) (z : J → ℂ) (g : Air J K X) (hg : AbsoluteGate σ z g) :
    (evalUnit σ z g hg).val = evalM σ z g.val :=
  rfl

theorem evalM_glPerm (σ : K →+* ℂ) (z : J → ℂ) (τ : Equiv.Perm X) :
    evalM σ z (glPerm (Puiseux J K) τ).val = (glPerm ℂ τ).val := by
  rw [glPerm_val, glPerm_val, ← τ.pmat_map (R := K) HahnSeries.C, evalM_C, Equiv.pmat_map]

variable [DecidableEq J] (js jc : J) (n d : ℕ) [NeZero n] [NeZero d] (φ : K →+* qbar) {ζ : K}
  (h : IsPrimitiveRoot ζ d) (σ₀ : qbar →+* ℂ) (z : J → ℂ)

omit [NeZero n] in
include h in
/-- A gate converging absolutely at `z` converges absolutely at every phased argument. -/
theorem absoluteGate_read (hj : js ≠ jc) {g : Air J qbar X} (hg : AbsoluteGate σ₀ z g)
    (l : Fin n) (b : Fin d) :
    AbsoluteGate σ₀ (FourierPump.read js jc (σ₀ (φ ζ)) z l b) g :=
  ⟨FourierPump.absolute_read js jc (φ ζ) n d σ₀ z _ (h.map_of_injective φ.injective) hj l b hg.1,
    FourierPump.absolute_read js jc (φ ζ) n d σ₀ z _ (h.map_of_injective φ.injective) hj l b
      hg.2⟩

/-- **The evaluation of a leaf gate** at an argument of absolute convergence is the complex leaf
gate of the evaluations of the sampled operator at all phased arguments. -/
theorem evalM_leafGate (hj : js ≠ jc) (eM : Pump.Hub n d X × A ≃ P) (τ : Equiv.Perm P)
    {g : Air J qbar X} (hg : AbsoluteGate σ₀ z g) :
    evalM σ₀ z (leafGate js jc n d φ h eM τ g).val =
      (leafUnit eM τ fun l b =>
        evalUnit σ₀ _ g (absoluteGate_read js jc n d φ h σ₀ z hj hg l b)).val := by
  have h' := h.map_of_injective φ.injective
  have hpu := hg.pump js jc (φ ζ) n d h'
  have hre := (hpu.kron (AbsoluteGate.one (X := A))).reindex eM
  rw [leafGate, Units.val_mul, evalM_mul (AbsoluteGate.perm τ).1 hre.1, evalM_glPerm, leafUnit,
    Units.val_mul, glReindex_val, glReindex_val, glTens_val, glTens_val]
  congr 1
  change (reindex eM eM _).map _ = _
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← submatrix_map]
  congr 1
  change evalM σ₀ z _ = _
  dsimp only
  rw [Units.val_one, Units.val_one, evalM_kron hpu.1 absoluteM_one, evalM_one,
    FourierPump.pumpU_val, FourierPump.pump_eval js jc (φ ζ) σ₀ z _ h' hj hg.1]
  rfl

omit [DecidableEq J] in
/-- **The evaluation of a sampled operator** is the tensor product of the evaluations of the
moving gate and the seed gate, each at its own variables. -/
theorem evalUnit_sampledOp {I I' XM XS : Type} [Fintype I] [Fintype I'] [Fintype XM]
    [DecidableEq XM] [Fintype XS] [DecidableEq XS] (ψM : I ↪ J) (ψS : I' ↪ J)
    {gM : Air I qbar XM} {gS : Air I' qbar XS} (w : J → ℂ) (hM : AbsoluteGate σ₀ (w ∘ ψM) gM)
    (hS : AbsoluteGate σ₀ (w ∘ ψS) gS) (hg : AbsoluteGate σ₀ w (sampledOp ψM ψS gM gS)) :
    evalUnit σ₀ w _ hg = glTens (evalUnit σ₀ _ gM hM, evalUnit σ₀ _ gS hS) := by
  have hM' := (Puiseux.absoluteM_rename ψM gM.val σ₀ w).2 hM.1
  have hS' := (Puiseux.absoluteM_rename ψS gS.val σ₀ w).2 hS.1
  ext : 1
  rw [evalUnit_val, glTens_val, evalUnit_val, evalUnit_val, sampledOp, glTens_val,
    renameGate_val, renameGate_val, evalM_kron hM' hS', Puiseux.evalM_rename,
    Puiseux.evalM_rename]

/-- **The tinted evaluation of an actual point gate.** If the gate `u` over `K` is, over `qbar`,
the leaf gate of a sampled operator, its evaluation is the complex leaf gate of the evaluated
moving and seed gates at all phased arguments. -/
theorem evalM_point {I I' XM XS : Type} [Fintype I] [Fintype I'] [Fintype XM] [DecidableEq XM]
    [Fintype XS] [DecidableEq XS] (hj : js ≠ jc) (eM : Pump.Hub n d (XM × XS) × A ≃ P)
    (τ : Equiv.Perm P) (ψM : I ↪ J) (ψS : I' ↪ J) {gM : Air I qbar XM} {gS : Air I' qbar XS}
    {u : Air J K P} (hu : upU φ u = leafGate js jc n d φ h eM τ (sampledOp ψM ψS gM gS))
    (hM₀ : AbsoluteGate σ₀ (z ∘ ψM) gM) (hS₀ : AbsoluteGate σ₀ (z ∘ ψS) gS)
    (hM : ∀ l b, AbsoluteGate σ₀ (FourierPump.read js jc (σ₀ (φ ζ)) z l b ∘ ψM) gM)
    (hS : ∀ l b, AbsoluteGate σ₀ (FourierPump.read js jc (σ₀ (φ ζ)) z l b ∘ ψS) gS) :
    evalM (σ₀.comp φ) z u.val =
      (leafUnit eM τ fun l b => glTens (evalUnit σ₀ _ gM (hM l b),
        evalUnit σ₀ _ gS (hS l b))).val := by
  have hg := AbsoluteGate.sample ψM ψS hM₀ hS₀
  rw [← evalM_up φ σ₀ z, ← upU_val, hu, evalM_leafGate js jc n d φ h σ₀ z hj eM τ hg]
  congr 3
  funext l b
  exact evalUnit_sampledOp σ₀ ψM ψS _ (hM l b) (hS l b) _

omit [DecidableEq J] in
/-- The evaluation of a moving leaf gate, as a unit, is the gate of the evaluated markings. -/
theorem evalUnit_gate {S₀ : MarkedCharts.Bottom} {M : MarkedCharts.MarkedChart S₀} {Lm : Type}
    [Fintype Lm] [DecidableEq Lm] (ρ : M.G → Equiv.Perm Lm) (D m : ℕ) {k : ℕ}
    (shear : Fin (k + 1) → Equiv.Perm Lm) {γ : Fin (k + 1) → (M.F.A →+* Puiseux J qbar)}
    (w : J → ℂ) (hγ : ∀ i f, Absolute σ₀ w (γ i f))
    (hg : AbsoluteGate σ₀ w (MovingGates.gate HahnSeries.C ρ D m shear γ)) :
    evalUnit σ₀ w _ hg = MovingGates.gate σ₀ ρ D m shear (MovingGates.evalMarkings σ₀ w hγ) := by
  ext : 1
  exact MovingGates.evalM_gate σ₀ w ρ D m shear hγ

end Leaf

end

end SectionConjecture.LogBound.TraceCharts
