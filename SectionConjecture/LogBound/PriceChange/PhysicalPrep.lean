import SectionConjecture.LogBound.PriceChange.Charts
import SectionConjecture.LogBound.FullRows.EvaluatedInverse
import SectionConjecture.LogBound.PriceChange.Plain
import SectionConjecture.LogBound.LeafLinks.AllLetters

/-!
# Preparation permutations in the physical column order

Trmean 53–88 and Proof-TemplateProducts §§4–6. Use the same permutation
of the bank's ports on either sheet. On a point letter it acts before
the extended motion. On a reference letter it is the whole gate, and
the clipping letter has the identity permutation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open FullRows PlacementMean OperandLetters OperandSheets
open scoped Classical

local instance prepSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

private theorem perm_matrix {E Z : Type} [DecidableEq E] [Fintype Z] [DecidableEq Z]
    (rel : E ≃ Z) (τ : Equiv.Perm E) :
    (glPerm ℂ (rel.permCongr τ)).val.submatrix rel rel = τ.pmat ℂ := by
  ext x y
  simp [Equiv.pmat_apply, show (rel.permCongr τ).symm = rel.permCongr τ.symm from rfl]

private theorem perm_inverse {E Z : Type} [DecidableEq E] [Fintype Z] [DecidableEq Z]
    (rel : E ≃ Z) (τ : Equiv.Perm E) :
    (glPerm ℂ (rel.permCongr τ)).inv.submatrix rel rel = τ.symm.pmat ℂ :=
  perm_matrix rel τ.symm

section Copies

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    (B : OperandLetters.Design) {X : ThermalReg c.F.W.thermalScale}
    (g : B.I → beltP P c.w.m ◇ X ⇝ beltP P c.w.m ◇ X)
    (D : ∀ l, Fin (B.g l) → ThermalReg c.F.W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, X i ≃ ∀ j, D l j i)

local notation "row₀" => beltP P c.w.m ◇ (X ◇ ampR X B.q)

/-- The preparation in row order, including the separate clipping atom. -/
def physicalRows : B.α → ∀ i, Equiv.Perm ((row₀) i) :=
  B.copies (fun _ => 1) (templatesPorts (W := c.F.W) (P := P) (m := c.w.m) (X := X) π cf B.q)

/-- Transport both indices of the permutation by the same port bijection. -/
def physicalPrep (i : c.ι) {Z : Type} (rel : (row₀) i ≃ Z) (a : B.α) : Equiv.Perm Z :=
  rel.permCongr (physicalRows (c := c) B D cf π a i)

/-- All letters before their preparations are attached. -/
def physicalMotion : B.α → (row₀) ⇝ (row₀) :=
  B.copies idG (fun l => invG assocG ⨟ (gates (c := c) B g l.1 ⨷ idG) ⨟ assocG)

local notation "copy₀" => physicalCopies (c := c) B g D cf π
local notation "rows₀" => physicalRows (c := c) B D cf π
local notation "prep₀" => physicalPrep (c := c) B D cf π
local notation "motion₀" => physicalMotion (c := c) B g

theorem physical_factor (a : B.α) :
    (copy₀) a = MatrixIso.perm ((rows₀) a) ⨟ (motion₀) a := by
  rcases a with ⟨l, r⟩ | ⟨l, r⟩ | _
  · exact templatesGate_shear (gates (c := c) B g) π cf B.q (.inl l, some r)
  · exact templatesGate_shear (gates (c := c) B g) π cf B.q (.inr l, some r)
  · change (idG : (row₀) ⇝ (row₀)) = MatrixIso.perm (fun _ => Equiv.refl _) ⨟ idG
    rw [← MatrixIso.perm_idG, id_seq]

variable (i : c.ι) {Z : Type} [Fintype Z] [DecidableEq Z]
    (rel : (beltP P c.w.m ◇ (X ◇ ampR X B.q)) i ≃ Z)

/-- The two matrices have opposite multiplication orders. In particular
the forward unit at the bank is the motion times `glPerm` on the right. -/
theorem physicalCopies_matrices (a : B.α) :
    ((copy₀) a).mat i =
      ((motion₀) a).mat i * (glPerm ℂ ((prep₀) i rel a)).val.submatrix rel rel ∧
    ((copy₀) a).back i =
      (glPerm ℂ ((prep₀) i rel a)).inv.submatrix rel rel * ((motion₀) a).back i := by
  rw [physical_factor, physicalPrep, perm_matrix, perm_inverse]
  exact ⟨rfl, rfl⟩

/-- The reference rows use the exact same port convention as a point,
with no Fourier motion. -/
theorem physical_ref_matrices (l : B.J) (r : Slot B.q × List Bool) :
    let a : B.α := .ref (l, r)
    ((copy₀) a).mat i = (glPerm ℂ ((prep₀) i rel a)).val.submatrix rel rel ∧
    ((copy₀) a).back i = (glPerm ℂ ((prep₀) i rel a)).inv.submatrix rel rel := by
  intro a
  have hu : (motion₀) a = idG := by
    change (invG assocG ⨟ ((idG : beltP P c.w.m ◇ X ⇝ _) ⨷ idG) ⨟ assocG :
      (row₀) ⇝ (row₀)) = idG
    rw [par_id_id, id_seq, inv_seq_self]
  have hm := physicalCopies_matrices (c := c) B g D cf π i rel a
  rw [hu, MatrixIso.mat_idG, Matrix.one_mul, show (idG : (row₀) ⇝ _).back i = 1 from rfl,
    Matrix.mul_one] at hm
  exact hm

omit [Fintype Z] [DecidableEq Z] in
theorem physicalPrep_clip :
    (prep₀) i rel B.pair.o = 1 :=
  Equiv.ext fun z => rel.apply_symm_apply z

end Copies

namespace Columns.Charts

open LeafLinks LeafPlacement LeafTemplates BoundaryCosts.Physical
open scoped Alphabet

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)

local notation "B₀" => pairDesign fit F q hc K hz

/-- The same relabelling for both orders and both signs. -/
abbrev leg : (beltP P c.w.m ◇ j.register) i ≃ ((v.code hS).bank i).Leg :=
  physicalLeg (c := c) (B₀) j.motion v.agree v.system v.warm v.D v.cf v.π t hS i

theorem plain_leg : ((v.code hS).bank i).W.Plain (v.leg hS i) :=
  plain_physicalCode (c := c) (B₀) j.motion v.agree v.system v.warm v.D v.cf v.π t hS i

variable {J L : Type} [Fintype J] [Field L] [NumberField L]
    (u : (pairDesign fit F q hc K hz).I → (Block ((v.code hS).bank i).W.gen.portLayout J L)ˣ)

/-- Place the given moving units on the ports of the actual compiled bank. -/
def placement : Placement (B₀) ((v.code hS).bank i).W.gen.portLayout J L where
  motion := u
  prep l a := physicalPrep (c := c) (B₀) v.D v.cf v.π i (v.leg hS i) (letter (l, some a))

theorem prep_eq (l : (B₀).I ⊕ (B₀).J) (a : Slot q × List Bool) :
    (v.placement hS i u).prep l a = (v.leg hS i).permCongr
      (templatesPorts (W := c.F.W) (P := P) (m := c.w.m) (X := j.X) v.π v.cf q (l, some a) i) := by
  cases l <;> rfl

local notation "DFT₀" => (dftGate (fun i => P * c.w.m i) ⨷ idG :
  beltP P c.w.m ◇ j.X ⇝ beltP P c.w.m ◇ j.X)
local notation "U₀" => (fun l => invG DFT₀ ⨟ j.motion l ⨟ DFT₀)

/-- The two signed evaluations at a common port follow from evaluating
only the unprepared moving units. -/
theorem placement_eval (p₀ : Port J L .arch)
    (hu : ∀ l, AbsoluteGate p₀.σ p₀.z (u l) ∧
      (invG assocG ⨟ (U₀ l ⨷ idG) ⨟ assocG : beltP P c.w.m ◇ j.register ⇝ _).mat i =
        (p₀.evalM (u l).val).submatrix (v.leg hS i) (v.leg hS i)) :
    let a := v.placement hS i u
    let rel := v.leg hS i
    ((v.code hS).bank i).W.Plain rel ∧
    (∀ b, p₀.Absolute (a.gates b).val) ∧ (∀ b, p₀.Absolute (a.gates b).inv) ∧
    (∀ b, ((v.code hS).V b).mat i = (p₀.evalM (a.gates b).val).submatrix rel rel) ∧
    (∀ b, ((v.code hS).V b).back i = (p₀.evalM (a.gates b).inv).submatrix rel rel) := by
  intro a rel
  obtain ⟨ha, hb, hv⟩ := copies_eval_at (W := c.F.W) (X := j.X) (P := P) (m := c.w.m)
    (B₀) v.D v.cf v.π U₀ i a p₀ rel (v.prep_eq hS i u) hu
  exact ⟨v.plain_leg hS i, ha, hb, hv, fun b =>
    back_eq_evalM_inv ((v.code hS).V b) i p₀ rel (a.gates b) (ha b) (hb b) (hv b)⟩

end Columns.Charts

end
end SectionConjecture.LogBound.PriceChange
