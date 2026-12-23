module

public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparison

/-!
# Betti frames for the arithmetic comparison

Apply the Mumford–Tate theorem to a single smooth projective scheme and
use the same geometric frame for the Hodge and étale realizations.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence Groups MumfordTate

namespace SectionConjecture.Standard

variable {F L : Type} [Field F] [Field L] [Algebra F L]
  {s : F →+* ℂ} {t : L →+* ℂ} {Y : SchFT F} {Z : SchFT L}
  {n : Type} [DecidableEq n] [Fintype n]

/-- Comparison of the Hodge filtrations on the unit-indexed direct sum
with those in the transported frame on the geometric fiber. -/
theorem geometric_frame_filtrations [ArchTheory]
    (r : (Cell.single Y).Frames s 1 n) (M : MHS (Σ _ : Unit, n))
    (hW : ∀ w v, v ∈ M.W w ↔ ∀ i, (fun j ↦ v ⟨i, j⟩) ∈ (r.arch ⊤).W id w)
    (hF : ∀ q v, v ∈ M.F q ↔ ∀ i, (fun j ↦ v ⟨i, j⟩) ∈ (r.arch ⊤).F id q)
    {f : Cell.Along (Cell.single Z) (Cell.single Y) (Sp.map (algebraMap F L))}
    (hf : f.IsCart) (ht : t.comp (algebraMap F L) = s) :
    let d := Equiv.uniqueSigma (fun _ : Unit ↦ n)
    let r' := (r.reindex d.symm).along hf ht
    (∀ w v, v ∈ M.W w ↔ v ∈ (r'.arch ⊤).W id w) ∧
    (∀ q v, v ∈ M.F q ↔ v ∈ (r'.arch ⊤).F id q) := by
  intro d r'
  have ha : r'.arch ⊤ = (r.reindex d.symm).arch ⊤ :=
    (archRule_natural ⊤).obj_along hf ht .top _
  have hb (v : (Σ _ : Unit, n) → ℂ) :
      (r.reindex d.symm).B v = r.B (fun j ↦ v ⟨(), j⟩) := by
    rw [Cell.Frames.B_apply, Cell.Frames.B_apply, Fintype.sum_sigma, Fintype.sum_unique]
    simp only [Cell.Frames.reindex_bc, Equiv.symm_symm]
    rfl
  have hunit (p : Unit → Prop) : (∀ x, p x) ↔ p () := ⟨fun h ↦ h (), fun h x ↦ by cases x; exact h⟩
  constructor
  · intro w v
    rw [hW, ha, hunit, Cell.Frames.arch_W, Cell.Frames.arch_W,
      Cell.Frames.mem_W, Cell.Frames.mem_W, hb]
  · intro q v
    rw [hF, ha, hunit, Cell.Frames.arch_F, Cell.Frames.arch_F,
      Cell.Frames.mem_F, Cell.Frames.mem_F, hb]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

local instance primeFact (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

/-- Apply the arithmetic Mumford–Tate comparison to one scheme over a number field.
The resulting geometric frame gives both the Hodge filtrations and the matrix of
each arithmetic pullback in the comparison basis. -/
theorem exists_geometric_frames [NumberField F] [IsAlgClosure F L]
    (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (f : Z.X ⟶ Y.X) (pb : IsPullback f Z.π Y.π (Sp.map (algebraMap F L)))
    (t : L →+* ℂ) (p : Nat.Primes) :
    ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι)
      (r : (Cell.single Z).Frames t 1 ι) (M : MHS ι)
      (σ : Gal(L/F) →* GL ι ℚ_[p])
      (b : Module.Basis ι ℚ_[p] ((Cell.single Z).ET p 1))
      (g : Gal(L/F) → (Z.X ⟶ Z.X))
      (hg : ∀ τ, g τ ≫ Z.π = Z.π ≫ Sp.map (τ : Gal(L/F)).toRingHom),
        (∀ τ, g τ ≫ f = f) ∧
        (∀ w v, v ∈ M.W w ↔ v ∈ (r.arch ⊤).W id w) ∧
        (∀ q v, v ∈ M.F q ↔ v ∈ (r.arch ⊤).F id q) ∧
        (∀ j, b j = (Cell.single Z).BET (Sp.pt t) p 1 (r.b j)) ∧
        (∀ τ, (σ τ).val = LinearMap.toMatrix b b
          ((Cell.Along.single _ (g τ) (hg τ)).pullET p 1)) ∧
        Claim.Success False M p σ := by
  classical
  let s := t.comp (algebraMap F L)
  have : ArchTheory := ArchTheory.assembled
  have hMT := Claim.Theorem.assembled
  let cF := hMT.field F (IntermediateField.fg_top_iff.mpr inferInstance)
  obtain ⟨m, ⟨r⟩⟩ := hMT.frames.fin (Cell.single Y) s 1
  obtain ⟨M, hW, hF, hall⟩ := cF.everywhere s Unit (fun _ ↦ Fin m) (fun _ ↦ Y)
    (fun _ ↦ hs) (fun _ ↦ hp) (fun _ ↦ 1) (fun _ ↦ r)
  obtain ⟨ρ, σ, hrep, hσ, hsucc⟩ := hall L t rfl p
  obtain ⟨ht, hrep'⟩ := hrep ()
  obtain ⟨b, hb, hmat⟩ := hrep' Z f pb
  choose g hg hgf hmatrix using hmat
  let d := Equiv.uniqueSigma (fun _ : Unit ↦ Fin m)
  have hf := Cell.Along.isCart_single _ f pb.w pb
  have hh : t.comp (algebraMap F L) = s := rfl
  let r' := (r.reindex d.symm).along hf hh
  obtain ⟨hW', hF'⟩ := geometric_frame_filtrations r M hW hF hf hh
  refine ⟨_, inferInstance, inferInstance, r', M, σ, b.reindex d.symm, g, hg, hgf, hW', hF',
    ?_, ?_, hsucc⟩
  · intro j
    rw [Module.Basis.reindex_apply, hb]
    simp only [r', Cell.Frames.along_b, Cell.Frames.reindex_b, Module.Basis.reindex_apply]
  · intro τ
    rw [hσ]
    ext ⟨u,i⟩ ⟨v,j⟩
    cases u
    cases v
    rw [blockDiagonal'_apply_eq, hmatrix]
    simp only [LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
      Module.Basis.repr_reindex_apply]
    rfl

end SectionConjecture.Standard

end
