import SectionConjecture.Standard.DecompositionResidue
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Two places on one valuation ring of a Galois extension are conjugate

Let `L / F` be Galois, possibly infinite, `w` a valuation subring of `L` and `r₁, r₂ : w → C`
two ring maps into a field whose kernels are the maximal ideal of `w`, that agree on `F ∩ w`.
Then `r₂ = r₁ ∘ ρ` for some `ρ` in the decomposition group of `w`
(`exists_mem_decompositionSubgroup_comp_eq`; N. Bourbaki, *Commutative Algebra*, Chapter V, §2,
no. 2, Theorem 2 and no. 3, Proposition 6, stated for places).

Proof: `r₁` and `r₂` factor through embeddings of `κ(w)` into `C`. They have the same image.
Indeed `κ(w)` consists of residues of elements `b` integral over `V = F ∩ w`
(`FundamentalInequality.exists_residue_closureMap_eq`), the minimal polynomial of `b` over `V`
splits in `L` with roots in `w`, and `r₂ b` is a root of its image under `r₁ = r₂` on `V`. So
`r₂ = r₁ ∘ φ` for an automorphism `φ` of `κ(w)` fixing the residues of `V`, and
`exists_galois_residue_eq` lifts `φ` to the decomposition group.
-/

noncomputable section

namespace SectionConjecture.Standard

open IsLocalRing FundamentalInequality Polynomial
open scoped Pointwise

variable {F L C : Type*} [Field F] [Field L] [Algebra F L] [Field C]

/-- A ring map from a valuation subring to a field is local if every element of nonzero image
has its inverse in the valuation subring. -/
theorem isLocalHom_of_inv_mem {w : ValuationSubring L} (r : w →+* C)
    (hr : ∀ z : w, r z ≠ 0 → (z : L)⁻¹ ∈ w) : IsLocalHom r := by
  refine ⟨fun z hz ↦ ?_⟩
  have h0 : r z ≠ 0 := hz.ne_zero
  have hz0 : (z : L) ≠ 0 := fun h ↦ h0 (by rw [show z = 0 from Subtype.ext h, map_zero])
  exact IsUnit.of_mul_eq_one ⟨_, hr z h0⟩ (Subtype.ext (mul_inv_cancel₀ hz0))

/-- For `L / F` normal, two ring maps `r₁, r₂` from a valuation subring `w` of `L` to a field,
agreeing on `F ∩ w`, with `r₂` killing the maximal ideal, satisfy `r₂ (w) ⊆ r₁ (w)`. -/
theorem exists_apply_eq_of_eq_on_base [Normal F L] (w : ValuationSubring L) (r₁ r₂ : w →+* C)
    [IsLocalHom r₂] (h : ∀ (a : F) (ha : algebraMap F L a ∈ w), r₁ ⟨_, ha⟩ = r₂ ⟨_, ha⟩)
    (z : w) : ∃ z' : w, r₁ z' = r₂ z := by
  set V := w.comap (algebraMap F L)
  let _ : Algebra V L := ((algebraMap F L).comp V.subtype).toAlgebra
  have : IsScalarTower V F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hw : w.comap (algebraMap F L) = V := rfl
  obtain ⟨b, hb⟩ := exists_residue_closureMap_eq hw (residue w z)
  have hr₂z : r₂ z = r₂ (closureMap hw b) := by
    rw [← ResidueField.lift_residue_apply r₂ z, ← hb, ResidueField.lift_residue_apply]
  rw [hr₂z]
  set p := minpoly V (b : L)
  have hpm : p.Monic := minpoly.monic b.2
  set P := p.map (algebraMap V L)
  have hP : P.Splits := by
    have h := Normal.splits (F := F) (K := L) inferInstance (b : L)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' F b.2, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq] at h
  have hroot (a : L) (ha : a ∈ P.roots) : a ∈ w := by
    have ha' := (mem_roots (hpm.map (algebraMap V L)).ne_zero).mp ha
    rw [IsRoot.def, eval_map] at ha'
    exact mem_of_isIntegral hw ⟨p, hpm, ha'⟩
  set m : Multiset w := P.roots.attach.map fun a ↦ ⟨a.1, hroot a.1 a.2⟩
  set q := p.map (toMap hw)
  have hq : q = (m.map fun a ↦ X - Polynomial.C a).prod := by
    apply Polynomial.map_injective w.subtype Subtype.val_injective
    have hcomp : w.subtype.comp (toMap hw) = algebraMap V L :=
      RingHom.ext fun a ↦ (algebraMap_V_apply a).symm
    rw [Polynomial.map_map, hcomp, Polynomial.map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    change P = _
    conv_lhs => rw [hP.eq_prod_roots_of_monic (hpm.map _)]
    congr 1
    conv_lhs => rw [← Multiset.attach_map_val P.roots, Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ ↦ ?_
    simp
  have hqb : eval (closureMap hw b) q = 0 := by
    apply Subtype.val_injective
    rw [eval_map]
    change w.subtype (eval₂ (toMap hw) (closureMap hw b) p) = w.subtype 0
    rw [hom_eval₂, map_zero]
    have hcomp : w.subtype.comp (toMap hw) = algebraMap V L :=
      RingHom.ext fun a ↦ (algebraMap_V_apply a).symm
    rw [hcomp]
    exact minpoly.aeval V (b : L)
  have hr : r₁.comp (toMap hw) = r₂.comp (toMap hw) :=
    RingHom.ext fun a ↦ h (a : F) ((toMap hw a).2)
  have h0 : eval (r₂ (closureMap hw b)) (q.map r₁) = 0 := by
    rw [Polynomial.map_map, hr, ← Polynomial.map_map, eval_map, eval₂_hom, hqb, map_zero]
  rw [hq, Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map,
    Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  obtain ⟨a, _, ha⟩ := h0
  refine ⟨a, ?_⟩
  simp only [Function.comp_apply, Polynomial.map_sub, map_X, Polynomial.map_C, eval_sub, eval_X,
    Polynomial.eval_C] at ha
  exact (sub_eq_zero.mp ha).symm

/-- **Two places on one valuation ring of a Galois extension are conjugate** (N. Bourbaki,
*Commutative Algebra*, Chapter V, §2, no. 2, Theorem 2 and no. 3, Proposition 6). For `L / F`
Galois and `w` a valuation subring of `L`, let `r₁, r₂ : w → C` be ring maps into a field whose
kernels are the maximal ideal of `w`, agreeing on `F ∩ w`. Then `r₁ ∘ ρ = r₂` for some `ρ` in
the decomposition group of `w`. -/
theorem exists_mem_decompositionSubgroup_comp_eq [IsGalois F L] (w : ValuationSubring L)
    (r₁ r₂ : w →+* C) (hr₁ : ∀ z : w, r₁ z ≠ 0 → (z : L)⁻¹ ∈ w)
    (hr₂ : ∀ z : w, r₂ z ≠ 0 → (z : L)⁻¹ ∈ w)
    (h : ∀ (a : F) (ha : algebraMap F L a ∈ w), r₁ ⟨_, ha⟩ = r₂ ⟨_, ha⟩) :
    ∃ ρ : w.decompositionSubgroup F, ∀ z : w, r₁ (ρ • z) = r₂ z := by
  have := isLocalHom_of_inv_mem r₁ hr₁
  have := isLocalHom_of_inv_mem r₂ hr₂
  set f₁ := ResidueField.lift r₁
  set f₂ := ResidueField.lift r₂
  have hf₁ (z : w) : f₁ (residue w z) = r₁ z := ResidueField.lift_residue_apply r₁ z
  have hf₂ (z : w) : f₂ (residue w z) = r₂ z := ResidueField.lift_residue_apply r₂ z
  have h₂₁ (x : ResidueField w) : ∃ y, f₁ y = f₂ x := by
    obtain ⟨z, rfl⟩ := residue_surjective x
    obtain ⟨z', hz'⟩ := exists_apply_eq_of_eq_on_base w r₁ r₂ h z
    exact ⟨residue w z', by rw [hf₁, hf₂, hz']⟩
  have h₁₂ (x : ResidueField w) : ∃ y, f₂ y = f₁ x := by
    obtain ⟨z, rfl⟩ := residue_surjective x
    obtain ⟨z', hz'⟩ := exists_apply_eq_of_eq_on_base w r₂ r₁ (fun a ha ↦ (h a ha).symm) z
    exact ⟨residue w z', by rw [hf₁, hf₂, hz']⟩
  choose ψ hψ using h₂₁
  let ψr : ResidueField w →+* ResidueField w :=
    { toFun := ψ
      map_one' := f₁.injective (by rw [hψ, map_one, map_one])
      map_mul' := fun x y ↦ f₁.injective (by rw [hψ, map_mul, map_mul, hψ, hψ])
      map_zero' := f₁.injective (by rw [hψ, map_zero, map_zero])
      map_add' := fun x y ↦ f₁.injective (by rw [hψ, map_add, map_add, hψ, hψ]) }
  have hbij : Function.Bijective ψr := by
    refine ⟨ψr.injective, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := h₁₂ y
    exact ⟨x, f₁.injective ((hψ x).trans hx)⟩
  let φ := RingEquiv.ofBijective ψr hbij
  have hφ (a : F) (ha : algebraMap F L a ∈ w) :
      φ (residue w ⟨algebraMap F L a, ha⟩) = residue w ⟨algebraMap F L a, ha⟩ := by
    apply f₁.injective
    change f₁ (ψ _) = _
    rw [hψ, hf₁, hf₂, h]
  obtain ⟨ρ, hρ, hρr⟩ := exists_galois_residue_eq w φ hφ
  have hmem : ρ ∈ w.decompositionSubgroup F := by
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← hρ]
    change ρ (ρ.symm x) ∈ w ↔ _
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨⟨ρ, hmem⟩, fun z ↦ ?_⟩
  have hz := hρr z z.2 ((hρ z).mpr z.2)
  rw [← hf₁, ← hf₂]
  change f₁ (residue w ⟨ρ z, (hρ z).mpr z.2⟩) = _
  rw [hz]
  exact hψ _

end SectionConjecture.Standard
