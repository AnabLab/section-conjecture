import SectionConjecture.Foundations.FundamentalInequality
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# The decomposition group surjects onto the residue automorphisms

Let `L / F` be a Galois extension, possibly infinite, and `w` a valuation subring of `L`.
Every ring automorphism `φ` of `κ(w)` that fixes the image of `F ∩ w` is induced by some
`ρ ∈ Gal(L/F)` with `ρ w = w` (`exists_galois_residue_eq`; N. Bourbaki, *Commutative Algebra*,
Chapter V, §2, no. 2, Theorem 2 and no. 3, Proposition 6).

Proof: let `V = w ∩ F` and `B` the integral closure of `V` in `L`, on which `Gal(L/F)` acts with
fixed ring `V`. Mathlib's `Ideal.Quotient.stabilizerHom_surjective_of_profinite` lifts `φ`,
transported to `B / 𝔐_w` by the isomorphism `B / 𝔐_w ≅ κ(w)`
(`FundamentalInequality.exists_residue_closureMap_eq`), to some `ρ` stabilizing `𝔐_w = 𝔪_w ∩ B`.
Since `w` is determined by `𝔐_w` (`FundamentalInequality.le_of_closureIdeal_eq`), `ρ w = w`.
-/

namespace SectionConjecture.Standard

open IsLocalRing FundamentalInequality
open scoped Pointwise

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [IsGalois F L]

/-- **The decomposition group surjects onto the residue automorphisms** (N. Bourbaki,
*Commutative Algebra*, Chapter V, §2, no. 2, Theorem 2 and no. 3, Proposition 6). For `L / F`
Galois and `w` a valuation subring of `L`, a ring automorphism `φ` of `κ(w)` fixing the residues
of the elements of `F ∩ w` is induced by some `ρ ∈ Gal(L/F)` stabilizing `w`. -/
theorem exists_galois_residue_eq (w : ValuationSubring L)
    (φ : ResidueField w ≃+* ResidueField w)
    (hφ : ∀ (a : F) (ha : algebraMap F L a ∈ w),
      φ (residue w ⟨algebraMap F L a, ha⟩) = residue w ⟨algebraMap F L a, ha⟩) :
    ∃ ρ : Gal(L/F), (∀ x, ρ x ∈ w ↔ x ∈ w) ∧
      ∀ (x : L) (hx : x ∈ w) (hρx : ρ x ∈ w), residue w ⟨ρ x, hρx⟩ = φ (residue w ⟨x, hx⟩) := by
  set V := w.comap (algebraMap F L)
  let _ : Algebra V L := ((algebraMap F L).comp V.subtype).toAlgebra
  have : IsScalarTower V F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hw : w.comap (algebraMap F L) = V := rfl
  have : SMulCommClass Gal(L/F) V L := ⟨fun g a x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, AlgEquiv.smul_def, AlgEquiv.smul_def, map_mul,
      IsScalarTower.algebraMap_apply V F L, AlgEquiv.commutes]⟩
  let B := integralClosure V L
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul Gal(L/F) B := continuousSMul_iff_stabilizer_isOpen.mpr fun b ↦ by
    convert stabilizer_isOpen_of_isIntegral (K := F) (b : L) using 2
    ext g
    simp only [MulAction.mem_stabilizer_iff]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  have : Algebra.IsInvariant V B Gal(L/F) := ⟨fun b hb ↦ by
    have hfix : ∀ g : Gal(L/F), g (b : L) = b := fun g ↦ congrArg Subtype.val (hb g)
    obtain ⟨c, hc⟩ := (InfiniteGalois.mem_bot_iff_fixed (b : L)).mpr hfix
    have hint : IsIntegral V c := by
      have hb2 := b.2
      rw [← hc] at hb2
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom V F L)
        (algebraMap F L).injective).mp hb2
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    exact ⟨a, Subtype.ext (by rw [← hc]; rfl)⟩⟩
  set Q := closureIdeal hw
  have hQ : Q.IsMaximal := isMaximal_closureIdeal hw
  have : Q.LiesOver (maximalIdeal V) := ⟨by
    ext a
    rw [Ideal.under, Ideal.mem_comap, mem_closureIdeal, ← ValuationSubring.coe_mem_nonunits_iff]
    change _ ↔ algebraMap F L a ∈ w.nonunits
    rw [← mem_nonunits_comap, hw]⟩
  -- the isomorphism `B / Q ≅ κ(w)`
  set f : B →+* ResidueField w := (residue w).comp (closureMap hw)
  have hfs : Function.Surjective f := fun r ↦ exists_residue_closureMap_eq hw r
  have hker : Q = RingHom.ker f := by
    rw [← RingHom.comap_ker, IsLocalRing.ker_residue]
  set e : (B ⧸ Q) ≃+* ResidueField w :=
    (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hfs)
  have he (b : B) : e (Ideal.Quotient.mk Q b) = f b := rfl
  let σ : (B ⧸ Q) ≃ₐ[V ⧸ maximalIdeal V] (B ⧸ Q) :=
    AlgEquiv.ofRingEquiv (f := e.trans (φ.trans e.symm)) (by
      rintro ⟨a⟩
      change e.symm (φ (e (Ideal.Quotient.mk Q (algebraMap V B a)))) =
        Ideal.Quotient.mk Q (algebraMap V B a)
      rw [he]
      exact (RingEquiv.symm_apply_eq e).mpr (hφ (a : F) a.2))
  obtain ⟨⟨ρ, hρQ⟩, hρ⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(L/F)) (maximalIdeal V) Q σ
  have hρf (b : B) : f (ρ • b) = φ (f b) := by
    have h := congrArg (fun g ↦ e (g (Ideal.Quotient.mk Q b))) hρ
    simp only [Ideal.Quotient.stabilizerHom_apply] at h
    change e (Ideal.Quotient.mk Q (ρ • b)) = e (σ (Ideal.Quotient.mk Q b)) at h
    rw [← he, h]
    change e (e.symm (φ (e (Ideal.Quotient.mk Q b)))) = _
    rw [RingEquiv.apply_symm_apply, he]
  have hρQ' : ρ • Q = Q := MulAction.mem_stabilizer_iff.mp hρQ
  have hQρ (b : B) : ρ • b ∈ Q ↔ b ∈ Q := by
    have h := Ideal.smul_mem_pointwise_smul_iff (a := ρ) (S := Q) (x := b)
    rwa [hρQ'] at h
  -- `w` is determined by `Q`, so `ρ⁻¹ w = w`
  set w' := w.comap (ρ : L →+* L)
  have hnu (y : L) : y ∈ w'.nonunits ↔ ρ y ∈ w.nonunits := by
    simp only [ValuationSubring.mem_nonunits_iff_or, map_eq_zero]
    change _ ∨ ¬ ρ y⁻¹ ∈ w ↔ _
    rw [map_inv₀]
  have hw' : w'.comap (algebraMap F L) = V := by
    ext a
    simp only [ValuationSubring.mem_comap]
    change ρ (algebraMap F L a) ∈ w ↔ _
    rw [AlgEquiv.commutes]
    exact Iff.rfl
  have hQ' : closureIdeal hw' = Q := by
    ext b
    rw [mem_closureIdeal, mem_closureIdeal, hnu]
    exact (mem_closureIdeal hw (ρ • b)).symm.trans ((hQρ b).trans (mem_closureIdeal hw b))
  have hww' : w' = w :=
    le_antisymm (le_of_closureIdeal_eq hw' hw hQ') (le_of_closureIdeal_eq hw hw' hQ'.symm)
  have hmem (x : L) : ρ x ∈ w ↔ x ∈ w := by
    change x ∈ w' ↔ _
    rw [hww']
  have hnu' (y : L) : ρ y ∈ w.nonunits ↔ y ∈ w.nonunits := by
    rw [← hnu, hww']
  refine ⟨ρ, hmem, fun x hx hρx ↦ ?_⟩
  obtain ⟨b₀, hb₀⟩ := exists_residue_closureMap_eq hw (residue w ⟨x, hx⟩)
  change f b₀ = _ at hb₀
  rw [← hb₀, ← hρf]
  have h₀ : (⟨x, hx⟩ : w) - closureMap hw b₀ ∈ maximalIdeal w := Ideal.Quotient.eq.mp hb₀.symm
  refine Ideal.Quotient.eq.mpr ?_
  rw [← ValuationSubring.coe_mem_nonunits_iff] at h₀ ⊢
  change ρ x - ρ (b₀ : L) ∈ w.nonunits
  rw [← map_sub, hnu']
  exact h₀
omit [IsGalois F L] in
/-- An automorphism of `L` over `F` stabilizing `w` lies in the decomposition group of `w` over
any subfield `K` of `F`. -/
theorem restrictScalars_mem_decompositionSubgroup (K : Type*) [Field K] [Algebra K F]
    [Algebra K L] [IsScalarTower K F L] {w : ValuationSubring L} {ρ : Gal(L/F)}
    (hρ : ∀ x, ρ x ∈ w ↔ x ∈ w) : ρ.restrictScalars K ∈ w.decompositionSubgroup K := by
  refine MulAction.mem_stabilizer_iff.mpr ?_
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← hρ]
  change ρ (ρ.symm x) ∈ w ↔ _
  rw [AlgEquiv.apply_symm_apply]

end SectionConjecture.Standard
