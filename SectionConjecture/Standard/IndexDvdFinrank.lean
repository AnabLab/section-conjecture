import SectionConjecture.Curves.TauCetiPlaces
import SectionConjecture.Standard.BrauerResidueSplitting
import TauCeti.Algebra.CentralSimple.Index

/-!
# The index of a constant algebra and the degrees of the points of a curve

A central simple algebra `C` over a field `k` has index `d` if it is a matrix algebra over a
central division algebra of dimension `d²`. The index divides the degree of every finite splitting
field (`index_dvd_finrank`). So if `K` is the function field of a curve over `k`, and the class of
`K ⊗ C` vanishes at every closed point of the curve, then the index of `C` divides the degree of
every closed point (`index_dvd_degree`).
-/

open IsLocalRing TauCeti TauCeti.BrauerGroup
open scoped TensorProduct

namespace SectionConjecture.Standard

/-- The index of a central division algebra divides the degree of every splitting field: if
`F ⊗ D ≅ M_m(F)`, then `F^m` is a vector space over `D`. -/
theorem deg_dvd_finrank_of_divisionRing {k F : Type*} [Field k] [Field F] [Algebra k F]
    {D : Type*} [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D] [FiniteDimensional k D]
    (h : TauCeti.Algebra.IsSplittingField k D F) :
    TauCeti.Algebra.deg k D ∣ Module.finrank k F := by
  by_cases hF : Module.Finite k F
  swap
  · rw [Module.finrank_of_not_finite hF]
    exact dvd_zero _
  obtain ⟨φ⟩ := h.nonempty_algEquiv_matrix_deg
  set d := TauCeti.Algebra.deg k D with hd
  have hd0 : 0 < d := TauCeti.Algebra.deg_pos k D
  let V := Fin d → F
  let f : D →+* Module.End F V :=
    ((Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) F ≃ₐ[F] Module.End F V) : _ →+* _).comp
      ((φ : F ⊗[k] D →+* Matrix (Fin d) (Fin d) F).comp
        (Algebra.TensorProduct.includeRight : D →ₐ[k] F ⊗[k] D).toRingHom)
  let _ : Module D V := Module.compHom V f
  have hf (a : D) (v : V) : a • v = f a v := rfl
  have hfk (c : k) (a : D) : f (c • a) = algebraMap k F c • f a := by
    change Matrix.toLinAlgEquiv' (φ (1 ⊗ₜ (c • a))) = _ • Matrix.toLinAlgEquiv' (φ (1 ⊗ₜ a))
    rw [TensorProduct.tmul_smul, ← algebraMap_smul F, map_smul, map_smul]
  have : IsScalarTower k D V := ⟨fun c a v ↦ by
    rw [hf, hf, hfk, LinearMap.smul_apply, algebraMap_smul]⟩
  have h1 := Module.finrank_mul_finrank k D V
  have h2 : Module.finrank k V = d * Module.finrank k F := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [h2, ← TauCeti.Algebra.deg_sq k D, ← hd, sq, mul_assoc] at h1
  exact ⟨_, (Nat.eq_of_mul_eq_mul_left hd0 h1).symm⟩

/-- **The index divides the degree of every splitting field.** (If `F/k` is infinite, its degree is
`0` by convention.) See P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*,
§4.5, where the index is shown to divide the degrees of the finite separable splitting fields. -/
theorem index_dvd_finrank {k F C : Type} [Field k] [Field F] [Algebra k F] [Ring C] [Algebra k C]
    [FiniteDimensional k C] [Algebra.IsCentral k C] [IsSimpleRing C]
    (h : TauCeti.Algebra.IsSplittingField k C F) :
    TauCeti.Algebra.index k C ∣ Module.finrank k F := by
  obtain ⟨n, _, D, _, _, _, _, -, ⟨e⟩⟩ :=
    TauCeti.IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing k C
  rw [TauCeti.Algebra.index_eq_deg_of_algEquiv_matrix e]
  apply deg_dvd_finrank_of_divisionRing
  have h1 := (TauCeti.Algebra.isSplittingField_baseChange_self_iff k _ F).mpr
    (h.of_algEquiv _ _ _ e)
  rw [← mk_eq_one_iff_isSplittingField] at h1
  have h2 : mk (CSA.of F (F ⊗[k] Matrix (Fin n) (Fin n) D)) = mk (CSA.of F (F ⊗[k] D)) :=
    (mk_eq_mk_of_algEquiv (B := CSA.matrix (CSA.of F (F ⊗[k] D)) n)
      (TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv k F (Fin n) D)).trans (mk_matrix _ n)
  rw [h2, mk_eq_one_iff_isSplittingField] at h1
  exact (TauCeti.Algebra.isSplittingField_baseChange_self_iff k _ F).mp h1

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- **The index of a constant algebra that is trivial at a point divides the degree of the point.**
Let `P` be a closed point of a curve over `k` with function field `K`, with valuation ring `O`, and
let `B` be an Azumaya algebra over `O` with generic fibre `A` and closed fibre a matrix algebra. If
`A` is Brauer equivalent to `K ⊗ C` for a central simple `k`-algebra `C`, then the index of `C`
divides the degree of `P`. -/
theorem index_dvd_degree (C : Type) [Ring C] [Algebra k C] [FiniteDimensional k C]
    [Algebra.IsCentral k C] [IsSimpleRing C] (A : Type) [Ring A] [Algebra K A]
    [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    (h : mk (CSA.of K (K ⊗[k] C)) = mk (CSA.of K A)) (P : Place k K)
    (hP : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → O ≠ ⊤ →
      ∃ (B : Type) (_ : Ring B) (_ : Algebra O B) (n : ℕ), IsAzumaya O B ∧
        Nonempty (K ⊗[O] B ≃ₐ[K] A) ∧
        Nonempty (ResidueField O ⊗[O] B ≃ₐ[ResidueField O]
          Matrix (Fin n) (Fin n) (ResidueField O))) :
    TauCeti.Algebra.index k C ∣ P.degree := by
  let Q : TauCeti.Place k K := Place.tauCetiEquiv AlgEquiv.refl P
  obtain ⟨B, _, _, n, _, ⟨e⟩, ⟨e'⟩⟩ := hP Q.integers Q.algebraMap_mem_integers Q.integers_ne_top
  have h1 := index_dvd_finrank (isSplittingField_residueField (O := Q.integers) A e e' C h)
  rw [← Place.degree_tauCetiEquiv AlgEquiv.refl P, TauCeti.Place.degree_eq_finrank]
  exact h1

end SectionConjecture.Standard
