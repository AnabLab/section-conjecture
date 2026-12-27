import SectionConjecture.Curves.Hurwitz

/-!
# Specialization of division algebras at the places of a function field

Let `D` be a finite-dimensional division algebra over `k`. If `D ⊗_k κ(P)` is a domain for a
place `P` of `F/k`, then so is `D ⊗_k F` (`isDomain_tensor_of_residueField`): after scaling,
two zero divisors of `D ⊗_k F` reduce to nonzero elements of `D ⊗_k κ(P)`. If the dimension of
`D` is `ℓ²` and `ℓ` does not divide `[κ : k]`, then `D ⊗_k κ` is a domain, by a dimension count
(`isDomain_tensor_of_not_dvd_finrank`). Hence a division algebra of prime degree `ℓ` that does
not stay a domain over `F` forces `ℓ` to divide the degree of every place, and of every divisor
(`dvd_deg_of_not_isDomain_tensor`).

This is the elementary half of the theorem of Roquette and Lichtenbaum (S. Lichtenbaum, *Duality
theorems for curves over p-adic fields*, Invent. Math. 7 (1969), Theorem 3), valid over every
field of characteristic zero: the order of a class in the relative Brauer group of a curve divides
the index.
-/

open scoped TensorProduct

namespace SectionConjecture.Standard.BrauerSpecialization

section Finrank

variable {k : Type*} [Field k]

/-- A division algebra of dimension `ℓ²`, `ℓ` prime, stays a domain over a finite extension of
degree prime to `ℓ`: the left annihilator of a zero divisor is a vector space over both `D` and
`κ`, so its dimension over `κ` is divisible by `ℓ²`. -/
theorem isDomain_tensor_of_not_dvd_finrank (D : Type*) [DivisionRing D] [Algebra k D]
    [FiniteDimensional k D] {ℓ : ℕ} (hℓ : ℓ.Prime) (hD : Module.finrank k D = ℓ ^ 2)
    (κ : Type*) [Field κ] [Algebra k κ] [FiniteDimensional k κ]
    (h : ¬ ℓ ∣ Module.finrank k κ) : IsDomain (κ ⊗[k] D) := by
  have : Nontrivial (κ ⊗[k] D) := inferInstance
  have : NoZeroDivisors (κ ⊗[k] D) := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra! hne
    obtain ⟨hx, hy⟩ := hne
    -- the left annihilator of `y`, over `κ` and over `D`
    let I : Submodule κ (κ ⊗[k] D) := LinearMap.ker (LinearMap.mulRight κ y)
    let : Module D (κ ⊗[k] D) :=
      Module.compHom _ (Algebra.TensorProduct.includeRight : D →ₐ[k] κ ⊗[k] D).toRingHom
    have hsmul (d : D) (z : κ ⊗[k] D) : d • z = ((1 : κ) ⊗ₜ[k] d) * z := rfl
    have : IsScalarTower k D (κ ⊗[k] D) := ⟨fun a d z => by
      rw [hsmul, hsmul, TensorProduct.tmul_smul, smul_mul_assoc]⟩
    let J : Submodule D (κ ⊗[k] D) :=
      { carrier := {z | z * y = 0}
        zero_mem' := zero_mul y
        add_mem' := fun {a b} ha hb => by
          change (a + b) * y = 0
          rw [add_mul, show a * y = 0 from ha, show b * y = 0 from hb, add_zero]
        smul_mem' := fun d z hz => by
          change (d • z) * y = 0
          rw [hsmul, mul_assoc, show z * y = 0 from hz, mul_zero] }
    have hIJ : Module.finrank k I = Module.finrank k J :=
      LinearEquiv.finrank_eq
        { toFun := fun z => ⟨z.1, z.2⟩
          invFun := fun z => ⟨z.1, z.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have h1 : Module.finrank k κ * Module.finrank κ I = ℓ ^ 2 * Module.finrank D J := by
      rw [Module.finrank_mul_finrank, hIJ, ← hD, Module.finrank_mul_finrank]
    have hdvd : ℓ ^ 2 ∣ Module.finrank κ I :=
      (((Nat.Prime.coprime_iff_not_dvd hℓ).mpr h).pow_left 2).dvd_of_dvd_mul_left ⟨_, h1⟩
    have hpos : 0 < Module.finrank κ I :=
      have : Nontrivial I := ⟨⟨⟨x, hxy⟩, 0, fun h0 => hx (congrArg Subtype.val h0)⟩⟩
      Module.finrank_pos
    have hlt : Module.finrank κ I < ℓ ^ 2 := by
      have htot : Module.finrank κ (κ ⊗[k] D) = ℓ ^ 2 := by
        rw [Module.finrank_baseChange, hD]
      rw [← htot]
      refine Submodule.finrank_lt fun htop => hy ?_
      have h1 : (1 : κ ⊗[k] D) ∈ I := htop ▸ Submodule.mem_top
      have h2 : (1 : κ ⊗[k] D) * y = 0 := h1
      rwa [one_mul] at h2
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
  exact NoZeroDivisors.to_isDomain _

end Finrank

section Specialization

open IsLocalRing

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A nonzero element of `F ⊗ D` can be scaled into `O ⊗ D`, `O` a valuation ring of `F`, so
that its reduction in `κ ⊗ D` is nonzero. -/
theorem exists_smul_eq_map (D : Type*) [Ring D] [Algebra k D] [FiniteDimensional k D]
    (O : ValuationSubring F) [Algebra k O] [IsScalarTower k O F] {κ : Type*} [Field κ]
    [Algebra k κ] (r : O →ₐ[k] κ) {x : F ⊗[k] D} (hx : x ≠ 0) :
    ∃ (c : F) (z : O ⊗[k] D),
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k O F) (AlgHom.id k D) z = c • x ∧
      Algebra.TensorProduct.map r (AlgHom.id k D) z ≠ 0 := by
  classical
  let b := Module.finBasis k D
  let B := Algebra.TensorProduct.basis F b
  obtain ⟨i₀, hi₀⟩ : ∃ i, B.repr x i ≠ 0 := by
    by_contra! h
    exact hx (B.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => O.valuation (B.repr x i)) ⟨i₀, Finset.mem_univ _⟩
  have hi0 : B.repr x i ≠ 0 := fun h0 => hi₀ (by
    have := hi i₀ (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff] at this
    exact O.valuation.zero_iff.mp this)
  have hO (j) : (B.repr x i)⁻¹ * B.repr x j ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hi j (Finset.mem_univ _)) zero_le
  refine ⟨(B.repr x i)⁻¹, ∑ j, (⟨_, hO j⟩ : O) ⊗ₜ[k] b j, ?_, fun h0 => ?_⟩
  · refine Eq.trans ?_ (congrArg _ (B.sum_repr x))
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.map_tmul, smul_smul, Algebra.TensorProduct.basis_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  · let Bκ := Algebra.TensorProduct.basis κ b
    have h1 : Algebra.TensorProduct.map r (AlgHom.id k D)
        (∑ j, (⟨_, hO j⟩ : O) ⊗ₜ[k] b j) = ∑ j, r ⟨_, hO j⟩ • Bκ j := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.basis_apply,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    rw [h1] at h0
    have h2 := Fintype.linearIndependent_iff.mp Bκ.linearIndependent _ h0 i
    have h3 : (⟨_, hO i⟩ : O) = 1 := Subtype.ext (inv_mul_cancel₀ hi0)
    rw [h3, map_one] at h2
    exact one_ne_zero h2

/-- If `κ ⊗ D` is a domain for a quotient field `κ` of a valuation ring of `F` over `k`, then
`F ⊗ D` is a domain. -/
theorem isDomain_tensor_of_residue (D : Type*) [Ring D] [Nontrivial D] [Algebra k D]
    [FiniteDimensional k D] (O : ValuationSubring F) [Algebra k O] [IsScalarTower k O F]
    {κ : Type*} [Field κ] [Algebra k κ] (r : O →ₐ[k] κ) [IsDomain (κ ⊗[k] D)] :
    IsDomain (F ⊗[k] D) := by
  have : NoZeroDivisors (F ⊗[k] D) := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra! hne
    obtain ⟨c, z, hz, hz0⟩ := exists_smul_eq_map D O r hne.1
    obtain ⟨c', z', hz', hz0'⟩ := exists_smul_eq_map D O r hne.2
    have hinj : Function.Injective
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k O F) (AlgHom.id k D)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := D)
        (IsScalarTower.toAlgHom k O F).toLinearMap Subtype.val_injective
    have hzz : z * z' = 0 := hinj (by
      rw [map_mul, hz, hz', smul_mul_smul_comm, hxy, smul_zero, map_zero])
    exact mul_ne_zero hz0 hz0' (by rw [← map_mul, hzz, map_zero])
  exact NoZeroDivisors.to_isDomain _

end Specialization

section Curve

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- **The order of a class of `Br(F/k)` divides the degree of every place**, for a class of prime
order `ℓ` given by a central division algebra `D` of degree `ℓ`. -/
theorem dvd_degree_of_not_isDomain_tensor [CharZero k] (hF : IsCurveFunctionField k F)
    (D : Type*) [DivisionRing D] [Algebra k D] [FiniteDimensional k D] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hD : Module.finrank k D = ℓ ^ 2) (h : ¬ IsDomain (D ⊗[k] F)) (P : Place k F) :
    ℓ ∣ P.degree := by
  have := hF.isFunctionField
  by_contra hP
  rw [P.degree_eq_deg_toWC] at hP
  have : FiniteDimensional k (P.toWC).ResidueField := inferInstance
  have := isDomain_tensor_of_not_dvd_finrank D hℓ hD (P.toWC).ResidueField hP
  let : Algebra k (P.toWC).1 := (P.toWC).baseHom.toAlgebra
  have : IsScalarTower k (P.toWC).1 F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := isDomain_tensor_of_residue D (P.toWC).1
    (⟨(P.toWC).residue, fun _ => rfl⟩ : (P.toWC).1 →ₐ[k] (P.toWC).ResidueField)
  exact h (Algebra.TensorProduct.comm k D F).toMulEquiv.isDomain

/-- A division algebra of prime degree `ℓ` over `k` that is no domain over the function field of
a curve forces `ℓ` to divide the degree of every divisor, hence the index of the curve. -/
theorem dvd_deg_of_not_isDomain_tensor [CharZero k] (hF : IsCurveFunctionField k F)
    (D : Type*) [DivisionRing D] [Algebra k D] [FiniteDimensional k D] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hD : Module.finrank k D = ℓ ^ 2) (h : ¬ IsDomain (D ⊗[k] F)) (A : Divisor k F) :
    (ℓ : ℤ) ∣ A.deg :=
  Finset.dvd_sum fun P _ => Dvd.dvd.mul_left
    (Int.natCast_dvd_natCast.mpr (dvd_degree_of_not_isDomain_tensor hF D hℓ hD h P)) _

end Curve

end SectionConjecture.Standard.BrauerSpecialization
