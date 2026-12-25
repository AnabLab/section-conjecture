import SectionConjecture.Standard.LatticeLevels
import SectionConjecture.Standard.FiniteLocalDuality
import SectionConjecture.Standard.LocalCohomologyTwo
import SectionConjecture.PartI.LocalCycloH2

/-!
# Local Tate duality in degree two for a `G_L`-stable lattice

Let `L` be a nonarchimedean local field of characteristic zero and `A : G_L → GL_d(ℤ_p)` a
continuous representation on `T = ℤ_p^d`, for any prime `p`. Write `χ` for the cyclotomic
character. At each level, `(ℤ/p^n)^d` and the twisted dual `(ℤ/p^n)^d`, on which `g` acts by
`χ(g) · A(g⁻¹)ᵀ`, are in perfect duality into `μ_{p^n}` (`pair`). So finite local Tate duality
(`nonempty_continuousCohomology_two_addEquiv_of_finite`) identifies `H²(G_L, T/p^n)` with the
character group of the invariants of the twisted dual level.

When `ℚ_p^d` has no nonzero vector fixed by all the `χ(g) · A(g⁻¹)ᵀ`, that is `H⁰(G_L, V^*(1)) = 0`
for `V = T ⊗ ℚ_p`, one power of `p` kills all these invariants
(`exists_pow_smul_eq_zero_of_isInvariant`), hence all the `H²(G_L, T/p^n)`, hence `H²(G_L, T)`
(`eq_zero_of_reduceCohomology_eq_zero`), and `H²(G_L, V) = 0`
(`subsingleton_continuousCohomology_two_of_isInvariant`).

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2.
* U. Jannsen, *Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245, §2–3.
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, Corollary 2.3.
-/

noncomputable section

namespace SectionConjecture.Standard.LatticeLevels

open CategoryTheory TauCeti TauCeti.ContCohomology Topology Matrix

variable {L : Type} [Field L] (p : ℕ) [Fact p.Prime]

/-- The `p`-adic cyclotomic character of `G_L`. -/
def cyclo (L : Type) [Field L] : Field.absoluteGaloisGroup L →* ℤ_[p]ˣ where
  toFun g := cyclotomicCharacter (AlgebraicClosure L) p (AlgEquiv.toRingEquiv g)
  map_one' := map_one (cyclotomicCharacter (AlgebraicClosure L) p)
  map_mul' _ _ := map_mul (cyclotomicCharacter (AlgebraicClosure L) p) _ _

theorem cyclo_apply (g : Field.absoluteGaloisGroup L) :
    cyclo p L g = cyclotomicCharacter (AlgebraicClosure L) p (AlgEquiv.toRingEquiv g) :=
  rfl

variable [CharZero L]

theorem neZero_natCast_prime : NeZero (p : L) :=
  ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩

/-- `G_L` acts on `μ_{p^n}` through the cyclotomic character mod `p^n`. -/
theorem muRep_ρ_eq_nsmul (n : ℕ) (g : Field.absoluteGaloisGroup L) (y : muRep L (p ^ n)) :
    (muRep L (p ^ n)).ρ g y = (PadicInt.toZModPow n (cyclo p L g : ℤ_[p])).val • y := by
  have := neZero_natCast_prime (L := L) p
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  refine (muRep_ρ_apply g y).trans ?_
  change _ = ((((@Additive.toMul (rootsOfUnity (p ^ n) (AlgebraicClosure L)) y) ^
    (PadicInt.toZModPow n (cyclo p L g : ℤ_[p])).val : rootsOfUnity (p ^ n) (AlgebraicClosure L)) :
      (AlgebraicClosure L)ˣ) : AlgebraicClosure L)
  rw [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
  have hy : (((@Additive.toMul (rootsOfUnity (p ^ n) (AlgebraicClosure L)) y :
      (AlgebraicClosure L)ˣ) : AlgebraicClosure L)) ^ p ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1
      (@Additive.toMul (rootsOfUnity (p ^ n) (AlgebraicClosure L)) y).2, Units.val_one]
  exact cyclotomicCharacter.spec p (AlgEquiv.toRingEquiv g) _ hy

theorem exists_isPrimitiveRoot (n : ℕ) :
    ∃ ζ : AlgebraicClosure L, IsPrimitiveRoot ζ (p ^ n) :=
  have := neZero_natCast_prime (L := L) p
  HasEnoughRootsOfUnity.exists_primitiveRoot _ _

/-- A primitive `p^n`-th root of unity of `L̄`. -/
def zeta (L : Type) [Field L] [CharZero L] (n : ℕ) : rootsOfUnity (p ^ n) (AlgebraicClosure L) :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  (exists_isPrimitiveRoot (L := L) p n).choose_spec.toRootsOfUnity

theorem isPrimitiveRoot_zeta (n : ℕ) :
    IsPrimitiveRoot (((zeta p L n : (AlgebraicClosure L)ˣ) : AlgebraicClosure L)) (p ^ n) :=
  (exists_isPrimitiveRoot (L := L) p n).choose_spec

theorem ofMul_zeta_pow (n : ℕ) : ((p ^ n : ℕ) : ℤ) • Additive.ofMul (zeta p L n) = 0 := by
  rw [natCast_zsmul, ← ofMul_pow]
  apply Additive.toMul.injective
  exact Subtype.ext (Units.ext (by
    rw [toMul_ofMul, SubgroupClass.coe_pow, Units.val_pow_eq_pow_val,
      (isPrimitiveRoot_zeta (L := L) p n).pow_eq_one]
    rfl))

/-- `ℤ/p^n ≅ μ_{p^n}`, `k ↦ ζ^k`, for the primitive root `zeta`. -/
def muOfZMod (L : Type) [Field L] [CharZero L] (n : ℕ) : ZMod (p ^ n) →+ MuCoeff L (p ^ n) :=
  ZMod.lift (p ^ n) ⟨zmultiplesHom _ (Additive.ofMul (zeta p L n)), by
    rw [zmultiplesHom_apply]
    exact_mod_cast ofMul_zeta_pow (L := L) p n⟩

theorem muOfZMod_natCast (n m : ℕ) :
    muOfZMod p L n m = m • Additive.ofMul (zeta p L n) := by
  have h := ZMod.lift_coe (p ^ n) ⟨zmultiplesHom _ (Additive.ofMul (zeta p L n)), by
    rw [zmultiplesHom_apply]
    exact_mod_cast ofMul_zeta_pow (L := L) p n⟩ (m : ℤ)
  rw [Int.cast_natCast] at h
  rw [muOfZMod, h]
  exact natCast_zsmul _ _

theorem muOfZMod_injective (n : ℕ) : Function.Injective (muOfZMod p L n) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  rw [injective_iff_map_eq_zero]
  intro k hk
  rw [← ZMod.natCast_zmod_val k, muOfZMod_natCast] at hk
  rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]
  refine (isPrimitiveRoot_zeta (L := L) p n).dvd_of_pow_eq_one _ ?_
  have h := congrArg (fun y : MuCoeff L (p ^ n) ↦
    (((Additive.toMul y : rootsOfUnity (p ^ n) (AlgebraicClosure L)) :
      (AlgebraicClosure L)ˣ) : AlgebraicClosure L)) hk
  simpa [toMul_nsmul] using h

theorem muOfZMod_mul (n : ℕ) (c k : ZMod (p ^ n)) :
    muOfZMod p L n (c * k) = c.val • muOfZMod p L n k := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [← nsmul_eq_mul, map_nsmul]

variable {p} {d : ℕ} (A : Field.absoluteGaloisGroup L →ₜ* Matrix (Fin d) (Fin d) ℤ_[p])

/-- **The pairing `(ℤ/p^n)^d × (ℤ/p^n)^d → μ_{p^n}`**, `(t, w) ↦ ζ^{∑ tᵢ wᵢ}`, between a level
and its twisted dual. -/
def pair (n : ℕ) : TopPairing (levelRep A n) (dualRep A (cyclo p L) n) (muRep L (p ^ n)) where
  bil := LinearMap.mk₂ ℤ (fun t w ↦ muOfZMod p L n
      ((t : Fin d → ZMod (p ^ n)) ⬝ᵥ (w : Fin d → ZMod (p ^ n))))
    (fun t t' w ↦ (congrArg (muOfZMod p L n)
      (add_dotProduct (t : Fin d → ZMod (p ^ n)) t' w)).trans (map_add _ _ _))
    (fun c t w ↦ (congrArg (muOfZMod p L n)
      (smul_dotProduct c (t : Fin d → ZMod (p ^ n)) w)).trans (map_zsmul _ _ _))
    (fun t w w' ↦ (congrArg (muOfZMod p L n)
      (dotProduct_add (t : Fin d → ZMod (p ^ n)) w w')).trans (map_add _ _ _))
    (fun c t w ↦ (congrArg (muOfZMod p L n)
      (dotProduct_smul c (t : Fin d → ZMod (p ^ n)) w)).trans (map_zsmul _ _ _))
  cont := continuous_of_discreteTopology
  equivariant g t w := by
    change muOfZMod p L n ((levelMat A n g *ᵥ (t : Fin d → ZMod (p ^ n))) ⬝ᵥ
      (dualMat A (cyclo p L) n g *ᵥ (w : Fin d → ZMod (p ^ n)))) = _
    refine (congrArg (muOfZMod p L n) (dotProduct_dualMat A (cyclo p L) n g t w)).trans ?_
    rw [muOfZMod_mul, muRep_ρ_eq_nsmul]
    rfl

theorem pair_left (n : ℕ) (t : levelRep A n) (ht : ∀ w, (pair A n).bil t w = 0) : t = 0 := by
  have key (i : Fin d) : (t : Fin d → ZMod (p ^ n)) i = 0 := by
    have h := ht (show (dualRep A (cyclo p L) n).V from Pi.single i 1)
    change muOfZMod p L n ((t : Fin d → ZMod (p ^ n)) ⬝ᵥ Pi.single i 1) = 0 at h
    have e : (t : Fin d → ZMod (p ^ n)) ⬝ᵥ Pi.single i 1 = (t : Fin d → ZMod (p ^ n)) i :=
      (dotProduct_single _ _ _).trans (mul_one _)
    exact muOfZMod_injective p n (((congrArg (muOfZMod p L n) e).symm.trans h).trans
      (map_zero _).symm)
  exact funext key

theorem pair_right (n : ℕ) (w : dualRep A (cyclo p L) n) (hw : ∀ t, (pair A n).bil t w = 0) :
    w = 0 := by
  have key (i : Fin d) : (w : Fin d → ZMod (p ^ n)) i = 0 := by
    have h := hw (show (levelRep A n).V from Pi.single i 1)
    change muOfZMod p L n (Pi.single i 1 ⬝ᵥ (w : Fin d → ZMod (p ^ n))) = 0 at h
    have e : Pi.single i 1 ⬝ᵥ (w : Fin d → ZMod (p ^ n)) = (w : Fin d → ZMod (p ^ n)) i :=
      (single_dotProduct _ _ _).trans (one_mul _)
    exact muOfZMod_injective p n (((congrArg (muOfZMod p L n) e).symm.trans h).trans
      (map_zero _).symm)
  exact funext key

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- **Finite local duality bounds `H²` of the levels.** If `p^a` kills the invariants of all the
twisted dual levels, it kills `H²(G_L, (ℤ/p^n)^d)` for all `n`, which is the character group of
those invariants (`nonempty_continuousCohomology_two_addEquiv_of_finite`). -/
theorem pow_smul_continuousCohomology_two_levelRep {a : ℕ}
    (ha : ∀ (n : ℕ) (w : DualLevel A (cyclo p L) n),
      (∀ g : Field.absoluteGaloisGroup L, g • w = w) → p ^ a • w = 0) (n : ℕ)
    (y : continuousCohomology 2 (levelRep A n)) : p ^ a • y = 0 := by
  have : NeZero ((p ^ n : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)⟩
  have : Finite (levelRep A n).V := inferInstanceAs (Finite (Level A n))
  have : Finite (dualRep A (cyclo p L) n).V := inferInstanceAs (Finite (DualLevel A (cyclo p L) n))
  obtain ⟨E⟩ := nonempty_continuousCohomology_two_addEquiv_of_finite (n := p ^ n)
    (CohomologyLimit.isSmoothDiscrete (isFiniteDiscreteRep_levelRep A n)) (pair A n)
    (pair_left A n) (pair_right A n)
  apply E.injective
  rw [map_nsmul, map_zero]
  refine AddMonoidHom.ext fun z ↦ ?_
  rw [AddMonoidHom.nsmul_apply, ← map_nsmul, AddMonoidHom.zero_apply]
  suffices hz : p ^ a • z = 0 by rw [hz, map_zero]
  let e₀ := (ContinuousCohomology.zeroIso (dualRep A (cyclo p L) n)).hom
  apply (ConcreteCategory.bijective_of_isIso e₀).injective
  rw [map_zero]
  let t : (dualRep A (cyclo p L) n).ρ.invariants := e₀ z
  have ht : p ^ a • (t.1 : DualLevel A (cyclo p L) n) = 0 := ha n t.1 fun g ↦ t.property g
  have h1 : e₀ (p ^ a • z) = p ^ a • t := map_nsmul e₀.hom _ _
  rw [h1]
  exact Subtype.ext ht

/-- Local `H¹` of the levels is finite. -/
theorem finite_continuousCohomology_one_levelRep (n : ℕ) :
    Finite (continuousCohomology 1 (levelRep A n)) := by
  have : NeZero ((p ^ n : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)⟩
  have hs := CohomologyLimit.isSmoothDiscrete (isFiniteDiscreteRep_levelRep A n)
  have := hs.discreteTopology
  have := hs.continuousSMul
  have : Finite (levelRep A n).V := inferInstanceAs (Finite (Level A n))
  refine finite_continuousCohomology_of_zmod (n := p ^ n) (levelRep A n) (fun x ↦ ?_) 1
    fun B hB _ ↦ ClassFieldTheory.finite_continuousCohomology_of_le_one (NeZero.ne _) B hB le_rfl
  refine funext fun i ↦ ?_
  change (p ^ n) • (x : Fin d → ZMod (p ^ n)) i = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- **`H²(G_L, V) = 0` when `H⁰(G_L, V^*(1)) = 0`, in coordinates.** Let `b` be a basis of a
continuous `ℚ_p`-representation `W` of `G_L` in which `G_L` acts by integral matrices. If no
nonzero vector of `ℚ_p^d` is fixed by all the matrices `χ(g) · A(g⁻¹)ᵀ`, then `H²(G_L, W) = 0`. -/
theorem subsingleton_continuousCohomology_two_of_isInvariant
    {W : TopRep ℚ_[p] (Field.absoluteGaloisGroup L)} [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    (b : Module.Basis (Fin d) ℚ_[p] W.V)
    (hb : ∀ g i j, ‖mat b g i j‖ ≤ 1) (hc : Continuous fun x : _ × W.V ↦ W.ρ x.1 x.2)
    (hker : ∀ v : Fin d → ℚ_[p], (∀ g, ((cyclo p L g : ℤ_[p]) : ℚ_[p]) •
      (mat b g⁻¹)ᵀ *ᵥ v = v) → v = 0) :
    Subsingleton (continuousCohomology 2 W) := by
  have : CompactSpace (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
  obtain ⟨a, ha⟩ := exists_pow_smul_eq_zero_of_isInvariant (intMat b hb hc) (cyclo p L) hker
  refine subsingleton_continuousCohomology_of_nsmul_eq_zero b hb hc 2
    (pow_ne_zero a (Fact.out : p.Prime).ne_zero) fun x ↦ ?_
  refine eq_zero_of_reduceCohomology_eq_zero _ (finite_continuousCohomology_one_levelRep _) _
    fun n ↦ ?_
  rw [map_nsmul]
  exact pow_smul_continuousCohomology_two_levelRep _ ha n _

variable (p) in
/-- **Local Tate duality in degree two, with `ℚ_p`-coefficients.** Let `W` be a finite
dimensional continuous `ℚ_p`-representation of `G_L`. If every linear form `f` on `W` with
`f(g v) = χ(g) f(v)` vanishes, that is `H⁰(G_L, W^*(1)) = 0`, then `H²(G_L, W) = 0`. -/
theorem subsingleton_continuousCohomology_two_of_hom_cyclo_eq_zero
    (W : TopRep.{0} ℚ_[p] (Field.absoluteGaloisGroup L)) [FiniteDimensional ℚ_[p] W.V]
    [T2Space W.V] (hc : Continuous fun x : _ × W.V ↦ W.ρ x.1 x.2)
    (h0 : ∀ f : W.V →ₗ[ℚ_[p]] ℚ_[p], (∀ g v, f (W.ρ g v) = ((cyclo p L g : ℤ_[p]) : ℚ_[p]) * f v) →
      f = 0) :
    Subsingleton (continuousCohomology 2 W) := by
  have : CompactSpace (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
  obtain ⟨b, hb⟩ := exists_basis_norm_mat_le_one W hc
  refine subsingleton_continuousCohomology_two_of_isInvariant b hb hc fun v hv ↦ ?_
  -- `v` defines a linear form `f` with `f(g w) = χ(g) f(w)`
  let f : W.V →ₗ[ℚ_[p]] ℚ_[p] :=
    { toFun w := v ⬝ᵥ ⇑(b.repr w)
      map_add' w w' := by simp [dotProduct_add]
      map_smul' c w := by simp [dotProduct_smul] }
  have hf (g : Field.absoluteGaloisGroup L) (w : W.V) :
      f (W.ρ g w) = ((cyclo p L g : ℤ_[p]) : ℚ_[p]) * f w := by
    change v ⬝ᵥ ⇑(b.repr (W.ρ g w)) = _ * (v ⬝ᵥ ⇑(b.repr w))
    rw [← mat_mulVec_repr, dotProduct_mulVec, ← mulVec_transpose]
    have h1 := hv g⁻¹
    rw [inv_inv] at h1
    have h2 : (mat b g)ᵀ *ᵥ v = ((cyclo p L g : ℤ_[p]) : ℚ_[p]) • v := by
      conv_rhs => rw [← h1]
      rw [smul_smul, ← PadicInt.coe_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, PadicInt.coe_one, one_smul]
    rw [h2, smul_dotProduct, smul_eq_mul]
  have hf0 := h0 f hf
  funext j
  have h1 := congrArg (fun φ : W.V →ₗ[ℚ_[p]] ℚ_[p] ↦ φ (b j)) hf0
  simpa [f, Finsupp.single_eq_pi_single] using h1

end SectionConjecture.Standard.LatticeLevels
