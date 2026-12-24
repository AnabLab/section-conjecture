import SectionConjecture.AbelianVarieties.GoodReductionGalois

/-!
# The noncentral factors in Lemma 4.1

In draft §4, `splitlocal.tex` l.146–155 and l.175–191, the noncentral Jacobians of the row
covers come from a fixed finite list. On the geometric special fibre of the good model,
multiplication by a fixed power of `p` factors through a product drawn from this list.
At the geometric point this forces the Tate module to vanish. On general test rings,
compatibility with the kernels of change of scalars allows one to transfer the uniform
Frobenius bound from the list to the model.
-/

noncomputable section

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory TauCeti
open scoped MonObj

/-- If multiplication by `p ^ a` factors through a product with trivial `p`-torsion, the
Tate module has rank zero. This applies to the factorization on geometric special fibre points
in draft §4, `splitlocal.tex` l.175–182. -/
theorem finrank_tateModule_eq_zero_of_factorization {G : Type*} [AddCommGroup G]
    {I : Type*} {H : I → Type*} [∀ i, AddCommGroup (H i)] (p : ℕ) [Fact p.Prime]
    (a : ℕ) (u : G →+ ∀ i, H i) (v : (∀ i, H i) →+ G)
    (hcomp : ∀ x, v (u x) = p ^ a • x) (hfree : ∀ i (x : H i), p • x = 0 → x = 0) :
    Module.finrank ℤ_[p] (TateModule p G) = 0 := by
  have hpow (i : I) (x : H i) (n : ℕ) (hx : p ^ n • x = 0) : x = 0 := by
    induction n with
    | zero => simpa only [pow_zero, one_nsmul] using hx
    | succ n ih =>
      apply ih
      apply hfree i
      simpa only [pow_succ', mul_smul] using hx
  have : Subsingleton (TateModule p G) := by
    refine subsingleton_of_forall_eq 0 fun t ↦ TateModule.ext fun n ↦ Subtype.ext ?_
    let x := TateModule.proj (n + a) t
    have hu : u x.val = 0 := by
      have hx := congrArg u (AddSubgroup.torsionBy.nsmul_iff.mp x.property)
      rw [map_nsmul, map_zero] at hx
      funext i
      apply hpow i _ (n + a)
      simpa only [Pi.smul_apply, Pi.zero_apply] using congrFun hx i
    rw [map_zero]
    change (TateModule.proj n t : G) = 0
    rw [TateModule.coe_proj_eq_pow_nsmul t n a, ← hcomp, hu, map_zero]
  exact Module.finrank_zero_of_subsingleton

variable {K : Type} [Field K] {A : SAV.AbVar K} {O : ValuationSubring K}

/-- The product factorization on the geometric special fibre (`splitlocal.tex` l.175–182).
The number of factors and their multiplicities can vary with the model. We retain only
the consequence of naturality that the maps to each factor preserve kernels of changes
of scalars, including powers of Frobenius on nonreduced test rings. -/
def HasSpecialFactorization (𝒜 : A.GoodModel O) (p a : ℕ) {t : ℕ}
    (Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField O))) : Prop :=
  ∃ (r : ℕ) (l : Fin r → Fin t),
    ∀ (R : Type) [CommRing R] (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R),
      ∃ (u : 𝒜.PointOf (f.comp (specialGeometric O)) →+
          (∀ i, Additive (specOver f ⟶ (Y (l i)).sch)))
        (v : (∀ i, Additive (specOver f ⟶ (Y (l i)).sch)) →+
          𝒜.PointOf (f.comp (specialGeometric O))),
        (∀ x, v (u x) = p ^ a • x) ∧
        ∀ (g : R →+* R) x, 𝒜.pointMap g rfl x = 0 →
          ∀ i, Additive.ofMul (specOverMap g rfl ≫ (u x i).toMul) = 0

/-- The noncentral factors have trivial geometric `p`-torsion. Thus the product
factorization in Lemma 4.1 (`splitlocal.tex` l.175–182) implies `p`-rank zero. -/
theorem HasSpecialFactorization.pRank_eq_zero {𝒜 : A.GoodModel O} {p a t : ℕ} [Fact p.Prime]
    {Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField O))}
    (h : HasSpecialFactorization 𝒜 p a Y)
    (hY : ∀ i (x : (Y i).Point (AlgebraicClosure (IsLocalRing.ResidueField O))),
      p • x = 0 → x = 0) : 𝒜.pRank p = 0 := by
  obtain ⟨r, l, hu⟩ := h
  obtain ⟨u, v, huv, -⟩ := hu _ (RingHom.id _)
  exact finrank_tateModule_eq_zero_of_factorization p a u v huv fun i ↦ hY (l i)

end SectionConjecture.SplitLocal
