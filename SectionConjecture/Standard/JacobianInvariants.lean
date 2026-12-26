import SectionConjecture.Standard.KummerLocalization
import SectionConjecture.Standard.MattuckIndex
import SectionConjecture.Standard.TateRank

/-!
# Invariant points of an abelian variety over a `p`-adic field modulo `n`

For an abelian variety `A` of dimension `g` over a field `k` of characteristic zero with algebraic
closure `K̄`, the group `A(K̄)` is a discrete module over `Gal(K̄/k)` (`pointAction`) with
invariants `A(k)` (`pointEquivFixed`). If `k` is finite over `ℚ_p`, then by Mattuck's theorem
`|A(k)/n|² = |A(k)[n]|² · p^{[k : ℚ_p] v_p(|A(K̄)[n]|)}` (`card_fixedPoints_quotient_nsmul`). By
Tate's local Euler characteristic formula this says that `A(k)/n` has half the size of
`H¹(k, A(K̄)[n])`.
-/

noncomputable section

namespace SectionConjecture.Standard

open Module SAV

variable {k : Type} [Field k] [CharZero k] (A : AbVar k) (Kb : Type) [Field Kb] [Algebra k Kb]

omit [CharZero k] in
/-- `Gal(K̄/k)` acts on the points over `K̄`. -/
@[implicit_reducible]
def pointAction : DistribMulAction Gal(Kb/k) (A.Point Kb) where
  smul σ x := A.map σ.toAlgHom x
  one_smul x := A.map_id x
  mul_smul σ τ x := A.map_comp σ.toAlgHom τ.toAlgHom x
  smul_zero σ := map_zero (A.map σ.toAlgHom)
  smul_add σ := map_add (A.map σ.toAlgHom)

variable [IsAlgClosure k Kb]

attribute [local instance] pointAction

/-- **Galois descent**: the invariant points over `K̄` are the points over `k`. -/
def pointEquivFixed : A.Point k ≃+ FixedPoints.addSubgroup Gal(Kb/k) (A.Point Kb) :=
  AddEquiv.ofBijective ((A.map (Algebra.ofId k Kb)).codRestrict
      (FixedPoints.addSubgroup Gal(Kb/k) (A.Point Kb)) fun x σ ↦ by
        change A.map σ.toAlgHom (A.map (Algebra.ofId k Kb) x) = _
        rw [← A.map_comp]
        congr 2
        exact AlgHom.ext σ.commutes) <| by
    refine ⟨fun x y h ↦ A.map_injective _ (congrArg Subtype.val h), fun y ↦ ?_⟩
    obtain ⟨z, hz⟩ := spec_descent_of_fixed (X := A.sch) (Algebra.ofId k Kb)
      (fun σ : Gal(Kb/k) ↦ σ.toAlgHom)
      (fun x ↦ (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) x).mpr)
      (Additive.toMul y.1) fun σ ↦ congrArg Additive.toMul (y.2 σ)
    exact ⟨Additive.ofMul z, Subtype.ext (congrArg Additive.ofMul hz)⟩

theorem card_torsionBy_point {n : ℕ} (hn : n ≠ 0) :
    Nat.card (AddSubgroup.torsionBy (A.Point Kb) (n : ℤ)) = n ^ (2 * A.dimNat) := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  rw [← card_torsion_eq A Kb (Nat.pos_of_ne_zero hn)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ AddSubgroup.torsionBy.nsmul_iff)

/-- For an abelian variety over a finite extension `k` of `ℚ_p`,
`|A(k)/n|² = |A(k)[n]|² · p^{[k : ℚ_p] v_p(|A(K̄)[n]|)}`. -/
theorem card_fixedPoints_quotient_nsmul (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] {n : ℕ} (hn : n ≠ 0) :
    Nat.card {x : FixedPoints.addSubgroup Gal(Kb/k) (A.Point Kb) // n • x = 0} ^ 2 *
        p ^ (finrank ℚ_[p] k *
          padicValNat p (Nat.card (AddSubgroup.torsionBy (A.Point Kb) (n : ℤ)))) =
      Nat.card (FixedPoints.addSubgroup Gal(Kb/k) (A.Point Kb) ⧸
        (nsmulAddMonoidHom (α := FixedPoints.addSubgroup Gal(Kb/k) (A.Point Kb)) n).range) ^ 2 := by
  let e := pointEquivFixed A Kb
  have h1 : Nat.card {x : FixedPoints.addSubgroup Gal(Kb/k) (A.Point Kb) // n • x = 0} =
      Nat.card {x : A.Point k // n • x = 0} :=
    Nat.card_congr (e.symm.toEquiv.subtypeEquiv fun x ↦ by
      change n • x = 0 ↔ n • e.symm x = 0
      rw [← map_nsmul, e.symm.map_eq_zero_iff])
  have h2 : Nat.card (FixedPoints.addSubgroup Gal(Kb/k) (A.Point Kb) ⧸
      (nsmulAddMonoidHom (α := FixedPoints.addSubgroup Gal(Kb/k) (A.Point Kb)) n).range) =
      Nat.card (A.Point k ⧸ (nsmulAddMonoidHom (α := A.Point k) n).range) := by
    refine Nat.card_congr (QuotientAddGroup.congr _ _ e.symm ?_).toEquiv
    ext x
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨e.symm y, (map_nsmul e.symm n y).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨n • e y, ⟨e y, rfl⟩, (map_nsmul e.symm n (e y)).trans (by rw [e.symm_apply_apply])⟩
  rw [h1, h2, card_point_quotient_nsmul p A k hn, card_torsionBy_point A Kb hn, padicValNat.pow,
    mul_pow, ← pow_mul]
  congr 2
  ring

end SectionConjecture.Standard
