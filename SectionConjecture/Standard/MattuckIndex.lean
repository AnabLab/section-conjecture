import SectionConjecture.Standard.MattuckRank
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The order of `A(L)/n` for an abelian variety over a `p`-adic field

By Mattuck's theorem `A(L) ≅ F × ℤ_p^{g [L : ℚ_p]}` with `F` finite, so
`|A(L)/n| = |A(L)[n]| · p^{g [L : ℚ_p] v_p(n)}` (`card_point_quotient_nsmul`).
-/

namespace SectionConjecture.Standard

open Module SAV

/-- On `F × ℤ_p^r` with `F` finite, multiplication by `n` has cokernel of order
`|F[n]| · p^{r v_p(n)}`. -/
theorem index_range_nsmul_finite_prod_padicInt (p : ℕ) [Fact p.Prime] {F : Type*} [AddCommGroup F]
    [Finite F] (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := F × (Fin r → ℤ_[p])) n).range.index =
      Nat.card {x : F × (Fin r → ℤ_[p]) // n • x = 0} * p ^ (r * padicValNat p n) := by
  have h1 : (nsmulAddMonoidHom (α := F × (Fin r → ℤ_[p])) n).range =
      (nsmulAddMonoidHom (α := F) n).range.prod
        (AddSubgroup.pi Set.univ fun _ : Fin r ↦ (nsmulAddMonoidHom (α := ℤ_[p]) n).range) := by
    ext ⟨x, y⟩
    simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_prod,
      AddSubgroup.mem_pi, Set.mem_univ, true_implies, Prod.exists, Prod.smul_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, rfl, rfl⟩
      exact ⟨⟨a, rfl⟩, fun i ↦ ⟨b i, rfl⟩⟩
    · rintro ⟨⟨a, rfl⟩, h⟩
      choose b hb using h
      exact ⟨a, b, rfl, funext hb⟩
  have h2 : (nsmulAddMonoidHom (α := ℤ_[p]) n).range.index = p ^ padicValNat p n := by
    have h3 : (nsmulAddMonoidHom (α := ℤ_[p]) n).range =
        (Ideal.span {(n : ℤ_[p])}).toAddSubgroup := by
      ext x
      rw [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton]
      simp only [nsmulAddMonoidHom_apply, nsmul_eq_mul, dvd_def, eq_comm]
    have hn' : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [h3]
    refine (PadicInt.natCard_quotient_span hn').trans ?_
    rw [PadicInt.valuation_natCast]
  have h4 : (nsmulAddMonoidHom (α := F) n).range.index = Nat.card {x : F // n • x = 0} := by
    have h5 := AddSubgroup.card_mul_index (nsmulAddMonoidHom (α := F) n).ker
    rw [AddSubgroup.index_ker] at h5
    have h6 := AddSubgroup.card_mul_index (nsmulAddMonoidHom (α := F) n).range
    have h7 : 0 < Nat.card (nsmulAddMonoidHom (α := F) n).range := Nat.card_pos
    have h8 : Nat.card {x : F // n • x = 0} = Nat.card (nsmulAddMonoidHom (α := F) n).ker := rfl
    rw [h8]
    refine Nat.eq_of_mul_eq_mul_left h7 (h6.trans ?_)
    rw [← h5, mul_comm]
  have h9 : Nat.card {x : F × (Fin r → ℤ_[p]) // n • x = 0} = Nat.card {x : F // n • x = 0} := by
    refine Nat.card_congr ⟨fun x ↦ ⟨x.1.1, congrArg Prod.fst x.2⟩,
      fun x ↦ ⟨(x.1, 0), Prod.ext x.2 (smul_zero n)⟩, fun x ↦ ?_, fun x ↦ rfl⟩
    have h10 : x.1.2 = 0 :=
      (smul_eq_zero.mp (congrArg Prod.snd x.2 : n • x.1.2 = 0)).resolve_left hn
    exact Subtype.ext (Prod.ext rfl h10.symm)
  rw [h1, AddSubgroup.index_prod, AddSubgroup.index_pi, h4, h9]
  simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm r]

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] (A : AbVar k) (L : Type) [Field L]
  [Algebra k L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]

/-- For an abelian variety `A` and a finite extension `L` of `ℚ_p`,
`|A(L)/n| = |A(L)[n]| · p^{g [L : ℚ_p] v_p(n)}`. -/
theorem card_point_quotient_nsmul {n : ℕ} (hn : n ≠ 0) :
    Nat.card (A.Point L ⧸ (nsmulAddMonoidHom (α := A.Point L) n).range) =
      Nat.card {x : A.Point L // n • x = 0} *
        p ^ (A.dimNat * finrank ℚ_[p] L * padicValNat p n) := by
  obtain ⟨F, _, _, ⟨e⟩⟩ := exists_addEquiv_point_finite_prod_padicInt p A L
  have h1 := index_range_nsmul_finite_prod_padicInt p (F := F) (A.dimNat * finrank ℚ_[p] L) hn
  have h2 : (nsmulAddMonoidHom (α := A.Point L) n).range =
      (nsmulAddMonoidHom (α := F × (Fin (A.dimNat * finrank ℚ_[p] L) → ℤ_[p])) n).range.comap
        e.toAddMonoidHom := by
    ext x
    simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_comap]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e y, (map_nsmul e n y).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, e.injective ?_⟩
      rw [map_nsmul, e.apply_symm_apply]
      exact hy
  have h3 : Nat.card {x : A.Point L // n • x = 0} =
      Nat.card {x : F × (Fin (A.dimNat * finrank ℚ_[p] L) → ℤ_[p]) // n • x = 0} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun x ↦ by
      change n • x = 0 ↔ n • e x = 0
      rw [← map_nsmul, e.map_eq_zero_iff])
  rw [h3, ← h1]
  change AddSubgroup.index _ = _
  rw [h2]
  exact AddSubgroup.index_comap_of_surjective _ e.surjective

end SectionConjecture.Standard
