import SectionConjecture.Curves.PointDifference

/-!
# Degree-zero divisor classes

The group `Pic⁰(F/K)` of degree-zero divisors of `F/K` modulo principal divisors. When `F/K`
has a rational place it is the group of `K`-points of the Jacobian. Draft Cor 9.4
(`cor:full`) deduces the injectivity of the point map from Kummer theory and the finite
generation of this group (Mordell–Weil).

* `Divisor.principals`: the principal divisors `div x`, `x ∈ Fˣ`.
* `Divisor.degZero`, `Divisor.Pic0`: degree-zero divisors and their classes.
* `eq_zero_of_forall_exists_nsmul_eq`: in a finitely generated abelian group, an element
  divisible by every `N ≥ 1` is zero.
* `Divisor.mem_principals_of_forall_exists_sub_nsmul_mem`: hence, if `Pic⁰(F/K)` is finitely
  generated, a degree-zero divisor whose class is divisible by every `N ≥ 1` is principal.
-/

noncomputable section

/-- **An element divisible by every `N ≥ 1` in a finitely generated abelian group is zero.**
Write the group as `ℤⁿ × T` with `T` finite. The coordinates in `ℤⁿ` are divisible by every
`N`, and `T` is killed by `|T|`. -/
theorem eq_zero_of_forall_exists_nsmul_eq {G : Type*} [AddCommGroup G] [AddGroup.FG G] (x : G)
    (h : ∀ N : ℕ, 0 < N → ∃ y : G, N • y = x) : x = 0 := by
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  rw [← f.map_eq_zero_iff]
  refine Prod.ext ?_ ?_
  · ext j
    have hdiv : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ (f x).1 j := fun N hN => by
      obtain ⟨z, hz⟩ := h N hN
      refine ⟨(f z).1 j, ?_⟩
      rw [← hz, map_nsmul, Prod.smul_fst, Finsupp.smul_apply, nsmul_eq_mul]
    have := hdiv ((f x).1 j).natAbs.succ (Nat.succ_pos _)
    rw [Prod.fst_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by rw [Int.natAbs_natCast]; omega)
  · have hM : 0 < ∏ i, p i ^ e i :=
      Finset.prod_pos fun i _ => pow_pos (hp i).pos _
    obtain ⟨y, rfl⟩ := h _ hM
    rw [map_nsmul, Prod.smul_snd, Prod.snd_zero]
    ext i
    rw [DFinsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, DirectSum.zero_apply]
    have : ((∏ i, p i ^ e i : ℕ) : ZMod (p i ^ e i)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [this, zero_mul]

namespace SectionConjecture

variable (K F : Type) [Field K] [Field F] [Algebra K F]

namespace Divisor

/-- The principal divisors `div x = ∑_P ord_P(x) P` of `x ∈ Fˣ`. -/
def principals : AddSubgroup (Divisor K F) where
  carrier := {D | ∃ x : F, x ≠ 0 ∧ ∀ P, D P = P.ord x}
  zero_mem' := ⟨1, one_ne_zero, fun P => by simp [Place.ord_one]⟩
  add_mem' := by
    rintro D E ⟨x, hx, hD⟩ ⟨y, hy, hE⟩
    exact ⟨x * y, mul_ne_zero hx hy, fun P => by
      rw [Finsupp.add_apply, hD, hE, P.ord_mul hx hy]⟩
  neg_mem' := by
    rintro D ⟨x, hx, hD⟩
    exact ⟨x⁻¹, inv_ne_zero hx, fun P => by rw [Finsupp.neg_apply, hD, P.ord_inv hx]⟩

/-- The degree, as a homomorphism `Div(F/K) → ℤ`. -/
def degHom : Divisor K F →+ ℤ where
  toFun := deg
  map_zero' := Finsupp.sum_zero_index
  map_add' := deg_add

/-- Divisors of degree zero. -/
def degZero : AddSubgroup (Divisor K F) := (degHom K F).ker

/-- `Pic⁰(F/K)`: degree-zero divisors modulo principal divisors. -/
abbrev Pic0 : Type := degZero K F ⧸ (principals K F).addSubgroupOf (degZero K F)

variable {K F}

@[simp]
theorem degHom_apply (D : Divisor K F) : degHom K F D = D.deg := rfl

theorem mem_degZero_iff {D : Divisor K F} : D ∈ degZero K F ↔ D.deg = 0 := Iff.rfl

theorem mem_principals_iff {D : Divisor K F} :
    D ∈ principals K F ↔ ∃ x : F, x ≠ 0 ∧ ∀ P, D P = P.ord x := Iff.rfl

theorem deg_of_mem_principals [NumberField K] (hF : IsCurveFunctionField K F) {D : Divisor K F}
    (hD : D ∈ principals K F) : D.deg = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Belyi.CurveField.IsCurveField F := isCurveField hF
  obtain ⟨x, -, hx⟩ := hD
  have : D = principal x := Finsupp.ext fun P => by rw [hx, principal_apply]
  rw [this, deg_principal]

/-- **Divisible degree-zero classes are principal** when `Pic⁰(F/K)` is finitely generated:
if for every `N ≥ 1` some `D - N E` is principal, then `D` is principal. -/
theorem mem_principals_of_forall_exists_sub_nsmul_mem [NumberField K]
    (hF : IsCurveFunctionField K F) (hfg : AddGroup.FG (Pic0 K F)) {D : Divisor K F}
    (hD : D.deg = 0) (h : ∀ N : ℕ, 0 < N → ∃ E : Divisor K F, D - N • E ∈ principals K F) :
    D ∈ principals K F := by
  have key := eq_zero_of_forall_exists_nsmul_eq
    (QuotientAddGroup.mk (s := (principals K F).addSubgroupOf (degZero K F)) ⟨D, hD⟩)
    fun N hN => by
      obtain ⟨E, hE⟩ := h N hN
      have hdeg := deg_of_mem_principals hF hE
      have hEdeg : E.deg = 0 := by
        have h1 : (D - N • E).deg = D.deg - N * E.deg := by
          rw [← degHom_apply, map_sub, map_nsmul, degHom_apply, degHom_apply, nsmul_eq_mul]
        rw [h1, hD, zero_sub, neg_eq_zero] at hdeg
        exact (mul_eq_zero.mp hdeg).resolve_left (by exact_mod_cast hN.ne')
      refine ⟨QuotientAddGroup.mk ⟨E, hEdeg⟩, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have : -(N • E) + D = D - N • E := by abel
      simpa [this] using hE
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at key
  exact key

end Divisor

end SectionConjecture
