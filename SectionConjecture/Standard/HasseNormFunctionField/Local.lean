import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup
import SectionConjecture.Standard.HasseNormFunctionField.FactorSet

/-!
# Local splitting of a factor set

Tate, *Global class field theory*, §9.6. At a place use the image of
the decomposition group in the finite Galois group. A local cochain
only uses the restriction of an automorphism to the finite extension.
Its values may initially lie anywhere in the algebraic closure.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open IntermediateField

variable {K Λ : Type} [Field K] [Field Λ] [Algebra K Λ]
    {L : IntermediateField K Λ} [FiniteDimensional K L] [IsGalois K L]

/-- The restriction of the factor set to D is the coboundary of b.
Values outside the restriction image can be filled with one. -/
def FactorSet.SplitBy (f : FactorSet K L) (D : Subgroup Gal(Λ/K)) (b : Gal(L/K) → Λ) :
    Prop :=
  (∀ g, b g ≠ 0) ∧ ∀ g ∈ D, ∀ h ∈ D,
    b (g.restrictNormal L) * g (b (h.restrictNormal L)) =
      (f.val (g.restrictNormal L) (h.restrictNormal L) : Λ) * b ((g * h).restrictNormal L)

/-- If the only elements of a finite extension `M / F` fixed by `σ` lie in `F`, then the norm
of `x` is the product of the conjugates `σ ^ k x` for `k < orderOf σ`. -/
private lemma algebraMap_norm_eq_prod_pow_of_fixed {F M : Type*} [Field F] [Field M]
    [Algebra F M] [FiniteDimensional F M] (σ : Gal(M/F))
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap F M)) (x : M) :
    algebraMap F M (Algebra.norm F x) = ∏ k ∈ Finset.range (orderOf σ), (σ ^ k) x := by
  classical
  have hbot : fixedField (Subgroup.zpowers σ) = ⊥ := by
    refine eq_bot_iff.mpr fun y hy => mem_bot.mpr (hσ y ?_)
    exact (mem_fixedField_iff _ y).mp hy σ (Subgroup.mem_zpowers σ)
  have : IsGalois F M := IsGalois.of_fixedField_eq_bot F M
    (le_bot_iff.mp ((fixedField_le le_top).trans hbot.le))
  have htop : ∀ τ : Gal(M/F), τ ∈ Subgroup.zpowers σ := by
    rw [← fixingSubgroup_fixedField (Subgroup.zpowers σ), hbot, fixingSubgroup_bot]
    exact fun τ => Subgroup.mem_top τ
  rw [Algebra.norm_eq_prod_automorphisms, ← IsCyclic.image_range_orderOf htop,
    Finset.prod_image fun i hi j hj h =>
      pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h]

omit [FiniteDimensional K L] in
/-- An automorphism fixing `F` maps `F(L)` into itself. -/
private lemma apply_mem_adjoin_of_fixes {F : IntermediateField K Λ} {g : Gal(Λ/K)}
    (hg : ∀ y ∈ F, g y = y) {x : Λ} (hx : x ∈ adjoin F (L : Set Λ)) :
    g x ∈ adjoin F (L : Set Λ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    rw [← AlgEquiv.restrictNormal_apply L g ⟨y, hy⟩]
    exact subset_adjoin F (L : Set Λ) (Subtype.mem _)
  | algebraMap c =>
    rw [IntermediateField.algebraMap_apply, hg c c.2]
    exact IntermediateField.algebraMap_mem _ c
  | add y w _ _ hy hw => rw [map_add]; exact add_mem hy hw
  | inv y _ hy => rw [map_inv₀]; exact inv_mem hy
  | mul y w _ _ hy hw => rw [map_mul]; exact mul_mem hy hw

omit [FiniteDimensional K L] in
/-- Two automorphisms fixing `F` with the same restriction to `L` agree on `F(L)`. -/
private lemma apply_eq_of_restrictNormal_eq {F : IntermediateField K Λ} {g g' : Gal(Λ/K)}
    (hg : ∀ y ∈ F, g y = y) (hg' : ∀ y ∈ F, g' y = y)
    (h : g.restrictNormal L = g'.restrictNormal L) {x : Λ} (hx : x ∈ adjoin F (L : Set Λ)) :
    g x = g' x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    have := congrArg (fun φ : Gal(L/K) => (φ ⟨y, hy⟩ : Λ)) h
    simpa only [AlgEquiv.restrictNormal_apply] using this
  | algebraMap c => rw [IntermediateField.algebraMap_apply, hg c c.2, hg' c c.2]
  | add y w _ _ hy hw => rw [map_add, map_add, hy, hw]
  | inv y _ hy => rw [map_inv₀, map_inv₀, hy]
  | mul y w _ _ hy hw => rw [map_mul, map_mul, hy, hw]

omit [FiniteDimensional K L] in
/-- An element `g` of `D` restricts to an automorphism of `F(L)` over `F = fixedField D`. -/
private lemma exists_restrict_adjoin {D : Subgroup Gal(Λ/K)} {g : Gal(Λ/K)} (hg : g ∈ D) :
    ∃ σ : adjoin (fixedField D) (L : Set Λ) ≃ₐ[fixedField D] adjoin (fixedField D) (L : Set Λ),
      ∀ (k : ℕ) (x : adjoin (fixedField D) (L : Set Λ)), ((σ ^ k) x : Λ) = (g ^ k) x := by
  have hfix : ∀ g ∈ D, ∀ y ∈ fixedField D, g y = y := fun g hg y hy =>
    (mem_fixedField_iff D y).mp hy g hg
  refine ⟨{ toFun x := ⟨g x, apply_mem_adjoin_of_fixes (hfix g hg) x.2⟩
            invFun x := ⟨g.symm x, apply_mem_adjoin_of_fixes (hfix _ (D.inv_mem hg)) x.2⟩
            left_inv x := Subtype.ext (g.symm_apply_apply x)
            right_inv x := Subtype.ext (g.apply_symm_apply x)
            map_mul' x y := Subtype.ext (map_mul g (x : Λ) y)
            map_add' x y := Subtype.ext (map_add g (x : Λ) y)
            commutes' c := Subtype.ext (hfix g hg c c.2) }, fun k => ?_⟩
  induction k with
  | zero => exact fun x => by rw [pow_zero, pow_zero]; rfl
  | succ k ih =>
    intro x
    rw [pow_succ, AlgEquiv.mul_apply, ih, pow_succ, AlgEquiv.mul_apply]
    rfl

/-- A subgroup `H` of a group numbered by `u` is generated by `u.gen ^ m`, where
`m * d = orderOf u.gen` and `d` is the order of `u.gen ^ m`; the index of every element
of `H` is a multiple of `m`. -/
private lemma Numbering.exists_subgroup_gen {G : Type*} [Group G] (u : Numbering G)
    (H : Subgroup G) :
    ∃ m d : ℕ, 0 < m ∧ 0 < d ∧ m * d = orderOf u.gen ∧ orderOf (u.gen ^ m) = d ∧
      u.gen ^ m ∈ H ∧ ∀ h ∈ H, m ∣ u.index h := by
  have : Finite G := Finite.of_surjective (fun i : Fin (orderOf u.gen) => u.gen ^ (i : ℕ))
    fun g => ⟨⟨u.index g, u.lt g⟩, u.pow g⟩
  have hn : 0 < orderOf u.gen := (Nat.zero_le _).trans_lt (u.lt u.gen)
  have hG : orderOf u.gen = Nat.card G :=
    orderOf_eq_card_of_forall_mem_zpowers fun g =>
      ⟨u.index g, (zpow_natCast u.gen (u.index g)).trans (u.pow g)⟩
  have hdn : Nat.card H ∣ orderOf u.gen := hG ▸ Subgroup.card_subgroup_dvd_card H
  have hd : 0 < Nat.card H := Nat.card_pos
  have hmd : orderOf u.gen / Nat.card H * Nat.card H = orderOf u.gen := Nat.div_mul_cancel hdn
  have hdvd : ∀ h ∈ H, orderOf u.gen / Nat.card H ∣ u.index h := by
    intro h hh
    have h1 : h ^ Nat.card H = 1 := by
      simpa only [SubgroupClass.coe_pow, OneMemClass.coe_one] using
        congrArg Subtype.val (pow_card_eq_one' (x := (⟨h, hh⟩ : H)))
    have h2 : orderOf u.gen ∣ u.index h * Nat.card H :=
      orderOf_dvd_of_pow_eq_one (by rw [pow_mul, u.pow, h1])
    rw [← hmd] at h2
    exact Nat.dvd_of_mul_dvd_mul_right hd h2
  have hord : orderOf (u.gen ^ (orderOf u.gen / Nat.card H)) = Nat.card H :=
    orderOf_pow_orderOf_div hn.ne' hdn
  refine ⟨orderOf u.gen / Nat.card H, Nat.card H, Nat.div_pos (Nat.le_of_dvd hn hdn) hd, hd,
    hmd, hord, ?_, hdvd⟩
  have hle : H ≤ Subgroup.zpowers (u.gen ^ (orderOf u.gen / Nat.card H)) := fun h hh => by
    rw [← u.pow h, ← Nat.mul_div_cancel' (hdvd h hh), pow_mul]
    exact Subgroup.npow_mem_zpowers _ _
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hord])).ge
    (Subgroup.mem_zpowers _)

/-- Local cyclic norm calculation (Tate, *Global class field theory*, §9.6).
For the subgroup of order d in the cyclic group of order n, the generator
is the (n/d)-th power of the chosen generator. The restricted carry cocycle
is the carry cocycle for that subgroup. Use the successive partial products
of the conjugates of z to split it over the fixed field.
This needs further decomposition. -/
theorem Numbering.splitBy_of_norm (u : Numbering Gal(L/K)) {a : K} (ha : a ≠ 0)
    (D : Subgroup Gal(Λ/K)) (z : IntermediateField.adjoin (fixedField D) (L : Set Λ))
    (hz : Algebra.norm (fixedField D) z = algebraMap K (fixedField D) a) :
    ∃ b, (u.factor ha).SplitBy D b := by
  classical
  have hmul : ∀ g h : Gal(Λ/K),
      (g * h).restrictNormal L = g.restrictNormal L * h.restrictNormal L :=
    fun g h => map_mul (AlgEquiv.restrictNormalHom L) g h
  have hpow : ∀ (g : Gal(Λ/K)) (k : ℕ), (g ^ k).restrictNormal L = g.restrictNormal L ^ k :=
    fun g k => map_pow (AlgEquiv.restrictNormalHom L) g k
  have hone : (1 : Gal(Λ/K)).restrictNormal L = 1 := map_one (AlgEquiv.restrictNormalHom L)
  have hfix : ∀ g ∈ D, ∀ y ∈ fixedField D, g y = y := fun g hg y hy =>
    (mem_fixedField_iff D y).mp hy g hg
  have hagree : ∀ g ∈ D, ∀ g' ∈ D, g.restrictNormal L = g'.restrictNormal L →
      ∀ x ∈ adjoin (fixedField D) (L : Set Λ), g x = g' x :=
    fun g hg g' hg' h _ hx => apply_eq_of_restrictNormal_eq (hfix g hg) (hfix g' hg') h hx
  -- The image of `D` in `Gal(L/K)` is generated by `δ.restrictNormal L = u.gen ^ m`.
  obtain ⟨m, d, hm, hd, hmd, hord, hgenH, hdvdH⟩ :=
    u.exists_subgroup_gen (D.map (AlgEquiv.restrictNormalHom L))
  have hdvd : ∀ g ∈ D, m ∣ u.index (g.restrictNormal L) := fun g hg =>
    hdvdH _ (Subgroup.mem_map_of_mem _ hg)
  obtain ⟨δ, hδD, hδ⟩ := Subgroup.mem_map.mp hgenH
  replace hδ : δ.restrictNormal L = u.gen ^ m := hδ
  have hres : ∀ g ∈ D, ∀ i, u.index (g.restrictNormal L) = m * i →
      g.restrictNormal L = δ.restrictNormal L ^ i := fun g _ i hi => by
    rw [hδ, ← pow_mul, ← hi, u.pow]
  -- On `F(L)` an element of `D` acts as the corresponding power of `δ`.
  have hP : ∀ g ∈ D, ∀ i, g.restrictNormal L = δ.restrictNormal L ^ i →
      ∀ k, g ((δ ^ k) (z : Λ)) = (δ ^ (i + k)) (z : Λ) := by
    intro g hg i hgi k
    rw [← AlgEquiv.mul_apply]
    exact hagree _ (D.mul_mem hg (D.pow_mem hδD k)) _ (D.pow_mem hδD _)
      (by rw [hmul, hpow, hpow, pow_add, ← hgi]) _ z.2
  have hper : ∀ k, (δ ^ (d + k)) (z : Λ) = (δ ^ k) (z : Λ) := fun k =>
    hagree _ (D.pow_mem hδD _) _ (D.pow_mem hδD _)
      (by rw [hpow, hpow, pow_add, hδ, ← pow_mul, hmd, pow_orderOf_eq_one, one_mul]) _ z.2
  -- The partial products of the conjugates of `z`.
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Λ, ∀ N, c N = ∏ k ∈ Finset.range N, (δ ^ k) (z : Λ) :=
    ⟨_, fun _ => rfl⟩
  have hgc : ∀ g ∈ D, ∀ i, g.restrictNormal L = δ.restrictNormal L ^ i →
      ∀ j, c i * g (c j) = c (i + j) := by
    intro g hg i hgi j
    simp only [hc, Finset.prod_range_add, map_prod, hP g hg i hgi]
  have hcd : ∀ l, c (d + l) = c d * c l := by
    intro l
    simp only [hc, Finset.prod_range_add, hper]
  -- The norm of `z` is the product of its first `d` conjugates.
  have hnorm : c d = algebraMap K Λ a := by
    obtain ⟨σ', hσ'⟩ := exists_restrict_adjoin (L := L) hδD
    have : FiniteDimensional (fixedField D) (adjoin (fixedField D) (L : Set Λ)) :=
      Module.rank_lt_aleph0_iff.mp
        ((adjoin_rank_le_of_isAlgebraic_right (fixedField D) L).trans_lt
          (Module.rank_lt_aleph0 K L))
    have hfixσ : ∀ x, σ' x = x →
        x ∈ Set.range (algebraMap (fixedField D) (adjoin (fixedField D) (L : Set Λ))) := by
      intro x hx
      have hx' : δ (x : Λ) = x := by rw [← pow_one δ, ← hσ' 1 x, pow_one, hx]
      have hxk : ∀ k, (δ ^ k) (x : Λ) = x := by
        intro k
        induction k with
        | zero => rw [pow_zero, AlgEquiv.one_apply]
        | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hx', ih]
      refine ⟨⟨x, (mem_fixedField_iff D _).mpr fun g hg => ?_⟩, rfl⟩
      obtain ⟨i, hi⟩ := hdvd g hg
      rw [hagree g hg _ (D.pow_mem hδD i) ((hres g hg i hi).trans (hpow δ i).symm) x x.2, hxk]
    have hordσ : orderOf σ' = d := by
      rw [← hord, ← hδ, orderOf_eq_orderOf_iff]
      intro k
      constructor
      · intro h
        rw [← hpow, AlgEquiv.restrictNormal_eq_one_iff]
        intro y hy
        have := congrArg Subtype.val (AlgEquiv.ext_iff.mp h ⟨y, subset_adjoin _ _ hy⟩)
        rwa [hσ'] at this
      · intro h
        refine AlgEquiv.ext fun x => Subtype.ext ?_
        rw [hσ', AlgEquiv.one_apply]
        exact hagree _ (D.pow_mem hδD k) 1 D.one_mem (by rw [hpow, h, hone]) x x.2
    have key := congrArg (fun x : adjoin (fixedField D) (L : Set Λ) => (x : Λ))
      (algebraMap_norm_eq_prod_pow_of_fixed σ' hfixσ z)
    simp only [hz, hordσ, SubmonoidClass.coe_finsetProd, hσ'] at key
    rw [hc]
    exact key.symm
  have hz0 : (z : Λ) ≠ 0 := by
    intro h0
    apply (map_ne_zero (algebraMap K Λ)).mpr ha
    rw [← hnorm, hc]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hd) (by rw [pow_zero, AlgEquiv.one_apply, h0])
  have hc0 : ∀ N, c N ≠ 0 := fun N => by
    rw [hc]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (map_ne_zero _).mpr hz0
  refine ⟨fun h => c (u.index h / m), fun h => hc0 _, fun g hg h hh => ?_⟩
  obtain ⟨i, hi⟩ := hdvd g hg
  obtain ⟨j, hj⟩ := hdvd h hh
  obtain ⟨l, hl⟩ := hdvd (g * h) (D.mul_mem hg hh)
  have hadd := u.add_index (g.restrictNormal L) (h.restrictNormal L)
  rw [← hmul, hi, hj, hl, ← hmd] at hadd
  have hij : i + j = l + u.carry (g.restrictNormal L) (h.restrictNormal L) * d :=
    Nat.eq_of_mul_eq_mul_left hm (by rw [mul_add, mul_add, hadd]; ring)
  simp only [hi, hj, hl, Nat.mul_div_cancel_left _ hm]
  rw [hgc g hg i (hres g hg i hi) j]
  have hcarry : u.carry (g.restrictNormal L) (h.restrictNormal L) = 0 ∨
      u.carry (g.restrictNormal L) (h.restrictNormal L) = 1 := by
    unfold Numbering.carry; split <;> simp
  have hval : ((u.factor ha).val (g.restrictNormal L) (h.restrictNormal L) : Λ) =
      algebraMap K Λ a ^ u.carry (g.restrictNormal L) (h.restrictNormal L) := by
    simp [Numbering.factor]
  rw [hval]
  rcases hcarry with h0 | h1
  · rw [h0, zero_mul, add_zero] at hij
    rw [hij, h0, pow_zero, one_mul]
  · rw [h1, one_mul] at hij
    rw [hij, add_comm, hcd, hnorm, h1, pow_one]

/-- Exponential characteristic `q` and `(n : F) ≠ 0` force `n` coprime to `q`. -/
private lemma coprime_of_natCast_ne_zero {F : Type} [Field F] (q : ℕ) [hq : ExpChar F q]
    {n : ℕ} (hn : (n : F) ≠ 0) : Nat.Coprime n q := by
  cases hq with
  | zero => exact Nat.coprime_one_right n
  | prime hp =>
    exact Nat.coprime_comm.mp
      (hp.coprime_iff_not_dvd.mpr ((CharP.cast_eq_zero_iff F q n).not.mp hn))

/-- In an algebraic extension, one power `q ^ e` of the exponential characteristic
makes every member of a finite family separable. -/
private lemma exists_pow_isSeparable {F E ι : Type} [Field F] [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] [Fintype ι] (a : ι → E) :
    ∃ e : ℕ, ∀ i, IsSeparable F (a i ^ ringExpChar F ^ e) := by
  have : ExpChar (separableClosure F E) (ringExpChar F) :=
    expChar_of_injective_algebraMap (algebraMap F _).injective _
  have key : ∀ i, ∃ m : ℕ, a i ^ ringExpChar F ^ m ∈ separableClosure F E := fun i => by
    obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure F E) (ringExpChar F) (a i)
    exact ⟨m, hy ▸ y.2⟩
  choose m hm using key
  refine ⟨∑ i, m i, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i))
  rw [hk, pow_add, pow_mul]
  exact mem_separableClosure_iff.mp (pow_mem (hm i) _)

/-- The product of a row of a factor set splits its `[L : K]`-th power. -/
private lemma FactorSet.row_prod (f : FactorSet K L) (g h : Gal(L/K)) :
    f.val g h ^ Module.finrank K L * ∏ i, f.val (g * h) i =
      g (∏ i, f.val h i) * ∏ i, f.val g i := by
  calc f.val g h ^ Module.finrank K L * ∏ i, f.val (g * h) i
      = ∏ i, f.val g h * f.val (g * h) i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    _ = ∏ i, g (f.val h i) * f.val g (h * i) := Finset.prod_congr rfl fun i _ => f.law g h i
    _ = g (∏ i, f.val h i) * ∏ i, f.val g i := by
        rw [Finset.prod_mul_distrib, map_prod]
        congr 1
        exact Equiv.prod_comp (Equiv.mulLeft h) (f.val g)

/-- Two splittings, of `F ^ n` and of `F`, combine by a Bézout relation `n x + Q y = 1`. -/
private lemma bezout_combine {E : Type} [Field E] {F B₁ B₂ B₃ b₁ b₂ b₃ : E} {n Q : ℕ}
    {x y : ℤ} (hF : F ≠ 0) (hxy : (n : ℤ) * x + Q * y = 1)
    (h₁ : B₂ * B₁ = F ^ n * B₃) (h₂ : b₁ * b₂ = F * b₃) :
    B₁ ^ x * (b₁ ^ Q) ^ y * (B₂ ^ x * (b₂ ^ Q) ^ y) = F * (B₃ ^ x * (b₃ ^ Q) ^ y) := by
  calc B₁ ^ x * (b₁ ^ Q) ^ y * (B₂ ^ x * (b₂ ^ Q) ^ y)
      = (B₂ * B₁) ^ x * ((b₁ * b₂) ^ Q) ^ y := by
        simp only [mul_zpow, mul_pow]; ring
    _ = F ^ ((n : ℤ) * x + Q * y) * (B₃ ^ x * (b₃ ^ Q) ^ y) := by
        rw [h₁, h₂, zpow_add₀ hF, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        simp only [mul_zpow, mul_pow]; ring
    _ = F * (B₃ ^ x * (b₃ ^ Q) ^ y) := by rw [hxy, zpow_one]

variable [IsAlgClosure K Λ]

/-- Remove the purely inseparable part of a local splitting (Tate,
*Global class field theory*, §9.6, applied to the prime-to-characteristic
part). A common characteristic power of the finitely many values of b
is separable. The group order also kills the class, via the product of
each row of f. Combine these two powers by Bézout. -/
theorem FactorSet.separable_splitBy (f : FactorSet K L) (D : Subgroup Gal(Λ/K))
    (hL : (Module.finrank K L : K) ≠ 0) {b : Gal(L/K) → Λ} (hb : f.SplitBy D b) :
    ∃ c, f.SplitBy D c ∧ ∀ g, IsSeparable K (c g) := by
  obtain ⟨hb0, hbD⟩ := hb
  obtain ⟨e, he⟩ := exists_pow_isSeparable (F := K) b
  have hcop : Nat.Coprime (Module.finrank K L) (ringExpChar K ^ e) :=
    (coprime_of_natCast_ne_zero (ringExpChar K) hL).pow_right e
  set n := Module.finrank K L
  set Q := ringExpChar K ^ e
  have hxy : (n : ℤ) * n.gcdA Q + Q * n.gcdB Q = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  refine ⟨fun k => ((∏ i, f.val k i : L) : Λ) ^ n.gcdA Q * (b k ^ Q) ^ n.gcdB Q,
    ⟨fun k => ?_, fun g hg h hh => ?_⟩, fun k => ?_⟩
  · refine mul_ne_zero (zpow_ne_zero _ ?_) (zpow_ne_zero _ (pow_ne_zero _ (hb0 k)))
    exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ => f.ne k i
  · have hgh : (g * h).restrictNormal L = g.restrictNormal L * h.restrictNormal L :=
      map_mul (AlgEquiv.restrictNormalHom L) g h
    have hF : ((f.val (g.restrictNormal L) (h.restrictNormal L) : L) : Λ) ≠ 0 := by
      exact_mod_cast f.ne _ _
    have h₁ : g ((∏ i, f.val (h.restrictNormal L) i : L) : Λ) *
        ((∏ i, f.val (g.restrictNormal L) i : L) : Λ) =
        ((f.val (g.restrictNormal L) (h.restrictNormal L) : L) : Λ) ^ n *
          ((∏ i, f.val ((g * h).restrictNormal L) i : L) : Λ) := by
      rw [← AlgEquiv.restrictNormal_apply L g, hgh]
      exact_mod_cast (f.row_prod _ _).symm
    simp only [map_mul, map_zpow₀, map_pow]
    exact bezout_combine hF hxy h₁ (hbD g hg h hh)
  · exact mem_separableClosure_iff.mp (mul_mem
      (zpow_mem (le_separableClosure K Λ L (∏ i, f.val k i).2) _)
      (zpow_mem (mem_separableClosure_iff.mpr (he k)) _))

end SectionConjecture.Standard.HasseNorm
