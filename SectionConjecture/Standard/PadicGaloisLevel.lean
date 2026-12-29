import SectionConjecture.Standard.DeeplyRamified
import SectionConjecture.Standard.GaloisSymbol
import SectionConjecture.Standard.PadicGaloisValueGroup
import TauCeti.Algebra.Module.ZMod.Dual

/-!
# A value that is not a `p`-th power, from the absolute Galois group

Let `E` be a field of characteristic `0` whose absolute Galois group is that of a finite extension
`k` of `ℚ_p`, and let `V` be a henselian valuation of `E` with `|p| < 1`. Then some value `γ` with
`|p| ≤ γ < 1` is not a `p`-th power in the value group `Γ` of `V`
(`exists_valuation_not_pow_of_absoluteGaloisGroup_equiv`).

This is Step 2.1 of L. Gitin, J. Koenigsmann and B. Stock, arXiv:2602.08095v2, §5, p. 79, which
uses the Transfer Lemma (Cor. 4.10, by tilting). Here the Hilbert symbol replaces it. Suppose that
every value in `[|p|, 1)` is a `p`-th power.

* The hypothesis passes to finite extensions (`forall_exists_valuation_eq_pow`), and so does
  `#(Γ / p)`. Let `k₂ / k` be a finite extension and `E₂ / E` the corresponding one, both
  containing the `p`-th roots of unity.
* The Hilbert symbol of `k₂` gives a symbol `E₂ˣ × E₂ˣ → ℤ/p` with right kernel `E₂ˣᵖ`
  (`GaloisSymbol.lean`), and the units of the valuation are isotropic for it
  (`DeeplyRamified.lean`).
* So `#(E₂ˣ / p) ≤ #(Γ / p)²` (`index_range_pow_le_sq`). But `#(E₂ˣ / p) = #(k₂ˣ / p)` is
  `p ^ ([k₂ : ℚ_p] + 2)`, which is not bounded.
-/

open Module IntermediateField

namespace SectionConjecture.Standard

/-- Let `s` be a bilinear pairing on `G` with values in `ℤ/p` whose right kernel is contained in
`Gᵖ`, and let `W ⊇ Gᵖ` be an isotropic subgroup. Then `[G : Gᵖ] ≤ [G : W]²`, since `W / Gᵖ` embeds
into the dual of `G / W`. -/
theorem index_range_pow_le_sq {G : Type*} [CommGroup G] {p : ℕ} [NeZero p]
    [(powMonoidHom p : G →* G).range.FiniteIndex] (s : G →* G →* Multiplicative (ZMod p))
    (hs : ∀ b, (∀ a, s a b = 1) → b ∈ (powMonoidHom p : G →* G).range) (W : Subgroup G)
    (hW : (powMonoidHom p : G →* G).range ≤ W) (hsW : ∀ a ∈ W, ∀ b ∈ W, s a b = 1) :
    (powMonoidHom p : G →* G).range.index ≤ W.index ^ 2 := by
  have : W.FiniteIndex := Subgroup.finiteIndex_of_le hW
  let f : W →* (G ⧸ W →* Multiplicative (ZMod p)) := MonoidHom.mk'
    (fun w ↦ QuotientGroup.lift W (s.flip w) fun a ha ↦ hsW a ha w w.2) fun w w' ↦ by
      refine MonoidHom.ext fun q ↦ ?_
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      exact map_mul (s a) (w : G) w'
  have hf : f.ker ≤ (powMonoidHom p : G →* G).range.subgroupOf W := by
    intro w hw
    refine Subgroup.mem_subgroupOf.2 (hs _ fun a ↦ ?_)
    exact DFunLike.congr_fun hw (a : G ⧸ W)
  have hcard : Nat.card (G ⧸ W →* Multiplicative (ZMod p)) = W.index := by
    rw [← Nat.card_congr (AddMonoidHom.toMultiplicativeRight (α := G ⧸ W) (β := ZMod p)),
      TauCeti.natCard_addMonoidHom_zmod (n := p) (M := Additive (G ⧸ W)), Subgroup.index]
    · rfl
    · intro x
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x.toMul
      refine Additive.toMul.injective ?_
      rw [toMul_nsmul, ← hg]
      exact (QuotientGroup.eq_one_iff _).2 (hW ⟨g, rfl⟩)
  have : Finite (G ⧸ W →* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (hcard ▸ Subgroup.FiniteIndex.index_ne_zero)
  have h1 : (powMonoidHom p : G →* G).range.relIndex W ≤ W.index := by
    have hker : f.ker.FiniteIndex := inferInstance
    refine (Nat.le_of_dvd (Nat.pos_of_ne_zero hker.index_ne_zero)
      (Subgroup.index_dvd_of_le hf)).trans ?_
    rw [Subgroup.index_ker, ← hcard]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [← Subgroup.relIndex_mul_index hW, sq]
  exact Nat.mul_le_mul_right _ h1

section Extension

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {V : ValuationSubring K}
  {W : ValuationSubring L} {p : ℕ}

/-- If every value in `[|p|, 1)` is a `p`-th power, then every value in `[|p| ^ N, 1]` is a
`p ^ j`-th power. -/
theorem exists_valuation_eq_pow_pow (hp : p.Prime) (hp0 : (p : K) ≠ 0)
    (hpV : V.valuation (p : K) < 1)
    (h : ∀ x : K, V.valuation (p : K) ≤ V.valuation x → V.valuation x < 1 →
      ∃ y : K, V.valuation x = V.valuation y ^ p) (N j : ℕ) (c : K)
    (h1 : V.valuation (p : K) ^ N ≤ V.valuation c) (h2 : V.valuation c ≤ 1) :
    ∃ y : K, V.valuation c = V.valuation y ^ (p ^ j) := by
  have hstep : ∀ (N : ℕ) (c : K), V.valuation (p : K) ^ N ≤ V.valuation c → V.valuation c ≤ 1 →
      ∃ y : K, V.valuation c = V.valuation y ^ p := by
    intro N
    induction N with
    | zero =>
      intro c h1 h2
      exact ⟨1, by rw [map_one, one_pow]; exact le_antisymm h2 (by simpa using h1)⟩
    | succ N ih =>
      intro c h1 h2
      rcases h2.eq_or_lt with h2 | h2
      · exact ⟨1, by rw [map_one, one_pow, h2]⟩
      rcases le_or_gt (V.valuation (p : K)) (V.valuation c) with h3 | h3
      · exact h c h3 h2
      have hv0 : 0 < V.valuation (p : K) := (Valuation.pos_iff _).2 hp0
      obtain ⟨y, hy⟩ := ih (c / p) (by
        rw [map_div₀, le_div_iff₀ hv0, ← pow_succ]
        exact h1) (by
        rw [map_div₀]
        exact div_le_one_of_le₀ h3.le zero_le)
      obtain ⟨z, hz⟩ := h p le_rfl hpV
      refine ⟨y * z, ?_⟩
      rw [map_mul, mul_pow, ← hy, ← hz, ← map_mul, div_mul_cancel₀ _ hp0]
  induction j generalizing c with
  | zero => exact ⟨c, by simp⟩
  | succ j ih =>
    obtain ⟨y, hy⟩ := hstep N c h1 h2
    have hy1 : V.valuation y ≤ 1 := (pow_le_one_iff hp.ne_zero).1 (hy ▸ h2)
    obtain ⟨z, hz⟩ := ih y (h1.trans (hy ▸ pow_le_of_le_one zero_le hy1 hp.ne_zero)) hy1
    exact ⟨z, by rw [hy, hz, ← pow_mul, pow_succ]⟩

/-- If every value of `V` in `[|p|, 1)` is a `p`-th power, the same holds for an extension `W` of
`V` to an algebraic extension `L` of `K`. -/
theorem forall_exists_valuation_eq_pow [Algebra.IsAlgebraic K L] (hp : p.Prime)
    (hp0 : (p : K) ≠ 0) (hVW : W.comap (algebraMap K L) = V) (hpV : V.valuation (p : K) < 1)
    (h : ∀ x : K, V.valuation (p : K) ≤ V.valuation x → V.valuation x < 1 →
      ∃ y : K, V.valuation x = V.valuation y ^ p) (x : L)
    (h1 : W.valuation (p : L) ≤ W.valuation x) (h2 : W.valuation x < 1) :
    ∃ y : L, W.valuation x = W.valuation y ^ p := by
  have hle (a b : K) : W.valuation (algebraMap K L a) ≤ W.valuation (algebraMap K L b) ↔
      V.valuation a ≤ V.valuation b := by
    rw [← not_lt, ← not_lt, valuation_algebraMap_lt_iff hVW]
  have heq {a b : K} (hab : V.valuation a = V.valuation b) :
      W.valuation (algebraMap K L a) = W.valuation (algebraMap K L b) :=
    le_antisymm ((hle _ _).2 hab.le) ((hle _ _).2 hab.ge)
  have hpL : (p : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact (_root_.map_ne_zero _).2 hp0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact ((Valuation.pos_iff _).2 hpL).not_ge h1
  obtain ⟨n, hn, c, hc, hxc⟩ := exists_valuation_pow_eq (K := K) W hx0
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  obtain ⟨z, hz⟩ := exists_valuation_eq_pow_pow hp hp0 hpV h (p ^ a * m) (a + 1) c (by
    rw [← map_pow, ← hle, ← hxc, map_pow, map_natCast, map_pow]
    exact pow_le_pow_left₀ zero_le h1 _) (by
    rw [← map_one V.valuation, ← hle, ← hxc, map_one, map_one]
    exact pow_le_one₀ zero_le h2.le)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow (pow_ne_zero _ hp.ne_zero), map_eq_zero] at hz
    exact hc hz
  have hz' : algebraMap K L z ≠ 0 := (_root_.map_ne_zero _).2 hz0
  have hxz : W.valuation x ^ m = W.valuation (algebraMap K L z) ^ p := by
    refine (pow_left_inj₀ zero_le zero_le (pow_ne_zero a hp.ne_zero)).1 ?_
    rw [← pow_mul, ← pow_mul, mul_comm m, hxc, heq (hz.trans (map_pow _ _ _).symm), map_pow,
      map_pow, pow_succ']
  have hcop : IsCoprime (m : ℤ) p :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm
  obtain ⟨u, v, huv⟩ := hcop
  have hvx : W.valuation x ≠ 0 := (_root_.map_ne_zero _).2 hx0
  have hvz : W.valuation (algebraMap K L z) ≠ 0 := (_root_.map_ne_zero _).2 hz'
  refine ⟨algebraMap K L z ^ u * x ^ v, ?_⟩
  rw [map_mul, map_zpow₀, map_zpow₀, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, mul_comm u, zpow_mul, zpow_natCast, ← hxz, ← zpow_natCast, ← zpow_mul,
    ← zpow_add₀ hvx, mul_comm _ u, huv, zpow_one]

end Extension

/-- **Bound for the power classes.** Let `V` be a henselian valuation of `K` with `|p| < 1`,
such that every value in `[|p|, 1)` is a `p`-th power and `Kˣ / Kˣᵖ` is finite. If there is a
symbol `Kˣ × Kˣ → ℤ/p` with right kernel in `Kˣᵖ`, then `#(Kˣ / p) ≤ #(Γ / p)²` for the value
group `Γ = Kˣ / Vˣ`. -/
theorem index_range_pow_le_sq_of_symbol {K : Type*} [Field K] {V : ValuationSubring K}
    [HenselianLocalRing V] {p : ℕ} (hp : p.Prime) (hp0 : (p : K) ≠ 0)
    (hpV : V.valuation (p : K) < 1) [(powMonoidHom p : Kˣ →* Kˣ).range.FiniteIndex]
    (h : ∀ x : K, V.valuation (p : K) ≤ V.valuation x → V.valuation x < 1 →
      ∃ y : K, V.valuation x = V.valuation y ^ p) (s : Kˣ →* Kˣ →* Multiplicative (ZMod p))
    (hs : ∀ a b : Kˣ, (a : K) + b = 1 → s a b = 1)
    (hs' : ∀ b, (∀ a, s a b = 1) → b ∈ (powMonoidHom p : Kˣ →* Kˣ).range) :
    (powMonoidHom p : Kˣ →* Kˣ).range.index ≤
      (powMonoidHom (α := Kˣ ⧸ coreUnits 1 V) p).range.index ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hA (a : Multiplicative (ZMod p)) : a ^ p = 1 :=
    Multiplicative.toAdd.injective (by simp)
  let W := (powMonoidHom (α := Kˣ ⧸ coreUnits 1 V) p).range.comap
    (QuotientGroup.mk' (coreUnits 1 V))
  have hWi : W.index = (powMonoidHom (α := Kˣ ⧸ coreUnits 1 V) p).range.index :=
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)
  have hWu (a : Kˣ) (ha : a ∈ W) : ∃ (u : Vˣ) (c : Kˣ),
      a = c ^ p * Units.map V.subtype.toMonoidHom u := by
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨n, h1, h2⟩ := QuotientGroup.eq.1
      (show ((c ^ p : Kˣ) : Kˣ ⧸ coreUnits 1 V) = a from hc)
    rw [Nat.cast_one, one_pow, one_mul] at h1 h2
    refine ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext ?_, Subtype.ext ?_⟩, c, ?_⟩
    · exact Units.mul_inv ((c ^ p)⁻¹ * a)
    · exact Units.inv_mul ((c ^ p)⁻¹ * a)
    · exact Units.ext (by
        change (a : K) = ((c ^ p * ((c ^ p)⁻¹ * a) : Kˣ) : K)
        rw [mul_inv_cancel_left])
  rw [← hWi]
  refine index_range_pow_le_sq s hs' W ?_ fun a ha b hb ↦ ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨(c : Kˣ ⧸ coreUnits 1 V), rfl⟩
  · obtain ⟨u, c, rfl⟩ := hWu a ha
    obtain ⟨w, d, rfl⟩ := hWu b hb
    have := symbol_eq_one_of_units hp hp0 hpV h hA s hs u w
    simp only [map_mul, map_pow, MonoidHom.mul_apply, MonoidHom.pow_apply, hA, one_mul] at this ⊢
    exact this

section Main

variable {p : ℕ} [Fact p.Prime] {k N E M : Type} [Field k] [Field N] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N] [Algebra.IsAlgebraic k N]
  [Field E] [CharZero E] [Field M] [Algebra E M] [IsAlgClosed M] [Algebra.IsAlgebraic E M]

/-- An algebraic closure `N` of a finite extension `k` of `ℚ_p` contains finite extensions of `k`
of arbitrarily large degree, containing a given one that has the `p`-th roots of unity. -/
theorem exists_le_finrank (k₁ : IntermediateField k N)
    [FiniteDimensional k k₁] (hμ : ∀ ζ : N, ζ ^ p = 1 → ζ ∈ k₁) (n : ℕ) :
    ∃ k₂ : IntermediateField k N, FiniteDimensional k k₂ ∧ k₁ ≤ k₂ ∧ n ≤ finrank k k₂ := by
  have hp : p.Prime := Fact.out
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  induction n with
  | zero => exact ⟨k₁, inferInstance, le_rfl, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨k₂, _, hle, hn⟩ := ih
    let : Algebra ℚ_[p] k₂ := ((algebraMap k k₂).comp (algebraMap ℚ_[p] k)).toAlgebra
    have : IsScalarTower ℚ_[p] k k₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional ℚ_[p] k₂ := .trans ℚ_[p] k k₂
    obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (ne_top_of_finiteDimensional_padic k₂
      (exists_isPrimitiveRoot_of_forall_mem hp.ne_zero fun ζ hζ ↦ hle (hμ ζ hζ))).lt_top
    have : FiniteDimensional k k⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have h₂ : k₂ ≤ k₂ ⊔ k⟮x⟯ := le_sup_left
    refine ⟨k₂ ⊔ k⟮x⟯, inferInstance, hle.trans h₂, hn.trans_lt ?_⟩
    refine lt_of_le_of_ne (finrank_le_of_le_right h₂) fun h ↦ hx ?_
    rw [eq_of_le_of_finrank_eq h₂ h]
    exact (le_sup_right : k⟮x⟯ ≤ k₂ ⊔ k⟮x⟯) (mem_adjoin_simple_self k x)

/-- Let `k' / k` and `E' / E` correspond to each other under an isomorphism of the absolute Galois
groups of `E` and of a finite extension `k` of `ℚ_p`, both containing the `p`-th roots of unity.
Then `E'` has a symbol with values in `ℤ/p` and right kernel in `E'ˣᵖ`. -/
theorem exists_symbol_of_galois_equiv (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e)
    (he' : Continuous e.symm) {k' : IntermediateField k N} [FiniteDimensional k k']
    {E' : IntermediateField E M} (h : E'.fixingSubgroup = k'.fixingSubgroup.comap e.toMonoidHom)
    (hk : ∀ ζ : N, ζ ^ p = 1 → ζ ∈ k') (hE : ∀ ζ : M, ζ ^ p = 1 → ζ ∈ E') :
    ∃ s : E'ˣ →* E'ˣ →* Multiplicative (ZMod p), (∀ a b : E'ˣ, (a : E') + b = 1 → s a b = 1) ∧
      ∀ b : E'ˣ, (∀ a, s a b = 1) → b ∈ (powMonoidHom p : E'ˣ →* E'ˣ).range := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let : Algebra ℚ_[p] k' := ((algebraMap k k').comp (algebraMap ℚ_[p] k)).toAlgebra
  have : IsScalarTower ℚ_[p] k k' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] k' := .trans ℚ_[p] k k'
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k'
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k'
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k'
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_forall_mem hp.ne_zero hE
  obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot_of_forall_mem hp.ne_zero hk
  obtain ⟨φ⟩ := nonempty_fixingSubgroup_equiv k'
  obtain ⟨ψ⟩ := nonempty_fixingSubgroup_equiv E'
  have h1 (x : Gal(M/E)) : x ∈ E'.fixingSubgroup ↔ e x ∈ k'.fixingSubgroup := by
    rw [h]
    rfl
  let e' : k'.fixingSubgroup ≃ₜ* E'.fixingSubgroup :=
    { toFun := fun y ↦ ⟨e.symm y, (h1 _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
      invFun := fun x ↦ ⟨e x, (h1 _).1 x.2⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply _)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e.symm _ _)
      continuous_toFun := (he'.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (he.comp continuous_subtype_val).subtype_mk _ }
  exact exists_symbol_of_equiv hp hζ hξ ((φ.symm.trans e').trans ψ)

/-- If the absolute Galois group of `E` is that of a finite extension `k` of `ℚ_p`, and `V` is a
henselian valuation of `E` with `|p| < 1`, then some value `γ` with `|p| ≤ γ < 1` is not a `p`-th
power in the value group of `V`. -/
theorem exists_valuation_not_pow_of_absoluteGaloisGroup_equiv (e : Gal(M/E) ≃* Gal(N/k))
    (he : Continuous e) (he' : Continuous e.symm) (V : ValuationSubring E) [HenselianLocalRing V]
    (hpV : V.valuation (p : E) < 1) :
    ∃ x : E, V.valuation (p : E) ≤ V.valuation x ∧ V.valuation x < 1 ∧
      ∀ y : E, V.valuation x ≠ V.valuation y ^ p := by
  by_contra! hno
  have hp : p.Prime := Fact.out
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap k N).injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  have : NeZero (p : M) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  have : NeZero (p : N) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  have : IsAlgClosure k N := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure E M := ⟨inferInstance, inferInstance⟩
  have : Normal k N := IsAlgClosure.normal k N
  have : Normal E M := IsAlgClosure.normal E M
  have : IsGalois k N := ⟨⟩
  have : IsGalois E M := ⟨⟩
  -- `r = #(Γ / p)` for the value group `Γ` of `V`
  let r := (powMonoidHom (α := Eˣ ⧸ coreUnits 1 V) p).range.index
  -- corresponding finite extensions `k₂`, `E₂` with the `p`-th roots of unity, `[k₂ : k] ≥ r²`
  obtain ⟨k₀, _, hk₀⟩ := exists_finite_forall_pow_eq_one_mem (k := k) (N := N) hp.ne_zero
  obtain ⟨E₀, _, hE₀⟩ := exists_finite_forall_pow_eq_one_mem (k := E) (N := M) hp.ne_zero
  obtain ⟨k₀', _, -, hk₀'⟩ := exists_corresponding_field e.symm he' E₀
  obtain ⟨k₂, _, hk₂, hn⟩ := exists_le_finrank (p := p) (k₀ ⊔ k₀')
    (fun ζ hζ ↦ (le_sup_left : k₀ ≤ k₀ ⊔ k₀') (hk₀ ζ hζ)) (r ^ 2)
  obtain ⟨E₂, _, -, hE₂⟩ := exists_corresponding_field e he k₂
  have hμk₂ : ∀ ζ : N, ζ ^ p = 1 → ζ ∈ k₂ := fun ζ hζ ↦ (le_sup_left.trans hk₂) (hk₀ ζ hζ)
  have hμE₂ : ∀ ζ : M, ζ ^ p = 1 → ζ ∈ E₂ := by
    have hle : E₀ ≤ E₂ := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E₂, le_iff_le, hE₂]
      intro σ hσ
      have h1 : e σ ∈ k₀'.fixingSubgroup :=
        fixingSubgroup_antitone (le_sup_right.trans hk₂) hσ
      rw [hk₀'] at h1
      simpa using h1
    exact fun ζ hζ ↦ hle (hE₀ ζ hζ)
  -- the number of `p`-th power classes of `E₂`
  let : Algebra ℚ_[p] k₂ := ((algebraMap k k₂).comp (algebraMap ℚ_[p] k)).toAlgebra
  have : IsScalarTower ℚ_[p] k k₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] k₂ := .trans ℚ_[p] k k₂
  obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot_of_forall_mem hp.ne_zero hμk₂
  have hcount := index_range_pow_eq_of_galois_equiv e he he' hE₂ hμk₂ hμE₂
  rw [index_range_pow_of_padic (p := p) hp hξ, ite_eq_left rfl] at hcount
  have hfin : (powMonoidHom p : E₂ˣ →* E₂ˣ).range.FiniteIndex := ⟨by
    rw [hcount]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero)⟩
  -- the extension of `V` to `E₂`
  obtain ⟨W, hVW⟩ := OAI.RingTheory.LogValuation.exists_subring_extension V (algebraMap E E₂)
  have := henselianLocalRing_of_comap_eq hVW
  have hp0' : (p : E₂) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hpW : W.valuation (p : E₂) < 1 := by
    rw [← map_natCast (algebraMap E E₂), ← map_one W.valuation, ← map_one (algebraMap E E₂),
      valuation_algebraMap_lt_iff hVW, map_one]
    exact hpV
  have hr : r = (powMonoidHom (α := E₂ˣ ⧸ coreUnits 1 W) p).range.index := by
    have := finite_quotient_range_coarseMap hVW 1
    have : (coarseMap hVW 1).range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact index_range_pow_eq_of_injective (coarseMap hVW 1) (coarseMap_injective hVW 1)
      (natCard_ker_pow_quotient_coreUnits 1 W hp.ne_zero)
  obtain ⟨s, hs, hs'⟩ := exists_symbol_of_galois_equiv e he he' hE₂ hμk₂ hμE₂
  have hle := index_range_pow_le_sq_of_symbol hp hp0' hpW
    (forall_exists_valuation_eq_pow hp hp0 hVW hpV hno) s hs hs'
  rw [hcount, ← hr] at hle
  have h1 : r ^ 2 ≤ finrank ℚ_[p] k₂ := by
    rw [← finrank_mul_finrank ℚ_[p] k k₂]
    exact hn.trans (Nat.le_mul_of_pos_left _ finrank_pos)
  have h2 : finrank ℚ_[p] k₂ < p ^ finrank ℚ_[p] k₂ := Nat.lt_pow_self hp.one_lt
  have h3 : p ^ finrank ℚ_[p] k₂ ≤ p ^ 2 * p ^ finrank ℚ_[p] k₂ :=
    Nat.le_mul_of_pos_left _ (pow_pos hp.pos 2)
  omega

end Main

end SectionConjecture.Standard
