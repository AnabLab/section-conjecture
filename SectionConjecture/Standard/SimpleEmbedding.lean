import SectionConjecture.Standard.AlgebraicEmbedding

/-!
# Extending partial embeddings to one more element

We continue `SectionConjecture.Standard.PartialEmbedding`: we extend a good homomorphism `φ : F → M`
to a field containing a given residue (`Good.exists_residue`), to `F(x)` when the value of `x` is
not a value of `F` (`Good.exists_value`), and to `F(x)` when `x` has no best approximation in `F`
(`Good.exists_immediate`). In the last two cases we need an element of `M` whose position with
respect to `φ(F)` is that of `x` with respect to `F`.

These are the steps in the proof of the embedding theorem of Ax–Kochen and Ershov, see L. van den
Dries, *Lectures on the model theory of valued fields*, LNM 2111. In the last case we replace
Kaplansky's theory of pseudo-Cauchy sequences by averages over Galois orbits.
-/

namespace SectionConjecture.Standard.PartialEmbedding

open Polynomial

variable {L M : Type*} [Field L] [Field M] {V : ValuationSubring L}
  {U : ValuationSubring M} {ψ : V →+* IsLocalRing.ResidueField U} {F : Subfield L} {φ : F →+* M}

namespace Good

section Residue

theorem eval (hφ : Good V U ψ φ) {f : F[X]} (hf : ∀ n, (f.coeff n : L) ∈ V) {x : L} {y : M}
    (h : Rel V U ψ x y) : Rel V U ψ (f.eval₂ F.subtype x) (f.eval₂ φ y) := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range]
  exact Rel.sum _ _ _ fun n _ ↦ (hφ _ (hf n)).mul (h.pow n)

/-- Suppose that no monic polynomial over `V` with a property `P` that is inherited by polynomials
of smaller degree vanishes at the residue of `x`. Then no nonzero residue polynomial with the
property `P` does. -/
theorem valuation_eval_eq_one {x : L} (hx : x ∈ V) (P : WithBot ℕ → Prop)
    (hP : ∀ m n, m ≤ n → P n → P m)
    (hmon : ∀ h : F[X], h.Monic → (∀ n, (h.coeff n : L) ∈ V) → P h.degree →
      V.valuation (h.eval₂ F.subtype x) = 1)
    (f : F[X]) (hf : ∀ n, (f.coeff n : L) ∈ V) (hPf : P f.degree) (n : ℕ)
    (hn : V.valuation (f.coeff n : L) = 1) : V.valuation (f.eval₂ F.subtype x) = 1 := by
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    have hf0 : f ≠ 0 := by rintro rfl; simp at hn
    have hlc0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    have hlc0' : (f.leadingCoeff : L) ≠ 0 := fun h ↦ hlc0 (Subtype.ext h)
    rcases ((V.valuation_le_one_iff _).mpr (hf f.natDegree)).lt_or_eq with hlt | heq
    · -- drop the leading term
      have hne : n ≠ f.natDegree := by rintro rfl; exact hlt.ne hn
      have hcoeff : ∀ m, f.eraseLead.coeff m = if m = f.natDegree then 0 else f.coeff m :=
        eraseLead_coeff
      have h1 := ih f.eraseLead.natDegree (by
          rw [← hd]
          refine (eraseLead_natDegree_lt_or_eraseLead_eq_zero f).resolve_right fun h ↦ ?_
          have := hcoeff n
          rw [h, ite_eq_right hne, coeff_zero] at this
          rw [← this] at hn
          simp at hn) f.eraseLead (fun m ↦ by
          rw [hcoeff]
          split_ifs
          · exact zero_mem V
          · exact hf m) (hP _ _ eraseLead_degree_le hPf) (by
            rw [hcoeff, ite_eq_right hne]; exact hn) rfl
      have h2 : f.eval₂ F.subtype x =
          f.eraseLead.eval₂ F.subtype x + f.leadingCoeff * x ^ f.natDegree := by
        have h3 := congrArg (eval₂ F.subtype x) (eraseLead_add_C_mul_X_pow f)
        rw [← h3, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow]
        rfl
      rw [h2, ← h1]
      refine Valuation.map_add_eq_of_lt_left _ ?_
      rw [h1, map_mul]
      refine mul_lt_one_of_lt_of_le hlt ?_
      rw [map_pow]
      exact pow_le_one₀ zero_le ((V.valuation_le_one_iff _).mpr hx)
    · have hinv : ((f.leadingCoeff : L))⁻¹ ∈ V := V.mem_of_valuation_le_one _ (by
        rw [map_inv₀]; exact (inv_eq_one.mpr heq).le)
      have h1 := hmon (f * C f.leadingCoeff⁻¹) (monic_mul_leadingCoeff_inv hf0) (fun m ↦ by
        rw [coeff_mul_C]
        push_cast
        exact mul_mem (hf m) hinv) (by rwa [degree_mul_leadingCoeff_inv f hf0])
      rw [eval₂_mul, eval₂_C, map_mul] at h1
      have h2 : V.valuation (F.subtype f.leadingCoeff⁻¹) = 1 := by
        change V.valuation ((f.leadingCoeff⁻¹ : F) : L) = 1
        push_cast
        rw [map_inv₀]; exact inv_eq_one.mpr heq
      rwa [h2, mul_one] at h1

variable (hψ : ∀ b : V, V.valuation (b : L) < 1 → ψ b = 0) (hφ : Good V U ψ φ)
include hψ hφ

/-- The common part of the algebraic case (with `g` the lift of a minimal polynomial) and the
transcendental case (with `g = 0`) of `Good.exists_residue`. -/
theorem exists_residue_aux {x : L} {y : M} (hxy : Rel V U ψ x y) (g : F[X])
    (hg : g = 0 ∨ g.Monic) (hgx : g.eval₂ F.subtype x = 0) (hgy : g.eval₂ φ y = 0)
    (hmon : ∀ h : F[X], h.Monic → (∀ n, (h.coeff n : L) ∈ V) → (g = 0 ∨ h.degree < g.degree) →
      V.valuation (h.eval₂ F.subtype x) = 1) :
    ∃ (F' : Subfield L) (hF : F ≤ F') (φ' : F' →+* M), Good V U ψ φ' ∧
      (∀ a : F, φ' ⟨a, hF a.2⟩ = φ a) ∧ x ∈ F' ∧
      ∀ z ∈ F', z ≠ 0 → ∃ c : F, V.valuation z = V.valuation (c : L) := by
  have hmod : ∀ f : F[X], ∃ h : F[X], (g = 0 ∨ h.degree < g.degree) ∧
      f.eval₂ F.subtype x = h.eval₂ F.subtype x ∧ f.eval₂ φ y = h.eval₂ φ y := by
    intro f
    rcases hg with rfl | hg
    · exact ⟨f, .inl rfl, rfl, rfl⟩
    · refine ⟨f %ₘ g, .inr (degree_modByMonic_lt f hg), ?_, ?_⟩
      · conv_lhs => rw [← modByMonic_add_div f g]
        rw [eval₂_add, eval₂_mul, hgx, zero_mul, add_zero]
      · conv_lhs => rw [← modByMonic_add_div f g]
        rw [eval₂_add, eval₂_mul, hgy, zero_mul, add_zero]
  have key : ∀ f : F[X], f ≠ 0 → (g = 0 ∨ f.degree < g.degree) → ∃ c : F, c ≠ 0 ∧
      V.valuation (f.eval₂ F.subtype x / c) = 1 ∧
      Rel V U ψ (f.eval₂ F.subtype x / c) (f.eval₂ φ y / φ c) := by
    intro f hf hfg
    obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (fun n ↦ V.valuation (f.coeff n : L))
      (support_nonempty.mpr hf)
    have hc : f.coeff m ≠ 0 := mem_support_iff.mp hm
    have hc' : (f.coeff m : L) ≠ 0 := fun h ↦ hc (Subtype.ext h)
    have hcv := (Valuation.pos_iff V.valuation).mpr hc'
    have hcoeff : ∀ n, (((f * C (f.coeff m)⁻¹).coeff n : F) : L) = f.coeff n / f.coeff m := by
      intro n
      rw [coeff_mul_C, div_eq_mul_inv]; push_cast; rfl
    have hint : ∀ n, (((f * C (f.coeff m)⁻¹).coeff n : F) : L) ∈ V := by
      intro n
      rw [hcoeff, ← V.valuation_le_one_iff, map_div₀, div_le_one₀ hcv]
      by_cases hn : n ∈ f.support
      · exact hmax n hn
      · rw [notMem_support_iff.mp hn]; simp
    have h1 := valuation_eval_eq_one hxy.1 (fun d ↦ g = 0 ∨ d < g.degree)
      (fun a b hab hb ↦ hb.imp_right hab.trans_lt) hmon (f * C (f.coeff m)⁻¹) hint
      (by rwa [degree_mul_C (inv_ne_zero hc)]) m (by
        rw [hcoeff, div_self hc', map_one])
    have h2 := hφ.eval hint hxy
    have h3 : (f * C (f.coeff m)⁻¹).eval₂ F.subtype x = f.eval₂ F.subtype x / f.coeff m := by
      rw [eval₂_mul, eval₂_C, map_inv₀, div_eq_mul_inv]; rfl
    have h4 : (f * C (f.coeff m)⁻¹).eval₂ φ y = f.eval₂ φ y / φ (f.coeff m) := by
      rw [eval₂_mul, eval₂_C, map_inv₀, div_eq_mul_inv]
    rw [h3] at h1 h2
    rw [h4] at h2
    exact ⟨f.coeff m, hc, h1, h2⟩
  refine hφ.exists_extension_of_forall hψ (x := x) (y := y) (fun f hf ↦ ?_) fun f hf ↦ ?_
  · obtain ⟨h, h1, h2, h3⟩ := hmod f
    rw [h3]
    by_cases hh : h = 0
    · rw [hh, eval₂_zero]
    · obtain ⟨c, hc, h4, -⟩ := key h hh h1
      rw [← h2, hf, zero_div, map_zero] at h4
      exact absurd h4 zero_ne_one
  · obtain ⟨h, h1, h2, h3⟩ := hmod f
    rw [h2, h3]
    exact key h (by rintro rfl; exact hf (by rw [h2, eval₂_zero])) h1

/-- A good homomorphism extends to a field containing an element `x` with the same residue as
`r`. -/
theorem exists_residue [CharZero L] [CharZero M] (hV : HasStableExtension V)
    (hU : HasStableExtension U) (hchar : ∀ n : ℕ, n ≠ 0 → V.valuation (n : L) = 1)
    {r : L} (hr : r ∈ V) :
    ∃ (F' : Subfield L) (hF : F ≤ F') (φ' : F' →+* M), Good V U ψ φ' ∧
      (∀ a : F, φ' ⟨a, hF a.2⟩ = φ a) ∧ (∃ x ∈ F', V.valuation (x - r) < 1) ∧
      ∀ z ∈ F', z ≠ 0 → ∃ c : F, V.valuation z = V.valuation (c : L) := by
  classical
  obtain ⟨s, hs⟩ := IsLocalRing.residue_surjective (ψ ⟨r, hr⟩)
  have hrs : Rel V U ψ r s := ⟨hr, s.2, hs⟩
  let Q : F[X] → Prop := fun h ↦ h.Monic ∧ (∀ n, (h.coeff n : L) ∈ V) ∧
    V.valuation (h.eval₂ F.subtype r) < 1
  have hint : ∀ h : F[X], (∀ n, (h.coeff n : L) ∈ V) → h.eval₂ F.subtype r ∈ V :=
    fun h hh ↦ (hφ.eval hh hrs).1
  by_cases hQ : ∃ h, Q h
  · -- the algebraic case
    obtain ⟨g, ⟨hg, hgV, hgr⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT Q degree hQ
    have hmon : ∀ h : F[X], h.Monic → (∀ n, (h.coeff n : L) ∈ V) → h.degree < g.degree →
        V.valuation (h.eval₂ F.subtype r) = 1 := by
      intro h h1 h2 h3
      refine le_antisymm ((V.valuation_le_one_iff _).mpr (hint h h2)) (not_lt.mp fun h4 ↦ ?_)
      exact (hmin ⟨h1, h2, h4⟩ h3.le).not_gt h3
    have hd : g.natDegree ≠ 0 := by
      intro h
      rw [eq_one_of_monic_natDegree_zero hg h] at hgr
      simp at hgr
    have hderV : ∀ n, (g.derivative.coeff n : L) ∈ V := fun n ↦ by
      rw [coeff_derivative]
      push_cast
      exact mul_mem (hgV _) (add_mem (natCast_mem V n) (one_mem V))
    have hder : V.valuation (g.derivative.eval₂ F.subtype r) = 1 := by
      refine valuation_eval_eq_one hr (fun d ↦ d < g.degree) (fun a b hab hb ↦ hab.trans_lt hb) hmon
        _ hderV (degree_derivative_lt hg.ne_zero) (g.natDegree - 1) ?_
      rw [coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd), hg.coeff_natDegree, one_mul]
      have h := hchar _ hd
      push_cast
      rwa [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
    obtain ⟨x, hx, hxr⟩ := hV.exists_root (f := g.map F.subtype) (hg.map _)
      (fun n ↦ by rw [coeff_map]; exact hgV n) hr (by rwa [eval_map])
      (by rwa [derivative_map, eval_map])
    obtain ⟨y, hy, hys⟩ := hU.exists_root (f := g.map φ) (hg.map _)
      (fun n ↦ by rw [coeff_map]; exact (hφ _ (hgV n)).2.1) s.2
      (by rw [eval_map]; exact ((hφ.eval hgV hrs).lt_one_iff hψ).mpr hgr)
      (by rw [derivative_map, eval_map]; exact ((hφ.eval hderV hrs).eq_one_iff hψ).mpr hder)
    rw [eval_map] at hx hy
    have hxy : Rel V U ψ x y := hrs.of_sub_lt hψ hxr hys
    obtain ⟨F', hF, φ', h1, h2, h3, h4⟩ := hφ.exists_residue_aux hψ hxy g (.inr hg) hx hy (by
      rintro h h1 h2 (h3 | h3)
      · exact absurd h3 hg.ne_zero
      · -- `x` and `r` have the same residue
        have hself : Good V V (IsLocalRing.residue V) F.subtype := fun b hb ↦ ⟨hb, hb, rfl⟩
        have hres : ∀ b : V, V.valuation (b : L) < 1 → IsLocalRing.residue V b = 0 :=
          fun b hb ↦ (residue_eq_zero_iff b.2).mpr hb
        have h5 : Rel V V (IsLocalRing.residue V) r x :=
          Rel.of_sub_lt hres ⟨hr, hr, rfl⟩ (by simp) hxr
        exact ((hself.eval h2 h5).eq_one_iff hres).mpr (hmon h h1 h2 h3))
    exact ⟨F', hF, φ', h1, h2, ⟨x, h3, hxr⟩, h4⟩
  · -- the transcendental case
    obtain ⟨F', hF, φ', h1, h2, h3, h4⟩ := hφ.exists_residue_aux hψ hrs 0 (.inl rfl) (by simp)
      (by simp) (fun h h1 h2 _ ↦ le_antisymm ((V.valuation_le_one_iff _).mpr (hint h h2))
        (not_lt.mp fun h4 ↦ hQ ⟨h, h1, h2, h4⟩))
    exact ⟨F', hF, φ', h1, h2, ⟨r, h3, by simp⟩, h4⟩

end Residue

section Value

variable (hψ : ∀ b : V, V.valuation (b : L) < 1 → ψ b = 0) (hφ : Good V U ψ φ)
include hψ hφ

theorem eq_iff (b c : F) : U.valuation (φ b) = U.valuation (φ c) ↔
    V.valuation (b : L) = V.valuation (c : L) := by
  rw [le_antisymm_iff, le_antisymm_iff, hφ.le_iff hψ, hφ.le_iff hψ]

/-- If `y` lies in the cut of `x`, the values of the monomials `d x ^ m` and `d y ^ m`, for `m ≠ 0`,
are on the same side of `1`. -/
theorem valuation_mul_zpow
    (hdiv : ∀ a : F, a ≠ 0 → ∀ n : ℕ, n ≠ 0 →
      ∃ b : F, V.valuation (a : L) = V.valuation (b : L) ^ n)
    {x : L} {y : M} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : ∀ c : F, V.valuation x ≠ V.valuation (c : L))
    (hlt : ∀ c : F, c ≠ 0 → V.valuation x < V.valuation (c : L) → U.valuation y < U.valuation (φ c))
    (hgt : ∀ c : F, c ≠ 0 → V.valuation (c : L) < V.valuation x → U.valuation (φ c) < U.valuation y)
    {d : F} (hd : d ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    V.valuation (d * x ^ m) ≠ 1 ∧
      (V.valuation (d * x ^ m) < 1 → U.valuation (φ d * y ^ m) < 1) := by
  have hn : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  obtain ⟨b, hb⟩ := hdiv d hd _ hn
  have hd' : (d : L) ≠ 0 := fun h ↦ hd (Subtype.ext h)
  have hb0 : (b : L) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow hn, map_eq_zero] at hb
    exact hd' hb
  have hb0' : b ≠ 0 := fun h ↦ hb0 (by rw [h]; rfl)
  have hUb : U.valuation (φ d) = U.valuation (φ b) ^ m.natAbs := by
    rw [← map_pow, ← map_pow, hφ.eq_iff hψ, hb]; push_cast; rw [map_pow]
  have hxv := (Valuation.pos_iff V.valuation).mpr hx0
  have hyv := (Valuation.pos_iff U.valuation).mpr hy0
  have hbv := (Valuation.pos_iff V.valuation).mpr hb0
  have hφb := (Valuation.pos_iff U.valuation).mpr ((map_ne_zero φ).mpr hb0')
  rcases Int.natAbs_eq m with h | h
  · have h1 : V.valuation (d * x ^ m) = (V.valuation b * V.valuation x) ^ m.natAbs := by
      rw [map_mul, hb, map_zpow₀, mul_pow]
      conv_lhs => rw [h, zpow_natCast, Int.natAbs_natCast]
    have h2 : U.valuation (φ d * y ^ m) = (U.valuation (φ b) * U.valuation y) ^ m.natAbs := by
      rw [map_mul, hUb, map_zpow₀, mul_pow]
      conv_lhs => rw [h, zpow_natCast, Int.natAbs_natCast]
    rw [h1, h2]
    refine ⟨fun h3 ↦ hx b⁻¹ ?_, fun h3 ↦ pow_lt_one₀ zero_le ?_ hn⟩
    · rw [pow_eq_one_iff_of_nonneg zero_le hn] at h3
      push_cast
      rw [map_inv₀]
      exact (inv_eq_of_mul_eq_one_right h3).symm
    · rw [pow_lt_one_iff hn] at h3
      have h4 := hlt b⁻¹ (inv_ne_zero hb0') (by
        push_cast
        rwa [map_inv₀, lt_inv_comm₀ hxv hbv, ← one_div, lt_div_iff₀ hxv])
      rw [map_inv₀, map_inv₀, lt_inv_comm₀ hyv hφb, ← one_div, lt_div_iff₀ hyv] at h4
      exact h4
  · have h1 : V.valuation (d * x ^ m) = (V.valuation b / V.valuation x) ^ m.natAbs := by
      rw [map_mul, hb, map_zpow₀, div_pow, div_eq_mul_inv]
      conv_lhs => rw [h, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have h2 : U.valuation (φ d * y ^ m) = (U.valuation (φ b) / U.valuation y) ^ m.natAbs := by
      rw [map_mul, hUb, map_zpow₀, div_pow, div_eq_mul_inv]
      conv_lhs => rw [h, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    rw [h1, h2]
    refine ⟨fun h3 ↦ hx b ?_, fun h3 ↦ pow_lt_one₀ zero_le ?_ hn⟩
    · rw [pow_eq_one_iff_of_nonneg zero_le hn] at h3
      exact ((div_eq_one_iff_eq hxv.ne').mp h3).symm
    · rw [pow_lt_one_iff hn, div_lt_one₀ hxv] at h3
      rw [div_lt_one₀ hyv]
      exact hgt b hb0' h3

/-- A good homomorphism extends to `F(x)` if the value of `x` is not a value of `F` and `y` lies in
the same cut. -/
theorem exists_value
    (hdiv : ∀ a : F, a ≠ 0 → ∀ n : ℕ, n ≠ 0 →
      ∃ b : F, V.valuation (a : L) = V.valuation (b : L) ^ n)
    {x : L} {y : M} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : ∀ c : F, V.valuation x ≠ V.valuation (c : L))
    (hlt : ∀ c : F, c ≠ 0 → V.valuation x < V.valuation (c : L) → U.valuation y < U.valuation (φ c))
    (hgt : ∀ c : F, c ≠ 0 → V.valuation (c : L) < V.valuation x →
      U.valuation (φ c) < U.valuation y) :
    ∃ (F' : Subfield L) (hF : F ≤ F') (φ' : F' →+* M), Good V U ψ φ' ∧
      (∀ a : F, φ' ⟨a, hF a.2⟩ = φ a) ∧ x ∈ F' ∧
      ∀ z ∈ F', z ≠ 0 → ∃ (c : F) (m : ℤ), c ≠ 0 ∧ V.valuation z = V.valuation (c * x ^ m) := by
  classical
  have key := fun {d : F} (hd : d ≠ 0) {m : ℤ} (hm : m ≠ 0) ↦
    hφ.valuation_mul_zpow hψ hdiv hx0 hy0 hx hlt hgt hd hm
  -- one monomial dominates
  have hdom : ∀ f : F[X], f ≠ 0 → ∃ (c : F) (i : ℕ), c ≠ 0 ∧
      V.valuation (f.eval₂ F.subtype x / (c * x ^ i)) = 1 ∧
      Rel V U ψ (f.eval₂ F.subtype x / (c * x ^ i)) (f.eval₂ φ y / (φ c * y ^ i)) := by
    intro f hf
    obtain ⟨i, hi, hmax⟩ := f.support.exists_max_image
      (fun n ↦ V.valuation (f.coeff n * x ^ n : L)) (support_nonempty.mpr hf)
    have hc : f.coeff i ≠ 0 := mem_support_iff.mp hi
    have hc' : (f.coeff i : L) ≠ 0 := fun h ↦ hc (Subtype.ext h)
    have hci : (f.coeff i * x ^ i : L) ≠ 0 := mul_ne_zero hc' (pow_ne_zero _ hx0)
    have hdi : φ (f.coeff i) * y ^ i ≠ 0 :=
      mul_ne_zero ((map_ne_zero φ).mpr hc) (pow_ne_zero _ hy0)
    have hsmall : ∀ j ∈ f.support.erase i,
        V.valuation ((f.coeff j * x ^ j) / (f.coeff i * x ^ i) : L) < 1 ∧
        U.valuation ((φ (f.coeff j) * y ^ j) / (φ (f.coeff i) * y ^ i)) < 1 := by
      intro j hj
      obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
      have hj0 : f.coeff j ≠ 0 := mem_support_iff.mp hj
      have h1 := key (div_ne_zero hj0 hc) (m := (j : ℤ) - i) (by omega)
      have h2 : ((f.coeff j / f.coeff i : F) : L) * x ^ ((j : ℤ) - i) =
          (f.coeff j * x ^ j) / (f.coeff i * x ^ i) := by
        rw [zpow_sub₀ hx0, zpow_natCast, zpow_natCast]; push_cast; rw [div_mul_div_comm]
      have h3 : φ (f.coeff j / f.coeff i) * y ^ ((j : ℤ) - i) =
          (φ (f.coeff j) * y ^ j) / (φ (f.coeff i) * y ^ i) := by
        rw [zpow_sub₀ hy0, zpow_natCast, zpow_natCast, map_div₀, div_mul_div_comm]
      rw [h2, h3] at h1
      have h4 : V.valuation ((f.coeff j * x ^ j) / (f.coeff i * x ^ i) : L) < 1 := by
        refine lt_of_le_of_ne ?_ h1.1
        rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).mpr hci)]
        exact hmax j hj
      exact ⟨h4, h1.2 h4⟩
    have h1 : f.eval₂ F.subtype x / (f.coeff i * x ^ i) =
        1 + ∑ j ∈ f.support.erase i, (f.coeff j * x ^ j) / (f.coeff i * x ^ i) := by
      rw [eval₂_eq_sum, sum_def, ← Finset.add_sum_erase _ _ hi, add_div, Finset.sum_div]
      congr 1
      exact div_self hci
    have h2 : f.eval₂ φ y / (φ (f.coeff i) * y ^ i) =
        1 + ∑ j ∈ f.support.erase i, (φ (f.coeff j) * y ^ j) / (φ (f.coeff i) * y ^ i) := by
      rw [eval₂_eq_sum, sum_def, ← Finset.add_sum_erase _ _ hi, add_div, Finset.sum_div]
      congr 1
      exact div_self hdi
    refine ⟨f.coeff i, i, hc, ?_, ?_⟩
    · rw [h1]
      refine (Valuation.map_add_eq_of_lt_left _ ?_).trans (map_one _)
      rw [map_one]
      exact Valuation.map_sum_lt _ one_ne_zero fun j hj ↦ (hsmall j hj).1
    · rw [h1, h2]
      exact Rel.one.add (Rel.sum _ _ _ fun j hj ↦
        Rel.of_lt hψ (hsmall j hj).1 (hsmall j hj).2)
  obtain ⟨F', hF, φ', h1, h2, h3, h4⟩ := exists_extension (φ := φ) hψ (x := x) (y := y)
    (fun s t ↦ ∃ (c : F) (i : ℕ), c ≠ 0 ∧ s = c * x ^ i ∧ t = φ c * y ^ i)
    (fun f hf ↦ by
      by_cases hf0 : f = 0
      · rw [hf0, eval₂_zero]
      obtain ⟨c, i, -, h, -⟩ := hdom f hf0
      rw [hf, zero_div, map_zero] at h
      exact absurd h zero_ne_one)
    (fun f hf ↦ by
      obtain ⟨c, i, hc, h, h'⟩ := hdom f (by rintro rfl; exact hf (eval₂_zero _ _))
      exact ⟨_, _, ⟨c, i, hc, rfl, rfl⟩,
        mul_ne_zero (fun h ↦ hc (Subtype.ext h)) (pow_ne_zero _ hx0),
        mul_ne_zero ((map_ne_zero φ).mpr hc) (pow_ne_zero _ hy0), h, h'⟩)
    (by
      rintro _ _ _ _ ⟨c, i, hc, rfl, rfl⟩ ⟨d, j, hd, rfl, rfl⟩ _ _ h
      have h2 : ((c / d : F) : L) * x ^ ((i : ℤ) - j) = (c * x ^ i) / (d * x ^ j) := by
        rw [zpow_sub₀ hx0, zpow_natCast, zpow_natCast]; push_cast; rw [div_mul_div_comm]
      have h3 : φ (c / d) * y ^ ((i : ℤ) - j) = (φ c * y ^ i) / (φ d * y ^ j) := by
        rw [zpow_sub₀ hy0, zpow_natCast, zpow_natCast, map_div₀, div_mul_div_comm]
      rw [← h2] at h ⊢
      rw [← h3]
      by_cases hij : (i : ℤ) - j = 0
      · rw [hij, zpow_zero, mul_one] at h ⊢
        rw [zpow_zero, mul_one]
        exact hφ _ h
      · obtain ⟨h4, h5⟩ := key (div_ne_zero hc hd) hij
        have h6 := lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr h) h4
        exact Rel.of_lt hψ h6 (h5 h6))
  refine ⟨F', hF, φ', h1, h2, h3, fun z hz hz0 ↦ ?_⟩
  obtain ⟨_, _, _, _, ⟨c, i, hc, rfl, rfl⟩, ⟨d, j, hd, rfl, rfl⟩, -, -, h⟩ := h4 z hz hz0
  refine ⟨c / d, (i : ℤ) - j, div_ne_zero hc hd, ?_⟩
  rw [h, zpow_sub₀ hx0, zpow_natCast, zpow_natCast]
  push_cast
  rw [div_mul_div_comm]

end Value

section Immediate

/-- If `u - w` is small compared to `w - α` for all `α` in a multiset, the products of the `u - α`
and of the `w - α` agree up to a factor with residue `1`. -/
theorem _root_.SectionConjecture.Standard.valuation_prod_sub_lt {A ι : Type*} [Field A]
    (S : ValuationSubring A) (e : ι → A) {u w : A} (s : Multiset ι)
    (h : ∀ α ∈ s, S.valuation (u - w) < S.valuation (w - e α)) :
    S.valuation ((s.map fun α ↦ u - e α).prod - (s.map fun α ↦ w - e α).prod) <
      S.valuation (s.map fun α ↦ w - e α).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    have h1 := h α (Multiset.mem_cons_self α s)
    have h2 := ih fun β hβ ↦ h β (Multiset.mem_cons_of_mem hβ)
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    set P := (s.map fun α ↦ u - e α).prod
    set Q := (s.map fun α ↦ w - e α).prod
    have hQ : 0 < S.valuation Q := zero_le.trans_lt h2
    have hw : 0 < S.valuation (w - e α) := zero_le.trans_lt h1
    have h3 : S.valuation (u - e α) = S.valuation (w - e α) := by
      rw [show u - e α = (w - e α) + (u - w) by ring]
      exact Valuation.map_add_eq_of_lt_left _ h1
    rw [show (u - e α) * P - (w - e α) * Q = (u - e α) * (P - Q) + (u - w) * Q by ring]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, map_mul, h3]
      exact mul_lt_mul_of_pos_left h2 hw
    · rw [map_mul, map_mul]
      exact mul_lt_mul_of_pos_right h1 hQ

theorem _root_.SectionConjecture.Standard.eval₂_comp_eq_prod_roots {F E A : Type*} [Field F]
    [Field E] [Field A] [IsAlgClosed E] (i : F →+* E) (e : E →+* A) (f : F[X]) (u : A) :
    f.eval₂ (e.comp i) u = e (i f.leadingCoeff) * ((f.map i).roots.map fun α ↦ u - e α).prod := by
  have h := (IsAlgClosed.splits (f.map i)).eq_prod_roots
  conv_lhs => rw [← eval₂_map, h]
  rw [leadingCoeff_map, eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map]
  simp

variable (hψ : ∀ b : V, V.valuation (b : L) < 1 → ψ b = 0) (hφ : Good V U ψ φ)
include hψ hφ

/-- A good homomorphism extends to `F(x)`, if `F` is relatively algebraically closed in `L`, `x` has
no best approximation in `F`, and `y` has the same approximations as `x`. -/
theorem exists_immediate [CharZero L] (hV : HasStableExtension V)
    (hU : HasStableExtension U) (hchar : ∀ n : ℕ, n ≠ 0 → V.valuation (n : L) = 1)
    (halg : ∀ z : L, IsAlgebraic F z → z ∈ F) {x : L} {y : M} (hx : x ∉ F)
    (hclose : ∀ a : F, ∃ b : F, V.valuation (x - b) < V.valuation (x - a))
    (hy : ∀ a b : F, V.valuation (x - b) < V.valuation (x - a) →
      U.valuation (y - φ b) < U.valuation (φ b - φ a)) :
    ∃ (F' : Subfield L) (hF : F ≤ F') (φ' : F' →+* M), Good V U ψ φ' ∧
      (∀ a : F, φ' ⟨a, hF a.2⟩ = φ a) ∧ x ∈ F' ∧
      ∀ z ∈ F', z ≠ 0 → ∃ c : F, V.valuation z = V.valuation (c : L) := by
  classical
  obtain ⟨SV, hSV, hsV⟩ := hV
  obtain ⟨SU, hSU, hsU⟩ := hU
  obtain ⟨e₁, e₂, he₁, he₂, he⟩ := hφ.exists_common hψ SV hSV SU hSU
  let E := AlgebraicClosure F
  let iL := algebraMap L (AlgebraicClosure L)
  let iM := algebraMap M (AlgebraicClosure M)
  have hltL : ∀ a b : L, SV.valuation (iL a) < SV.valuation (iL b) ↔
      V.valuation a < V.valuation b := fun a b ↦ by rw [valuation_map_lt_iff, hSV]
  have hltM : ∀ a b : M, SU.valuation (iM a) < SU.valuation (iM b) ↔
      U.valuation a < U.valuation b := fun a b ↦ by rw [valuation_map_lt_iff, hSU]
  have hcharS : ∀ n : ℕ, n ≠ 0 → SV.valuation (n : AlgebraicClosure L) = 1 := by
    intro n hn
    have h1 := hchar n hn
    have h2 := (valuation_map_eq_iff iL SV n 1).mpr (by rw [hSV, h1, map_one])
    simpa using h2
  -- each `α` algebraic over `F` is at least as far from `x` as some `a ∈ F`
  have hα : ∀ α : E, ∃ a : F, ∀ b : F, V.valuation (x - b) < V.valuation (x - a) →
      SV.valuation (iL x - iL b) < SV.valuation (iL b - e₁ α) ∧
      SU.valuation (iM y - iM (φ b)) < SU.valuation (iM (φ b) - e₂ α) := by
    intro α
    obtain ⟨t, ht, htc, htT⟩ := exists_orbit_average hcharS ⊤ (fun σ _ ↦ hsV σ) (e₁ α)
    obtain ⟨a, ha⟩ : ∃ a : L, iL a = t :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed t).mpr fun τ ↦ ht τ trivial
    have halgF : IsAlgebraic F (iL a) := by
      let T : Subfield (AlgebraicClosure L) :=
        (algebraicClosure F (AlgebraicClosure L)).toSubfield
      have hT : ∀ z, z ∈ T ↔ IsAlgebraic F z := fun z ↦ mem_algebraicClosure_iff
      rw [ha, ← hT]
      refine htT T fun σ _ ↦ (hT _).mpr ?_
      obtain ⟨f, hf, hfα⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) α
      refine ⟨f, hf, ?_⟩
      have h1 := congrArg ((σ : AlgebraicClosure L →+* AlgebraicClosure L).comp e₁) hfα
      rw [map_zero, aeval_def, hom_eval₂] at h1
      rw [aeval_def, ← h1]
      refine congrArg (fun g ↦ f.eval₂ g (σ (e₁ α))) (RingHom.ext fun c ↦ ?_)
      change _ = σ (e₁ (algebraMap F E c))
      rw [he₁]
      exact (σ.commutes (c : L)).symm
    have haF : a ∈ F := halg a
      ((isAlgebraic_algebraMap_iff (algebraMap L (AlgebraicClosure L)).injective).mp halgF)
    refine ⟨⟨a, haF⟩, fun b hb ↦ ?_⟩
    have h0 : SV.valuation (iL x - iL a) ≤ SV.valuation (iL x - e₁ α) := by
      rw [Valuation.map_sub_swap, Valuation.map_sub_swap _ (iL x) (e₁ α), ha]
      exact htc (iL x) fun σ _ ↦ σ.commutes x
    have h1 : SV.valuation (iL x - iL b) < SV.valuation (iL x - iL a) := by
      rw [← map_sub, ← map_sub, hltL]; exact hb
    have h2 : SV.valuation (iL b - e₁ α) = SV.valuation (iL x - e₁ α) := by
      rw [show iL b - e₁ α = (iL x - e₁ α) - (iL x - iL b) by ring]
      exact Valuation.map_sub_eq_of_lt_left _ (h1.trans_le h0)
    have h3 : SV.valuation (iL b - iL a) = SV.valuation (iL x - iL a) := by
      rw [show iL b - iL a = (iL x - iL a) - (iL x - iL b) by ring]
      exact Valuation.map_sub_eq_of_lt_left _ h1
    refine ⟨by rw [h2]; exact h1.trans_le h0, ?_⟩
    have h4 : SV.valuation (e₁ (algebraMap F E b - algebraMap F E ⟨a, haF⟩)) ≤
        SV.valuation (e₁ (algebraMap F E b - α)) := by
      rw [map_sub e₁, map_sub e₁, he₁, he₁]
      change SV.valuation (iL b - iL a) ≤ SV.valuation (iL b - e₁ α)
      rw [h3, h2]
      exact h0
    rw [valuation_map_le_iff, he, ← valuation_map_le_iff, map_sub e₂, map_sub e₂, he₂, he₂]
      at h4
    refine lt_of_lt_of_le ?_ h4
    change SU.valuation (iM y - iM (φ b)) < SU.valuation (iM (φ b) - iM (φ ⟨a, haF⟩))
    rw [← map_sub, ← map_sub, hltM]
    exact hy ⟨a, haF⟩ b hb
  -- hence `f(x)` is close to `f(b)` if `b` is close to `x`
  have key : ∀ f : F[X], f ≠ 0 → ∃ c : F,
      V.valuation (f.eval₂ F.subtype x - c) < V.valuation (c : L) ∧
      U.valuation (f.eval₂ φ y - φ c) < U.valuation (φ c) := by
    intro f hf
    choose a ha using hα
    have hb : ∀ s : Multiset E, ∃ b : F, ∀ α ∈ s, V.valuation (x - b) < V.valuation (x - a α) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | cons α s ih =>
        obtain ⟨b, hb⟩ := ih
        obtain ⟨b', hb'⟩ := hclose (a α)
        rcases le_total (V.valuation (x - b)) (V.valuation (x - b')) with h | h
        · exact ⟨b, fun β hβ ↦ (Multiset.mem_cons.mp hβ).elim
            (fun h' ↦ h' ▸ h.trans_lt hb') (hb β)⟩
        · exact ⟨b', fun β hβ ↦ (Multiset.mem_cons.mp hβ).elim
            (fun h' ↦ h' ▸ hb') fun h' ↦ h.trans_lt (hb β h')⟩
    set s := (f.map (algebraMap F E)).roots
    obtain ⟨b, hb⟩ := hb s
    have hlc := leadingCoeff_ne_zero.mpr hf
    have hc₁ : e₁.comp (algebraMap F E) = iL.comp F.subtype := RingHom.ext he₁
    have hc₂ : e₂.comp (algebraMap F E) = iM.comp φ := RingHom.ext he₂
    refine ⟨f.eval b, ?_, ?_⟩
    · have h1 := valuation_prod_sub_lt SV e₁ s fun α hα ↦ (ha α b (hb α hα)).1
      have h2 : ∀ u : L, iL (f.eval₂ F.subtype u) =
          e₁ (algebraMap F E f.leadingCoeff) * (s.map fun α ↦ iL u - e₁ α).prod := fun u ↦ by
        rw [hom_eval₂, ← hc₁, eval₂_comp_eq_prod_roots]
      have h3 : ((f.eval b : F) : L) = f.eval₂ F.subtype b := by
        rw [← F.subtype_apply (f.eval b), ← eval₂_hom]; rfl
      rw [h3, ← hltL, map_sub, h2, h2, ← mul_sub, map_mul, map_mul]
      exact mul_lt_mul_of_pos_left h1 ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero e₁).mpr
        ((_root_.map_ne_zero _).mpr hlc)))
    · have h1 := valuation_prod_sub_lt SU e₂ s fun α hα ↦ (ha α b (hb α hα)).2
      have h2 : ∀ u : M, iM (f.eval₂ φ u) =
          e₂ (algebraMap F E f.leadingCoeff) * (s.map fun α ↦ iM u - e₂ α).prod := fun u ↦ by
        rw [hom_eval₂, ← hc₂, eval₂_comp_eq_prod_roots]
      rw [← eval₂_hom, ← hltM, map_sub, h2, h2, ← mul_sub, map_mul, map_mul]
      exact mul_lt_mul_of_pos_left h1 ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero e₂).mpr
        ((_root_.map_ne_zero _).mpr hlc)))
  refine hφ.exists_extension_of_forall hψ (x := x) (y := y) (fun f hf ↦ ?_) fun f hf ↦ ?_
  · by_cases hf0 : f = 0
    · rw [hf0, eval₂_zero]
    · exact absurd (halg x ⟨f, hf0, hf⟩) hx
  · obtain ⟨c, h1, h2⟩ := key f (by rintro rfl; exact hf (eval₂_zero _ _))
    have hcv : 0 < V.valuation (c : L) := zero_le.trans_lt h1
    have hc : (c : L) ≠ 0 := (Valuation.pos_iff _).mp hcv
    have hc' : c ≠ 0 := fun h ↦ hc (by rw [h]; rfl)
    have hφc : φ c ≠ 0 := (_root_.map_ne_zero φ).mpr hc'
    have h3 : V.valuation (f.eval₂ F.subtype x / c - 1) < 1 := by
      rwa [div_sub_one hc, map_div₀, div_lt_one₀ hcv]
    have h4 : U.valuation (f.eval₂ φ y / φ c - 1) < 1 := by
      rwa [div_sub_one hφc, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr hφc)]
    refine ⟨c, hc', ?_, Rel.one.of_sub_lt hψ h3 h4⟩
    have := Valuation.map_add_eq_of_lt_right V.valuation (x := f.eval₂ F.subtype x / c - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this

end Immediate

end Good

end SectionConjecture.Standard.PartialEmbedding
