import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Place.Approximation

/-!
# A criterion for extending a reciprocity law to intersecting supports

By approximation, a bimultiplicative pairing of rational functions which vanishes for
disjoint divisors is determined one common place at a time. At each place it suffices to
test pairs with that unique common pole and equal, sufficiently large pole orders.
This is used for the tame symbol in the construction of the Weil pairing in draft §5.
-/

namespace SectionConjecture.WeilPairing

open TauCeti TauCeti.Divisor

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem exists_unit_ord_indicator (P : TauCeti.Place k F)
    (s : Finset (TauCeti.Place k F)) (a : ℤ) :
    ∃ u : Fˣ, P.ord (u : F) = a ∧ ∀ Q ∈ s, Q ≠ P → Q.ord (u : F) = 0 := by
  classical
  obtain ⟨u, hu, hord⟩ := TauCeti.Place.exists_ne_zero_forall_mem_ord_eq (insert P s)
    (fun Q ↦ if Q = P then a else 0)
  exact ⟨Units.mk0 u hu, by simpa using hord P (Finset.mem_insert_self _ _),
    fun Q hQ hne ↦ by simpa [hne] using hord Q (Finset.mem_insert_of_mem hQ)⟩

private theorem pairing_congr_left (hF : TauCeti.IsFunctionField k F)
    (B : Fˣ →* Fˣ →* kˣ)
    (hdisj : ∀ f g : Fˣ, Disjoint (principal hF f).support (principal hF g).support → B f g = 1)
    {f f' g : Fˣ} (h : ∀ Q : TauCeti.Place k F, Q.ord (g : F) ≠ 0 →
      Q.ord (f : F) = Q.ord (f' : F)) : B f g = B f' g := by
  have hb : B (f / f') g = 1 := hdisj _ _ (Finset.disjoint_left.mpr fun Q hf hg ↦ by
    have he := h Q ((mem_support_principal_iff hF).mp hg)
    apply (mem_support_principal_iff hF).mp hf
    rw [Units.val_div_eq_div_val, Q.ord_div f.ne_zero f'.ne_zero, he, sub_self])
  have he := DFunLike.congr_fun (map_div B f f') g
  change B (f / f') g = B f g / B f' g at he
  exact div_eq_one.mp (he.symm.trans hb)

private theorem pairing_eq_zpow_of_supported_at (hF : TauCeti.IsFunctionField k F)
    (B : Fˣ →* Fˣ →* kˣ)
    (hdisj : ∀ f g : Fˣ, Disjoint (principal hF f).support (principal hF g).support → B f g = 1)
    (P : TauCeti.Place k F) {f g u v : Fˣ}
    (hfg : ∀ Q ≠ P, Q.ord (f : F) = 0 ∨ Q.ord (g : F) = 0)
    (hu : P.ord (u : F) = 1) (hv : P.ord (v : F) = 1)
    (hug : ∀ Q ≠ P, Q.ord (g : F) ≠ 0 → Q.ord (u : F) = 0)
    (hvu : ∀ Q ≠ P, Q.ord (u : F) ≠ 0 → Q.ord (v : F) = 0) :
    B f g = B u v ^ (P.ord (f : F) * P.ord (g : F)) := by
  have hleft : B f g = B (u ^ P.ord (f : F)) g := by
    apply pairing_congr_left hF B hdisj
    intro Q hQ
    rw [Units.val_zpow_eq_zpow_val, Q.ord_zpow]
    by_cases h : Q = P
    · subst Q
      rw [hu, mul_one]
    · rw [hug Q h hQ, mul_zero]
      exact (hfg Q h).resolve_right hQ
  have hright : B u g = B u (v ^ P.ord (g : F)) := by
    apply pairing_congr_left hF B.flip (fun a b hd ↦ hdisj b a hd.symm)
    intro Q hQ
    rw [Units.val_zpow_eq_zpow_val, Q.ord_zpow]
    by_cases h : Q = P
    · subst Q
      rw [hv, mul_one]
    · rw [hvu Q h hQ, mul_zero]
      by_contra hg
      exact hQ (hug Q h hg)
  rw [hleft, map_zpow, MonoidHom.zpow_apply, hright, map_zpow, ← zpow_mul, mul_comm]

/-- At one possible common place, two consecutive sufficiently large equal pole orders
determine the disjoint-support identity for arbitrary orders at that place. -/
theorem pairing_eq_one_of_large_equal_poles_at (hF : TauCeti.IsFunctionField k F)
    (B : Fˣ →* Fˣ →* kˣ)
    (hdisj : ∀ f g : Fˣ, Disjoint (principal hF f).support (principal hF g).support → B f g = 1)
    (P : TauCeti.Place k F)
    (hlarge : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ f g : Fˣ,
      P.ord (f : F) = -(n : ℤ) ∧ P.ord (g : F) = -(n : ℤ) ∧
        (∀ Q ≠ P, Q.ord (f : F) = 0 ∨ Q.ord (g : F) = 0) ∧ B f g = 1)
    {f g : Fˣ} (hfg : ∀ Q ≠ P, Q.ord (f : F) = 0 ∨ Q.ord (g : F) = 0) :
    B f g = 1 := by
  classical
  obtain ⟨N, hN⟩ := hlarge
  obtain ⟨f₀, g₀, hf₀, hg₀, hfg₀, hb₀⟩ := hN N le_rfl
  obtain ⟨f₁, g₁, hf₁, hg₁, hfg₁, hb₁⟩ := hN (N + 1) (Nat.le_succ N)
  let s := (principal hF g).support ∪ ((principal hF g₀).support ∪ (principal hF g₁).support)
  obtain ⟨u, hu, huoff⟩ := exists_unit_ord_indicator P s 1
  obtain ⟨v, hv, hvoff⟩ := exists_unit_ord_indicator P (principal hF u).support 1
  have hvu (Q : TauCeti.Place k F) (hQP : Q ≠ P) (hQ : Q.ord (u : F) ≠ 0) :
      Q.ord (v : F) = 0 := hvoff Q ((mem_support_principal_iff hF).mpr hQ) hQP
  have compare {x y : Fˣ} (hxy : ∀ Q ≠ P, Q.ord (x : F) = 0 ∨ Q.ord (y : F) = 0)
      (hs : (principal hF y).support ⊆ s) :
      B x y = B u v ^ (P.ord (x : F) * P.ord (y : F)) :=
    pairing_eq_zpow_of_supported_at hF B hdisj P hxy hu hv
      (fun Q hQP hQ ↦ huoff Q (hs ((mem_support_principal_iff hF).mpr hQ)) hQP) hvu
  have hpow (m : ℕ) {x y : Fˣ} (hx : P.ord (x : F) = -(m : ℤ))
      (hy : P.ord (y : F) = -(m : ℤ))
      (hxy : ∀ Q ≠ P, Q.ord (x : F) = 0 ∨ Q.ord (y : F) = 0)
      (hs : (principal hF y).support ⊆ s) (hb : B x y = 1) :
      B u v ^ (m ^ 2) = 1 := by
    have he := compare hxy hs
    rw [hb, hx, hy, neg_mul_neg, ← pow_two, ← Nat.cast_pow, zpow_natCast] at he
    exact he.symm
  have hpow₀ := hpow N hf₀ hg₀ hfg₀
    (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right) hb₀
  have hpow₁ := hpow (N + 1) hf₁ hg₁ hfg₁
    (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right) hb₁
  have hcop := Nat.Coprime.pow 2 2 (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right N))
  have hdvd := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hpow₀)
    (orderOf_dvd_iff_pow_eq_one.mpr hpow₁)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
  rw [compare hfg Finset.subset_union_left, orderOf_eq_one_iff.mp hdvd, one_zpow]

/-- A multiplicative pairing trivial on disjoint principal divisors is trivial everywhere
if at each place it is trivial on pairs with every sufficiently large equal pole order
and no other common place. -/
theorem pairing_eq_one_of_large_equal_poles (hF : TauCeti.IsFunctionField k F)
    (B : Fˣ →* Fˣ →* kˣ)
    (hdisj : ∀ f g : Fˣ, Disjoint (principal hF f).support (principal hF g).support → B f g = 1)
    (hlarge : ∀ P : TauCeti.Place k F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ f g : Fˣ,
      P.ord (f : F) = -(n : ℤ) ∧ P.ord (g : F) = -(n : ℤ) ∧
        (∀ Q ≠ P, Q.ord (f : F) = 0 ∨ Q.ord (g : F) = 0) ∧ B f g = 1)
    (f g : Fˣ) : B f g = 1 := by
  classical
  let s := (principal hF g).support
  choose u hu ho using fun P : TauCeti.Place k F ↦ exists_unit_ord_indicator P s (P.ord (f : F))
  have hb (P : TauCeti.Place k F) : B (u P) g = 1 := by
    apply pairing_eq_one_of_large_equal_poles_at hF B hdisj P (hlarge P)
    intro Q hQP
    by_cases hQ : Q ∈ s
    · exact Or.inl (ho P Q hQ hQP)
    · exact Or.inr (not_ne_iff.mp fun hn ↦ hQ ((mem_support_principal_iff hF).mpr hn))
  let a := ∏ P ∈ s, u P
  have he : B f g = B a g := by
    apply pairing_congr_left hF B hdisj
    intro Q hQ
    have hQs : Q ∈ s := (mem_support_principal_iff hF).mpr hQ
    change Q.ord (f : F) = Q.ord ((Units.coeHom F) (∏ P ∈ s, u P))
    rw [map_prod]
    change Q.ord (f : F) = Q.ord (∏ P ∈ s, (u P : F))
    rw [Q.ord_prod _ (fun P _ ↦ (u P).ne_zero),
      Finset.sum_eq_single_of_mem Q hQs (fun P _ hn ↦ ho P Q hQs hn.symm)]
    exact (hu Q).symm
  let e : Fˣ →* kˣ := B.flip g
  change B f g = e a at he
  rw [he, show e a = ∏ P ∈ s, e (u P) from map_prod e u s]
  exact Finset.prod_eq_one fun P _ ↦ hb P

end SectionConjecture.WeilPairing
