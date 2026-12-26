import SectionConjecture.Standard.TatePairing

/-!
# The Weil pairing is the deck action on Kummer roots

Let `L/F` be a finite extension of function fields of one variable over an algebraically closed
field `k`, and let `α` be Abel data for `F` with values in `A` (`AbelIso`), for example an
Abel–Jacobi map of the curve of `F`. Suppose that `α` becomes divisible by `m n` on `L`: there is
a map `β` from the places of `L` to `A` that kills principal divisors, with
`α(R|_F) = m n β(R) + c₀`. This is the situation of a cover pulled back from multiplication by
`m n` along the Abel map. An automorphism `τ` of `L/F` with `β(τ R) = β(R) + t` is the deck
transformation "translation by `t`".

* `weilPairing_eq_of_deck`: if `div a = n D` on `F`, `u ^ n = a` in `L` and `τ u = c u`, then
  `e_n(m t, [D]) = c`.
* `apply_root_eq_of_weilPairing_eq_zero`: so `τ` fixes the root `u` if `e_n(m t, [D]) = 0`.

This is the comparison of the Weil pairing with Kummer theory (D. Mumford, *Abelian Varieties*,
§20, pp. 183–185; J. S. Milne, *Abelian Varieties*, §16), for the pairing of
`Standard/WeilPairing.lean`, which is defined by `f(E) / g(D)`.

Proof. Take a place `Q` of `L` off the support of `div u`, and divide `τ Q - Q` by `n`:
`div w = τ Q - Q - n Y` with `Y` disjoint from `div u`. For `E` the pushforward of `Y` to `F` and `g`
the inverse of the norm of `w`, `div g = n E`, and Weil reciprocity on `L` with the projection
formulas gives `g(D) / a(E) = c`. The Abel sum of `E` is `m n Σ_β Y = m (β(τ Q) - β(Q)) = m t`.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti TauCeti.Divisor TauCeti.AlgebraicGeometry AbelKummer WeilReciprocity WeilPairing

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [FiniteDimensional F L]

/-- The action of an automorphism of `L/F` on the places of `L`: `ord_{τ Q} f = ord_Q (τ⁻¹ f)`. -/
abbrev deckPlace (τ : Gal(L/F)) (Q : TauCeti.Place k L) : TauCeti.Place k L :=
  TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) τ.toRingEquiv
    (fun c ↦ (τ.restrictScalars k).commutes c) Q

omit [IsAlgClosed k] in
/-- `τ Q` and `Q` lie over the same place of `F`. -/
theorem restrict_deckPlace (τ : Gal(L/F)) (Q : TauCeti.Place k L) :
    (deckPlace τ Q).restrict k F = Q.restrict k F := by
  refine (TauCeti.Place.restrict_eq_iff_exists_ord_eq k F (deckPlace τ Q) _).2
    ⟨TauCeti.Place.ramificationIdx F Q, TauCeti.Place.ramificationIdx_pos F Q, fun f ↦ ?_⟩
  change Q.ord (τ.symm (algebraMap F L f)) =
    (TauCeti.Place.ramificationIdx F Q : ℤ) * (Q.restrict k F).ord f
  rw [τ.symm.commutes f, TauCeti.Place.ord_algebraMap_restrict k F Q f]

omit [FiniteDimensional F L] in
/-- **Reciprocity for an eigenfunction.** If `τ u = c u`, there are a place `Q`, a divisor `Y` of
degree zero with support disjoint from `div u`, and a function `w` with
`div w = τ Q - Q - n Y` and `w(div u) u(Y)^n = c⁻¹`. -/
theorem exists_deck_reciprocity (hL : IsFunctionField k L) {n : ℕ} (hn : n ≠ 0) (u : Lˣ)
    (τ : Gal(L/F)) (c : kˣ)
    (hu : Units.map (τ : L →* L) u = Units.map (algebraMap k L).toMonoidHom c * u) :
    ∃ (Q : TauCeti.Place k L) (Y : TauCeti.Divisor k L) (w : Lˣ),
      degree Y = 0 ∧ Disjoint Y.support (principal hL u).support ∧
        principal hL w = Finsupp.single (deckPlace τ Q) 1 - Finsupp.single Q 1 - (n : ℤ) • Y ∧
        IsUnitAtSupport (principal hL u) w ∧
        eval (principal hL u) w * eval Y u ^ n = c⁻¹ := by
  have : Infinite (TauCeti.Place k L) := TauCeti.Place.infinite hL
  have hτ (x : k) : τ.toRingEquiv (algebraMap k L x) = algebraMap k L (RingEquiv.refl k x) :=
    (τ.restrictScalars k).commutes x
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset (principal hL u).support
  let B : TauCeti.Divisor k L := Finsupp.single Q 1
  let A : TauCeti.Divisor k L := transport (RingEquiv.refl k) τ.toRingEquiv hτ B
  have hA : A = Finsupp.single (deckPlace τ Q) 1 :=
    transport_single (RingEquiv.refl k) τ.toRingEquiv hτ Q 1
  have hr (P : TauCeti.Place k L) : P.degree = 1 :=
    P.degree_eq_one_of_isAlgClosed_of_isFunctionField hL
  have hBdeg : degree B = 1 := by simp [B, degree_single, hr]
  have hAdeg : degree A = 1 :=
    (degree_transport (RingEquiv.refl k) τ.toRingEquiv hτ B).trans hBdeg
  -- divide `τ Q - Q` by `n` and move the quotient off `div u`
  obtain ⟨Y₀, hY₀, w₀, hw₀⟩ := PicardDivisible.exists_principal_eq_sub_nsmul hL hn (A - B)
    (by rw [degree_sub, hAdeg, hBdeg, sub_self])
  obtain ⟨Y, hmove, hdisj⟩ :=
    exists_linearlyEquivalent_disjoint_support hL Y₀ (principal hL u).support
  obtain ⟨g, hg⟩ := (linearlyEquivalent_iff hL).mp hmove
  have hw : principal hL (w₀ * g ^ (n : ℤ)) = A - B - (n : ℤ) • Y := by
    rw [principal_mul, principal_zpow, hw₀, hg, smul_sub]
    abel
  -- `u` has no zero or pole at `Q`, at `τ Q`, or on `Y`
  have hBu : IsUnitAtSupport B u :=
    isUnitAtSupport_single (not_ne_iff.mp ((mem_support_principal_iff hL).not.mp hQ)) 1
  have hAu' : IsUnitAtSupport A (Units.map (τ : L →* L) u) :=
    isUnitAtSupport_transport (RingEquiv.refl k) τ.toRingEquiv hτ hBu
  have hAu : IsUnitAtSupport A u := by
    rw [isUnitAtSupport_iff_disjoint hL, hu, principal_mul, principal_eq_zero_of_isAlgebraic hL
      (isAlgebraic_algebraMap (c : k)), zero_add] at hAu'
    exact (isUnitAtSupport_iff_disjoint hL A u).mpr hAu'
  have hYu : IsUnitAtSupport Y u := (isUnitAtSupport_iff_disjoint hL Y u).mpr hdisj
  have hwu : IsUnitAtSupport (principal hL (w₀ * g ^ (n : ℤ))) u :=
    hw ▸ ((hAu.sub hBu).sub (hYu.zsmul (n : ℤ)))
  have hdwu : Disjoint (principal hL u).support (principal hL (w₀ * g ^ (n : ℤ))).support :=
    ((isUnitAtSupport_iff_disjoint hL _ _).mp hwu).symm
  -- `u(τ Q) = c⁻¹ u(Q)`
  have hvalue : eval A (Units.map (τ : L →* L) u) = eval B u :=
    eval_transport (RingEquiv.refl k) τ.toRingEquiv hτ hr B u
  have hAconst : IsUnitAtSupport A (Units.map (algebraMap k L).toMonoidHom c) :=
    fun P _ ↦ P.ord_algebraMap (c : k)
  rw [hu, eval_mul hAconst hAu, show eval A (Units.map (algebraMap k L).toMonoidHom c) =
    c ^ degree A from eval_algebraMap hr A c, hAdeg, zpow_one] at hvalue
  refine ⟨Q, Y, w₀ * g ^ (n : ℤ),
    (degree_eq_of_linearlyEquivalent hL hmove).symm.trans hY₀, hdisj, by rwa [← hA],
    (isUnitAtSupport_iff_disjoint hL _ _).mpr hdwu, ?_⟩
  rw [WeilReciprocity.eval_principal_comm hL hdwu, hw, eval_sub, eval_sub, eval_zsmul,
    zpow_natCast, div_mul_cancel, ← hvalue, div_mul_eq_div_div_swap, div_self', one_div]

/-- **The Weil pairing is the deck action on Kummer roots.** Let `α` be Abel data for `F` and `β` a
map on the places of `L` that kills principal divisors, with `α(R|_F) = m n β(R) + c₀`. Let `τ` be
an automorphism of `L/F` with `β(τ R) = β(R) + t`. If `div a = n D`, `u ^ n = a` in `L` and
`τ u = c u`, then `e_n(m t, [D]) = c`. -/
theorem weilPairing_eq_of_deck {hF : IsFunctionField k F} (hL : IsFunctionField k L)
    {A : Type*} [AddCommGroup A] (ab : AbelIso hF A) {m n : ℕ} [NeZero (n : k)]
    (β : TauCeti.Place k L → A) (c₀ : A)
    (hβ : ∀ R : TauCeti.Place k L, ab.α (R.restrict k F) = (m * n) • β R + c₀)
    (hβp : ∀ w : Lˣ, abelSum β (principal hL w) = 0)
    (τ : Gal(L/F)) (t : A) (hτ : ∀ R : TauCeti.Place k L, β (deckPlace τ R) = β R + t)
    {D : TauCeti.Divisor k F} (hD : degree D = 0) {a : Fˣ}
    (ha : principal hF a = (n : ℤ) • D) {u : Lˣ} (hu : u ^ n = mapU F L a) {c : kˣ}
    (hc : Units.map (τ : L →* L) u = Units.map (algebraMap k L).toMonoidHom c * u)
    {x y : AddSubgroup.torsionBy A (n : ℤ)} (hx : (x : A) = m • t)
    (hy : (y : A) = abelSum ab.α D) :
    ((Additive.toMul (ab.weilPairing n x y) : rootsOfUnity n k) : kˣ) = c := by
  classical
  have hn : n ≠ 0 := (NeZero.of_neZero_natCast k).out
  obtain ⟨Q, Y, w, hY, hdisj, hw, hwu, hval⟩ := exists_deck_reciprocity hL hn u τ c hc
  -- `div u` is the pullback of `D`
  have hcon : principal hL u = conorm k L D := by
    refine WeilDivisor.ext fun R ↦ ?_
    have h : (n : ℤ) • principal hL u = (n : ℤ) • conorm k L D := by
      rw [← principal_zpow, zpow_natCast, hu, ← map_zsmul, ← ha, conorm_principal k L hF hL]
    have h' := congrArg (fun E : TauCeti.Divisor k L ↦ E.coeff R) h
    simp only [WeilDivisor.coeff_zsmul] at h'
    exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hn) h'
  rw [hcon] at hdisj hwu hval
  have hpush (R : TauCeti.Place k L) (b : ℤ) :
      divisorNorm k F L (Finsupp.single R b) = Finsupp.single (R.restrict k F) b :=
    Finsupp.mapDomain_single (f := fun R : TauCeti.Place k L ↦ R.restrict k F)
  -- `E`, the pushforward of `Y`, with `div g = n E` for `g = N(w)⁻¹`
  have hg : principal hF (normU F w)⁻¹ = (n : ℤ) • divisorNorm k F L Y := by
    rw [principal_inv, principal_normU hF hL, hw, map_sub, map_sub, hpush, hpush,
      restrict_deckPlace, sub_self, zero_sub, neg_neg, map_zsmul]
  have hE : degree (divisorNorm k F L Y) = 0 := by
    have h := degree_principal hF (normU F w)⁻¹
    rw [hg, degree_zsmul] at h
    exact (mul_eq_zero.mp h).resolve_left (Int.ofNat_ne_zero.mpr hn)
  have hdis : Disjoint (divisorNorm k F L Y).support D.support := by
    refine Finset.disjoint_left.mpr fun P hP hPD ↦ ?_
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (f := fun R : TauCeti.Place k L ↦ R.restrict k F) (s := Y) hP)
    exact Finset.disjoint_left.mp hdisj hR ((mem_support_conorm_iff k L).mpr hPD)
  -- its Abel sum is `m t`
  have hsum (Z : TauCeti.Divisor k L) : abelSum ab.α (divisorNorm k F L Z) =
      (m * n) • abelSum β Z + degree Z • c₀ := by
    induction Z using Finsupp.induction_linear with
    | zero => simp
    | add Z₁ Z₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂, add_smul, smul_add]
      abel
    | single R b =>
      rw [hpush, abelSum_single, abelSum_single, hβ, degree_single,
        R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL, Nat.cast_one, mul_one, smul_add,
        smul_comm]
  have hEx : abelSum ab.α (divisorNorm k F L Y) = x := by
    have h := hβp w
    rw [hw, map_sub, map_sub, map_zsmul, abelSum_single, abelSum_single, one_smul, one_smul, hτ,
      add_sub_cancel_left, sub_eq_zero, natCast_zsmul] at h
    rw [hsum, hY, zero_smul, add_zero, mul_smul, ← h, hx]
  have hadm : Admissible hF n (divisorNorm k F L Y) D (normU F w)⁻¹ a := ⟨hE, hD, hg, ha, hdis⟩
  have hcls {E : TauCeti.Divisor k F} (hE : degree E = 0)
      {z : AddSubgroup.torsionBy A (n : ℤ)} (hz : abelSum ab.α E = z) :
      cls hF E hE = (torsionMap ab.equiv.symm.toAddMonoidHom n z : Pic0 hF) := by
    rw [coe_torsionMap]
    exact ab.equiv.injective ((ab.equiv_cls E hE).trans
      (hz.trans (ab.equiv.apply_symm_apply (z : A)).symm))
  rw [AbelIso.weilPairing_apply, WeilPairing.weilPairing_eq hadm (hcls hE hEx)
    (hcls hD hy.symm), Cover.eval_push hF hL, ← hu, ← zpow_natCast u, eval_zpow, zpow_natCast,
    eval_inv, Cover.eval_normU hF hL D w hwu, div_eq_mul_inv, ← mul_inv, hval, inv_inv]

/-- **A deck transformation orthogonal to `[D]` fixes the Kummer root.** In the situation of
`weilPairing_eq_of_deck`, `τ` fixes the root `u` of `a` if `e_n(m t, [D]) = 0`. -/
theorem apply_root_eq_of_weilPairing_eq_zero {hF : IsFunctionField k F}
    (hL : IsFunctionField k L) {A : Type*} [AddCommGroup A] (ab : AbelIso hF A) {m n : ℕ}
    [NeZero (n : k)] (β : TauCeti.Place k L → A) (c₀ : A)
    (hβ : ∀ R : TauCeti.Place k L, ab.α (R.restrict k F) = (m * n) • β R + c₀)
    (hβp : ∀ w : Lˣ, abelSum β (principal hL w) = 0)
    (τ : Gal(L/F)) (t : A) (hτ : ∀ R : TauCeti.Place k L, β (deckPlace τ R) = β R + t)
    {D : TauCeti.Divisor k F} (hD : degree D = 0) {a : Fˣ}
    (ha : principal hF a = (n : ℤ) • D) {u : L} (hu : u ^ n = algebraMap F L a)
    {x y : AddSubgroup.torsionBy A (n : ℤ)} (hx : (x : A) = m • t)
    (hy : (y : A) = abelSum ab.α D) (h0 : ab.weilPairing n x y = 0) : τ u = u := by
  have hn : n ≠ 0 := (NeZero.of_neZero_natCast k).out
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hu
    exact (map_ne_zero (algebraMap F L)).mpr a.ne_zero hu.symm
  -- `τ u / u` is an `n`-th root of unity, so a constant `c`
  have hpow : (τ u / u) ^ n = 1 := by
    rw [div_pow, ← map_pow, hu, τ.commutes, div_self ((map_ne_zero _).mpr a.ne_zero)]
  have halg : IsAlgebraic k (τ u / u) :=
    ⟨Polynomial.X ^ n - 1, Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) 1, by
      simp [hpow]⟩
  have := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  obtain ⟨c, hc⟩ : ∃ c : k, algebraMap k L c = τ u / u := IntermediateField.mem_bot.mp
    (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin k {τ u / u}) ▸
      IntermediateField.mem_adjoin_simple_self k (τ u / u))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    rw [← hc, zero_pow hn] at hpow
    exact zero_ne_one hpow
  have hτu : τ u = algebraMap k L c * u := by rw [hc, div_mul_cancel₀ _ hu0]
  have h := weilPairing_eq_of_deck hL ab β c₀ hβ hβp τ t hτ hD ha (u := Units.mk0 u hu0)
    (Units.ext hu) (c := Units.mk0 c hc0) (Units.ext hτu) hx hy
  rw [h0] at h
  have hc1 : c = 1 := (congrArg Units.val h).symm
  rw [hτu, hc1, map_one, one_mul]

end SectionConjecture.Standard
