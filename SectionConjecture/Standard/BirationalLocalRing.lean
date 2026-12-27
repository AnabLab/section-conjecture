import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Local rings of birational algebras, by Zariski's main theorem

Let `S` and `S'` be finitely generated subalgebras of a field `M`, `S` normal at a maximal ideal
`𝔭`. The main result `exists_mul_eq_of_forall_valuationSubring` is a criterion for `S'` to lie in
the local ring of `S` at `𝔭`, in terms of the valuation rings of `M` that contain `S` and `S'`. It
follows from Zariski's main theorem (Stacks Project, Tag 00Q9), applied to `S → S S'`.
-/

noncomputable section

namespace SectionConjecture.BirationalLocalRing

open IsLocalRing Polynomial

/-- A maximal ideal `q` of a noetherian finitely generated `S`-algebra `T`, with `T / q` integral
over `S`, that contains no other prime ideal in its fibre is isolated in its fibre. -/
theorem weaklyQuasiFiniteAt_of_forall_eq {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]
    [Algebra.FiniteType S T] [IsNoetherianRing T] (q : Ideal T) [q.IsMaximal]
    [Algebra.IsIntegral S (T ⧸ q)]
    (h : ∀ r : Ideal T, r.IsPrime → r ≤ q → q.under S ≤ r.under S → r = q) :
    Algebra.WeaklyQuasiFiniteAt S q := by
  rw [Algebra.weaklyQuasiFiniteAt_iff]
  let B := Localization.AtPrime q
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing q.primeCompl B inferInstance
  let I := (q.under S).map (algebraMap S B)
  have hI : I ≤ maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply S T B]
    exact (IsLocalization.AtPrime.under_maximalIdeal B q).ge hs
  have h1 : Algebra.FiniteType S (T ⧸ q) :=
    .of_surjective (Ideal.Quotient.mkₐ S q) Ideal.Quotient.mk_surjective
  have h2 : Module.Finite S (T ⧸ q) := Algebra.IsIntegral.finite
  have h3 : Module.Finite S (B ⧸ maximalIdeal B) := by
    let f : T ⧸ q →ₐ[S] B ⧸ maximalIdeal B :=
      Ideal.quotientMapₐ (maximalIdeal B) (IsScalarTower.toAlgHom S T B)
        (IsLocalization.AtPrime.under_maximalIdeal B q).ge
    have hf : Function.Surjective f := by
      intro b
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl b
      -- invert `s` modulo `q`
      obtain ⟨t, ht⟩ := Ideal.Quotient.exists_inv (I := q)
        (a := Ideal.Quotient.mk q s) (fun h => s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h))
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      refine ⟨Ideal.Quotient.mk q (x * t), ?_⟩
      change Ideal.Quotient.mk (maximalIdeal B) (algebraMap T B (x * t)) = _
      rw [Ideal.Quotient.eq]
      have h4 : (s : T) * t - 1 ∈ q := by
        rw [← Ideal.Quotient.eq, map_mul, map_one]
        exact ht
      have h5 : algebraMap T B (s * t - 1) ∈ maximalIdeal B :=
        (IsLocalization.AtPrime.under_maximalIdeal B q).ge h4
      have h6 : algebraMap T B (x * t) - IsLocalization.mk' B x s =
          IsLocalization.mk' B x s * algebraMap T B (s * t - 1) := by
        have h7 := IsLocalization.mk'_spec B x s
        rw [map_sub, map_mul, map_mul, map_one, ← h7]
        ring
      rw [h6]
      exact Ideal.mul_mem_left _ _ h5
    exact .of_surjective f.toLinearMap hf
  let g : (B ⧸ I) →ₐ[S] B ⧸ maximalIdeal B := Ideal.Quotient.factorₐ S hI
  have hg : Function.Surjective g := Ideal.Quotient.factor_surjective hI
  have : Module.Finite S (B ⧸ I) := by
    refine Module.finite_of_surjective_of_ker_le_nilradical g hg (fun x hx => ?_)
      (IsNoetherian.noetherian _)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : x ∈ maximalIdeal B := Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [mem_nilradical, nilpotent_iff_mem_prime]
    intro J hJ
    have h4 : (J.comap (Ideal.Quotient.mk I)).under T = q := by
      refine h _ inferInstance ?_ ?_
      · refine (Ideal.comap_mono (le_maximalIdeal_of_isPrime _)).trans ?_
        exact (IsLocalization.AtPrime.under_maximalIdeal B q).le
      · intro s hs
        change Ideal.Quotient.mk I (algebraMap T B (algebraMap S T s)) ∈ J
        rw [← IsScalarTower.algebraMap_apply,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hs)]
        exact zero_mem _
    have h5 : maximalIdeal B ≤ J.comap (Ideal.Quotient.mk I) := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q B, Ideal.map_le_iff_le_comap]
      exact h4.ge
    exact h5 hx'
  infer_instance

/-- In a finitely generated algebra over a local ring `O`, every element is a root, modulo a maximal
ideal over that of `O`, of a monic polynomial over `O`. -/
theorem exists_monic_aeval_mem {O S : Type*} [CommRing O] [IsLocalRing O] [CommRing S] [Algebra O S]
    [Algebra.FiniteType O S] (p : Ideal S) [p.IsMaximal]
    (hp : ∀ o ∈ maximalIdeal O, algebraMap O S o ∈ p) (s : S) :
    ∃ q : O[X], q.Monic ∧ aeval s q ∈ p := by
  let : Field (S ⧸ p) := Ideal.Quotient.field p
  have hloc : IsLocalHom (algebraMap O (S ⧸ p)) := ⟨fun o ho => by
    by_contra ho'
    exact ho.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr (hp o ho'))⟩
  let : Algebra (ResidueField O) (S ⧸ p) := (ResidueField.lift (algebraMap O (S ⧸ p))).toAlgebra
  have : IsScalarTower O (ResidueField O) (S ⧸ p) := .of_algebraMap_eq fun _ => rfl
  have h1 : Algebra.FiniteType O (S ⧸ p) :=
    .of_surjective (Ideal.Quotient.mkₐ O p) Ideal.Quotient.mk_surjective
  have h2 : Algebra.FiniteType (ResidueField O) (S ⧸ p) :=
    .of_restrictScalars_finiteType O (ResidueField O) (S ⧸ p)
  have h3 : Module.Finite (ResidueField O) (S ⧸ p) := finite_of_finite_type_of_isJacobsonRing _ _
  have h4 : Module.Finite O (S ⧸ p) := .trans (ResidueField O) _
  obtain ⟨q, hq, hq0⟩ := Algebra.IsIntegral.isIntegral (R := O) (Ideal.Quotient.mk p s)
  refine ⟨q, hq, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, aeval_def, hom_eval₂]
  exact hq0

variable {M : Type*} [Field M]

/-- A prime ideal of a subring of a field is the centre of a valuation ring. -/
theorem exists_valuationSubring_of_isPrime (T : Subring M) (q : Ideal T) [q.IsPrime] :
    ∃ u : ValuationSubring M, (∀ x ∈ T, x ∈ u) ∧ ∀ x : T, u.valuation x < 1 ↔ x ∈ q := by
  obtain ⟨u, hu, hloc⟩ := (LocalSubring.ofPrime T q).exists_le_valuationSubring
  have hle (x : M) (hx : x ∈ T) : x ∈ u := hu (LocalSubring.le_ofPrime _ _ hx)
  refine ⟨u, hle, fun x => ?_⟩
  have h1 : x ∉ q ↔ IsUnit (algebraMap T (LocalSubring.ofPrime T q).toSubring x) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff _ q]
    rfl
  rw [← not_iff_not, h1, ← isUnit_map_iff (Subring.inclusion hu)]
  have h2 := u.valuation_eq_one_iff ⟨x, hle x x.2⟩
  have h3 := u.valuation_le_one ⟨x, hle x x.2⟩
  refine Iff.trans ⟨fun h => h3.antisymm (not_lt.mp h), fun h => h.not_lt⟩ h2.symm

/-- If `T / r` is integral over `S` and `r` lies over a maximal ideal, then `r` is maximal. -/
theorem isMaximal_of_isIntegral_quotient {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]
    (r : Ideal T) [r.IsPrime] [h : Algebra.IsIntegral S (T ⧸ r)] (hr : (r.under S).IsMaximal) :
    r.IsMaximal := by
  rw [← Ideal.bot_quotient_isMaximal_iff]
  have h1 : (algebraMap S (T ⧸ r)).IsIntegral := fun x => h.isIntegral x
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap S (T ⧸ r)) h1 ⊥ ?_
  convert hr using 1
  ext s
  exact Ideal.Quotient.eq_zero_iff_mem

/-- `S[F] / r` is integral over `S` if the residues of the elements of `F` are. -/
theorem isIntegral_quotient_adjoin {S : Type*} [CommRing S] [Algebra S M] (F : Set M)
    (r : Ideal (Algebra.adjoin S F))
    (h : ∀ x (hx : x ∈ F), IsIntegral S (Ideal.Quotient.mk r ⟨x, Algebra.subset_adjoin hx⟩)) :
    Algebra.IsIntegral S (Algebra.adjoin S F ⧸ r) := by
  have h1 : (integralClosure S (Algebra.adjoin S F ⧸ r)).comap (Ideal.Quotient.mkₐ S r) = ⊤ := by
    rw [← top_le_iff, ← Algebra.adjoin_adjoin_coe_preimage, Algebra.adjoin_le_iff]
    rintro ⟨x, hx'⟩ hx
    exact h x hx
  refine ⟨fun x => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h2 : x ∈ (integralClosure S (Algebra.adjoin S F ⧸ r)).comap (Ideal.Quotient.mkₐ S r) :=
    h1 ▸ Algebra.mem_top
  exact h2

/-- **A birational local ring, by Zariski's main theorem.** Let `S` be a noetherian `O`-subalgebra
of the field `M`, and `S' = O[F]` a finitely generated one, both contained in the valuation ring
`w`. Suppose that

* the centre `𝔭` of `w` on `S` is a maximal ideal, and `S_𝔭` is integrally closed;
* the residues in `w` of the elements of `F` are integral over `O`;
* if a valuation ring `u ⊇ S, S'` has centre at least `𝔭` on `S` and at most the centre of `w` on
  `S'`, then it has the same centre as `w` on `S'`.

Then `S' ⊆ S_𝔭`.

Let `T = S[F]` and `q` the centre of `w` on `T`. By the last hypothesis, a prime ideal `r ⊆ q` of
`T` over `𝔭` contains the centre of `w` on `S'`, so `T / r` is integral over `S / 𝔭`, thus a field,
and `r = q`. So `T` is quasi-finite over `S` at `q`, and by Zariski's main theorem `T` is contained
in the localization of the integral closure of `S` at an element outside `q`. -/
theorem exists_mul_eq_of_forall_valuationSubring {O : Type*} [CommRing O] [Algebra O M]
    (S : Subalgebra O M) [IsNoetherianRing S] {F : Set M} (hF : F.Finite) (w : ValuationSubring M)
    (hSw : ∀ a ∈ S, a ∈ w) (hFw : ∀ a ∈ F, a ∈ w)
    (hmax : ∀ a ∈ S, w.valuation a = 1 → ∃ b ∈ S, w.valuation (a * b - 1) < 1)
    (halg : ∀ x ∈ F, ∃ p : O[X], p.Monic ∧ w.valuation (aeval x p) < 1)
    (hint : ∀ z : M, IsIntegral S z → ∃ a ∈ S, ∃ s ∈ S, w.valuation s = 1 ∧ z * s = a)
    (hu : ∀ u : ValuationSubring M, (∀ a ∈ S, a ∈ u) → (∀ a ∈ F, a ∈ u) →
      (∀ a ∈ S, w.valuation a < 1 → u.valuation a < 1) →
      (∀ a ∈ Algebra.adjoin O F, u.valuation a < 1 → w.valuation a < 1) →
      ∀ a ∈ Algebra.adjoin O F, w.valuation a < 1 → u.valuation a < 1) :
    ∀ x ∈ Algebra.adjoin O F, ∃ a ∈ S, ∃ s ∈ S, w.valuation s = 1 ∧ x * s = a := by
  let T : Subalgebra S M := Algebra.adjoin S F
  have hTw (x : M) (hx : x ∈ T) : x ∈ w := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hFw x hx
    | algebraMap a => exact hSw a a.2
    | add x y _ _ hx hy => exact w.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact w.mul_mem _ _ hx hy
  have hFT : Algebra.adjoin O F ≤ T.restrictScalars O :=
    Algebra.adjoin_le Algebra.subset_adjoin
  have hTft : Algebra.FiniteType S T := T.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨F, hF, rfl⟩)
  have hTn : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing S T
  let i : T →+* w := Subring.inclusion (S := T.toSubring) (T := w.toSubring) hTw
  let q : Ideal T := (maximalIdeal w).comap i
  have hq (x : T) : x ∈ q ↔ w.valuation (x : M) < 1 := w.valuation_lt_one_iff (i x)
  have hle1 (x : T) : w.valuation (x : M) ≤ 1 := (w.valuation_le_one_iff _).mpr (hTw x x.2)
  have hnq {x : T} (h : x ∉ q) : w.valuation (x : M) = 1 :=
    (hle1 x).antisymm (not_lt.mp ((hq x).not.mp h))
  -- `T / r` is a field for the prime ideals `r ⊆ q` over the centre of `w` on `S`
  have key (r : Ideal T) (hr : r.IsPrime) (hrq : r ≤ q) (hqr : q.under S ≤ r.under S) :
      r.IsMaximal ∧ Algebra.IsIntegral S (T ⧸ r) := by
    obtain ⟨u, hTu, hur⟩ := exists_valuationSubring_of_isPrime T.toSubring r
    have h1 := hu u (fun a ha => hTu a (T.algebraMap_mem ⟨a, ha⟩))
      (fun a ha => hTu a (Algebra.subset_adjoin ha)) (fun a ha haw => by
        have h2 : (⟨a, ha⟩ : S) ∈ q.under S := (hq (algebraMap S T ⟨a, ha⟩)).mpr haw
        exact (hur (algebraMap S T ⟨a, ha⟩)).mpr (hqr h2))
      (fun a ha hau => (hq ⟨a, hFT ha⟩).mp (hrq ((hur ⟨a, hFT ha⟩).mp hau)))
    have h2 : Algebra.IsIntegral S (T ⧸ r) := by
      refine isIntegral_quotient_adjoin F r fun x hx => ?_
      obtain ⟨p, hp, hpx⟩ := halg x hx
      have h4 : aeval x p ∈ Algebra.adjoin O F :=
        Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hx) (aeval_mem_adjoin_singleton O x)
      have h5 := h1 _ h4 hpx
      refine ⟨p.map (algebraMap O S), hp.map _, ?_⟩
      have h6 : (⟨aeval x p, hFT h4⟩ : T) =
          eval₂ ((algebraMap S T).comp (algebraMap O S)) ⟨x, Algebra.subset_adjoin hx⟩ p := by
        apply Subtype.ext
        change _ = T.val.toRingHom _
        rw [hom_eval₂]
        rfl
      have h7 : Ideal.Quotient.mk r (⟨aeval x p, hFT h4⟩ : T) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ((hur ⟨aeval x p, hFT h4⟩).mp h5)
      rw [h6, hom_eval₂] at h7
      rw [eval₂_map]
      exact h7
    refine ⟨?_, h2⟩
    have h3 : (r.under S).IsMaximal := by
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h => hr.one_notMem (by simpa using h), fun J a hJ ha haJ => ?_⟩
      have h4 : w.valuation (a : M) = 1 := hnq (x := algebraMap S T a) fun h => ha (hqr h)
      obtain ⟨b, hb, hab⟩ := hmax a a.2 h4
      let b' : S := ⟨b, hb⟩
      have h5 : a * b' - 1 ∈ r.under S := hqr ((hq (algebraMap S T (a * b' - 1))).mpr hab)
      rw [← sub_sub_cancel (a * b') 1]
      exact J.sub_mem (J.mul_mem_right _ haJ) (hJ h5)
    exact isMaximal_of_isIntegral_quotient r h3
  have hqp : q.IsPrime := inferInstance
  obtain ⟨hqm, hqi⟩ := key q hqp le_rfl le_rfl
  have hqf : Algebra.WeaklyQuasiFiniteAt S q :=
    weaklyQuasiFiniteAt_of_forall_eq q fun r hr hrq h => (key r hr hrq h).1.eq_of_le hqm.ne_top hrq
  obtain ⟨r, hrq, hr, hrx⟩ := Algebra.zariskisMainProperty_iff.mp
    (Algebra.ZariskisMainProperty.of_finiteType_of_weaklyQuasiFiniteAt (R := S) q)
  intro x hx
  obtain ⟨m, hm⟩ := hrx ⟨x, hFT hx⟩
  obtain ⟨a₁, ha₁, s₁, hs₁, hws₁, h₁⟩ := hint _ (hr.map T.val)
  obtain ⟨a₂, ha₂, s₂, hs₂, hws₂, h₂⟩ := hint _ (hm.map T.val)
  change (r : M) * s₁ = a₁ at h₁
  change (r : M) ^ m * x * s₂ = a₂ at h₂
  refine ⟨a₂ * s₁ ^ m, S.mul_mem ha₂ (S.pow_mem hs₁ m), a₁ ^ m * s₂,
    S.mul_mem (S.pow_mem ha₁ m) hs₂, ?_, ?_⟩
  · rw [← h₁, map_mul, map_pow, map_mul, hnq hrq, hws₁, hws₂]
    simp
  · rw [← h₁, ← h₂]
    ring

end SectionConjecture.BirationalLocalRing
