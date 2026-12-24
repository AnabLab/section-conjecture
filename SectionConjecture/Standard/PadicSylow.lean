import OAI.NumberTheory.Transcendence.Arith.Galois
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Tame.Character
import TauCeti.NumberTheory.LocalField.Unramified.ZHat
import TauCeti.NumberTheory.LocalField.WildInertia
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Containment
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Functoriality
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition

/-!
# Sylow pro-`q` subgroups of a `p`-adic absolute Galois group

Let `K` be a nonarchimedean local field of residue characteristic `p` and `q ≠ p` a prime. A
Sylow pro-`q` subgroup `P` of `G_K` meets the pro-`p` wild inertia group `P_K` trivially. Since
`ℤ̂ ≅ G_K / I_K` is torsion-free (`SectionConjecture.Standard.zHat_eq_one_of_pow_eq_one`) and
`I_K / P_K` is abelian and torsion-free
(`SectionConjecture.Standard.inertia_commutator_mem_and_torsionFree_mod_wildInertia`), `P` is
torsion-free and its tame inertia part `P ∩ I_K` is a closed abelian subgroup normalized by `P`.
It is not central in `P` because `G_K` has a pro-`q` subgroup that does not centralize an
element of inertia (`SectionConjecture.Standard.exists_isProP_inertia_not_commute`), and that
subgroup lies in a conjugate of `P`
(`SectionConjecture.Standard.exists_sylow_absoluteGaloisGroup`). The conclusion transports along
topological isomorphisms (`SectionConjecture.Standard.exists_sylow_of_continuousMulEquiv`), in
particular to `Gal(N/k)` for any algebraic closure `N` of `k`
(`SectionConjecture.Standard.continuous_algEquiv_autCongr`).
-/

namespace SectionConjecture.Standard

open TauCeti ValuativeRel

universe u

/-! ### The Sylow pro-`q` subgroup -/

/-- The profinite integers are torsion-free: every `ℓ`-adic component of a torsion element is a
torsion element of the domain `ℤ_[ℓ]` of characteristic zero. -/
theorem zHat_eq_one_of_pow_eq_one {x : zHat.{u}} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) :
    x = 1 := by
  have h' : (n : Additive zHat.{u}) * Additive.ofMul x = 0 := by
    rw [← nsmul_eq_mul, ← ofMul_pow, h, ofMul_one]
  have h0 : Additive.ofMul x = 0 := by
    refine zHat.ext_of_component fun ℓ _ ↦ ?_
    have := congrArg (zHat.component ℓ) h'
    rw [map_mul, map_natCast, map_zero, mul_eq_zero] at this
    rw [map_zero]
    exact this.resolve_left (Nat.cast_ne_zero.mpr hn)
  simpa using congrArg Additive.toMul h0

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The residue characteristic of a nonarchimedean local field is prime. -/
theorem prime_ringChar_residueField : (ringChar 𝓀[K]).Prime :=
  CharP.char_is_prime 𝓀[K] _

/-- **Standard result.** Tame inertia `I_K / P_K` is abelian and torsion-free: it is isomorphic to
`ℤ̂^{(p')}(1) = ∏_{ℓ ≠ p} ℤ_ℓ(1)`, where `p` is the residue characteristic. J.-P. Serre,
*Local Fields*, Ch. IV, §2, Prop. 7 and its corollaries; J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Proposition 7.5.2.

The pinned TauCeti proves the isomorphism, `TauCeti.quotientWildInertiaSubgroupEquiv` in
`TauCeti/NumberTheory/LocalField/Tame/Character.lean`, but that file and its import
`TauCeti/FieldTheory/Kummer/Character.lean` do not compile with our Mathlib
(`MonoidHom.coe_ofClass`) and are not covered by `scripts/TauCeti-compat.patch`. Once they are,
the first part follows from commutativity of `TauCeti.PrimeToPTateModule`, and the second from
its torsion-freeness: for `n = p ^ a * n'` with `p ∤ n'` and `m` prime to `p`, the level-`m`
component of a point killed by `n` is the `n'`-th power of its level-`m n'` component, whose
order divides `gcd (m n', n) = n'`. -/
theorem inertia_commutator_mem_and_torsionFree_mod_wildInertia :
    (∀ x ∈ inertiaSubgroup K, ∀ y ∈ inertiaSubgroup K,
      x * y * x⁻¹ * y⁻¹ ∈ wildInertiaSubgroup K) ∧
    (∀ x ∈ inertiaSubgroup K, ∀ n : ℕ, n ≠ 0 → x ^ n ∈ wildInertiaSubgroup K →
      x ∈ wildInertiaSubgroup K) := by
  set p := ringChar 𝓀[K]
  have hp : p.Prime := prime_ringChar_residueField K
  -- `ℤ̂^{(p')}(1)` is torsion-free: write `n = p ^ e * n'` with `p ∤ n'`; the level-`m` component
  -- is the `n'`-th power of the level-`m n'` one, which is killed by `gcd (m n', n) = n'`.
  have htf : ∀ (t : PrimeToPTateModule p (AlgebraicClosure K)) (n : ℕ), n ≠ 0 → t ^ n = 1 →
      t = 1 := by
    intro t n hn ht
    obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.one_lt.ne'
    have hn'p : n'.Coprime p := Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hn')
    refine PrimeToPTateModule.ext fun m ↦ Subtype.ext ?_
    let M : {m : ℕ // m ≠ 0 ∧ m.Coprime p} :=
      ⟨m * n', mul_ne_zero m.2.1 (fun h ↦ hn' (h ▸ dvd_zero p)), Nat.Coprime.mul_left m.2.2 hn'p⟩
    set ζ : (AlgebraicClosure K)ˣ := (PrimeToPTateModule.proj M t : (AlgebraicClosure K)ˣ)
    have hζn : ζ ^ (p ^ e * n') = 1 := by
      simpa [ζ] using congrArg (fun s ↦ (PrimeToPTateModule.proj M s : (AlgebraicClosure K)ˣ)) ht
    have hζM : ζ ^ (m * n' : ℕ) = 1 := (mem_rootsOfUnity _ _).1 (PrimeToPTateModule.proj M t).2
    have hgcd : (m * n' : ℕ).gcd (p ^ e * n') = n' := by
      rw [Nat.gcd_mul_right, (Nat.Coprime.pow_right e m.2.2).gcd_eq_one, one_mul]
    have h := PrimeToPTateModule.proj_pow_div t (m := M) (n := m) (dvd_mul_right _ _)
    rw [show (M : ℕ) / m = n' from Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero m.2.1)] at h
    rw [← h, map_one]
    simpa [hgcd] using pow_gcd_eq_one.2 ⟨hζM, hζn⟩
  have hker (σ : inertiaSubgroup K) :
      inertiaTameCharacter K σ = 1 ↔ (σ : Field.absoluteGaloisGroup K) ∈ wildInertiaSubgroup K := by
    rw [← Subgroup.mem_subgroupOf, ← ker_inertiaTameCharacter K]
    rfl
  refine ⟨fun x hx y hy ↦ ?_, fun x hx n hn h ↦ ?_⟩
  · set a : inertiaSubgroup K := ⟨x, hx⟩
    set b : inertiaSubgroup K := ⟨y, hy⟩
    have key : inertiaTameCharacter K (a * b * a⁻¹ * b⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul,
        mul_comm]
    exact (hker _).1 key
  · set a : inertiaSubgroup K := ⟨x, hx⟩
    refine (hker a).1 (htf _ n hn ?_)
    rw [← map_pow]
    exact (hker (a ^ n)).2 h

/-- **Standard result.** Let `K` be a nonarchimedean local field with residue field of order `Q`
and characteristic `p`, and `q ≠ p` a prime. Then `G_K` has a pro-`q` subgroup containing an
element `a` of the inertia group `I_K` and an element `b` with `a b ≠ b a`. This is the
non-commutativity of the Sylow pro-`q` subgroup `ℤ_q(1) ⋊ ℤ_q` of the tame quotient
`G_K / P_K ≅ ℤ̂^{(p')}(1) ⋊ ℤ̂`, into which the Sylow pro-`q` subgroups of `G_K` embed:
J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Proposition 7.5.2
and Theorem 7.5.3; L. Gitin, J. Koenigsmann and B. Stock, arXiv:2602.08095v2, Prop. 2.29 and
Rem. 2.30, p. 16. Concretely, for a Frobenius lift `σ`, an element `τ ∈ I_K` whose image
topologically generates `I_K / P_K`, and the idempotent `e_q ∈ ℤ̂` of the `q`-component
(`TauCeti.zHat.idem`), the elements `τ ^ {e_q}` and `σ ^ {e_q}` generate modulo `P_K` a pro-`q`
group in which `σ ^ {e_q}` acts on `τ ^ {e_q}` by `u ∈ ℤ_q^×`, the projection of `Q` to
`1 + qℤ_q` (to `ℤ_2^×` if `q = 2`). Since `Q > 1` is not a root of unity, `u ≠ 1`, and
`τ ^ {e_q}` has infinite order modulo `P_K`. A Sylow pro-`q` subgroup of the preimage, which
meets `P_K` trivially, is the required subgroup.

The pinned TauCeti has the tame quotient with its split exact sequence and the Iwasawa
relation `σ τ σ⁻¹ = τ ^ Q` (`TauCeti.toTameQuotient_mul_toTameQuotient_mul_inv`,
`TauCeti.ker_tameQuotientToZHat` in `TauCeti/NumberTheory/LocalField/Tame/Quotient.lean`, and
`TauCeti.tameQuotientEquiv` in `Tame/Presentation.lean`), but no description of its Sylow
subgroups, and those files do not compile with our Mathlib (`MonoidHom.coe_ofClass`, not
covered by `scripts/TauCeti-compat.patch`).

This needs further decomposition. -/
theorem exists_isProP_inertia_not_commute (q : ℕ) [Fact q.Prime] (hq : q ≠ ringChar 𝓀[K]) :
    ∃ H : Subgroup (Field.absoluteGaloisGroup K), IsProP q H ∧ ∃ a ∈ H,
      a ∈ inertiaSubgroup K ∧ ∃ b ∈ H, a * b ≠ b * a := by
  sorry

/-- **Sylow pro-`q` subgroups of `G_K`.** Let `K` be a nonarchimedean local field of residue
characteristic `p` and `q ≠ p` a prime. Some Sylow pro-`q` subgroup `P` of `G_K` is
torsion-free and not abelian, and its tame inertia part `A = P ∩ I_K` is a nontrivial closed
abelian subgroup normalized by `P`. The Sylow conditions are spelled out as in
`SectionConjecture.Standard.exists_sylow_of_padic`. L. Gitin, J. Koenigsmann and B. Stock,
arXiv:2602.08095v2, Prop. 2.29 and Rem. 2.30, p. 16. Since `P ∩ P_K` is pro-`p` and pro-`q`
it is trivial; so `P` is torsion-free and `A` abelian because `ℤ̂` is torsion-free and
`I_K / P_K` is abelian and torsion-free; and the pro-`q` subgroup of
`exists_isProP_inertia_not_commute` lies in a conjugate of `P`, which gives the non-commuting
pair. -/
theorem exists_sylow_absoluteGaloisGroup (q : ℕ) [Fact q.Prime] (hq : q ≠ ringChar 𝓀[K]) :
    ∃ P A : Subgroup (Field.absoluteGaloisGroup K),
      IsClosed (P : Set (Field.absoluteGaloisGroup K)) ∧ IsProP q P ∧
      (∀ U : OpenNormalSubgroup (Field.absoluteGaloisGroup K),
        ¬ q ∣ (P ⊔ U.toSubgroup).index) ∧
      (∀ g ∈ P, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) ∧ (∃ a ∈ P, ∃ b ∈ P, a * b ≠ b * a) ∧
      A ≤ P ∧ IsClosed (A : Set (Field.absoluteGaloisGroup K)) ∧
      (∀ g ∈ P, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A ≠ ⊥ := by
  have : Fact (ringChar 𝓀[K]).Prime := ⟨prime_ringChar_residueField K⟩
  obtain ⟨hcomm, htors⟩ := inertia_commutator_mem_and_torsionFree_mod_wildInertia K
  obtain ⟨P, hP⟩ := exists_isProPSylow q (Field.absoluteGaloisGroup K)
  -- `P` meets the pro-`p` group `P_K` trivially.
  have hwild : ∀ x ∈ P, x ∈ wildInertiaSubgroup K → x = 1 := by
    intro x hxP hxW
    let Q := P ⊓ wildInertiaSubgroup K
    have hQq : IsProP q Q := hP.isProP.mono inf_le_left
    have hQp : IsProP (ringChar 𝓀[K]) Q :=
      (isProP_wildInertiaSubgroup K (ringChar 𝓀[K])).mono inf_le_right
    have hQc : IsClosed (Q : Set (Field.absoluteGaloisGroup K)) :=
      hP.isClosed.inter (isClosed_wildInertiaSubgroup K)
    have : CompactSpace Q := isCompact_iff_compactSpace.mp hQc.isCompact
    have := hQq.subsingleton_of_ne hQp hq
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hxP, hxW⟩ : Q) 1)
  -- An element of finite order lies in inertia, since `ℤ̂` is torsion-free.
  have hfin : ∀ g : Field.absoluteGaloisGroup K, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 →
      g ∈ inertiaSubgroup K := by
    intro g n hn hgn
    let e := maximalUnramifiedGaloisGroupEquivZHat K (AlgebraicClosure K)
    have h1 : e (restrictMaximalUnramifiedHom K g) = 1 :=
      zHat_eq_one_of_pow_eq_one hn (by rw [← map_pow, ← map_pow, hgn, map_one, map_one])
    rw [← ker_restrictMaximalUnramifiedHom, MonoidHom.mem_ker]
    exact e.injective (h1.trans (map_one e).symm)
  -- The non-commuting pair, moved into `P` by conjugation.
  obtain ⟨H, hH, a₀, ha₀H, ha₀I, b₀, hb₀H, hab₀⟩ := exists_isProP_inertia_not_commute K q hq
  obtain ⟨g, hg⟩ := hH.exists_le_map_conj hP
  obtain ⟨a, ha, rfl⟩ := hg ha₀H
  obtain ⟨b, hb, rfl⟩ := hg hb₀H
  have haI : a ∈ inertiaSubgroup K := by
    have := (inertiaSubgroup_normal K).conj_mem _ ha₀I g⁻¹
    simpa [MulAut.conj_apply, mul_assoc] using this
  have hab : a * b ≠ b * a := by
    intro h
    apply hab₀
    rw [← map_mul, ← map_mul, h]
  refine ⟨P, P ⊓ inertiaSubgroup K, hP.isClosed, hP.isProP, fun U ↦ ?_,
    fun x hx n hn hxn ↦ ?_, ⟨a, ha, b, hb, hab⟩, inf_le_left,
    hP.isClosed.inter (isClosed_inertiaSubgroup K), fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_, ?_⟩
  · rw [← Subgroup.index_map_mk'_eq_index_sup]
    exact hP.not_dvd_index U
  · refine hwild x hx (htors x (hfin x n hn hxn) n hn ?_)
    rw [hxn]
    exact one_mem _
  · exact ⟨P.mul_mem (P.mul_mem hx hy.1) (P.inv_mem hx),
      (inertiaSubgroup_normal K).conj_mem y hy.2 x⟩
  · have h1 := hwild _ (P.mul_mem (P.mul_mem (P.mul_mem hx.1 hy.1) (P.inv_mem hx.1))
      (P.inv_mem hy.1)) (hcomm x hx.2 y hy.2)
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
  · refine (Subgroup.ne_bot_iff_exists_ne_one).mpr ⟨⟨a, ha, haI⟩, fun h ↦ hab ?_⟩
    have ha1 : a = 1 := congrArg Subtype.val h
    rw [ha1, one_mul, mul_one]

/-! ### Transport -/

/-- A nonarchimedean local field over `ℚ_[p]` has residue characteristic `p`: its residue field
is an extension of `𝓀[ℚ_[p]] ≅ ℤ/p`. -/
theorem ringChar_residueField_of_padic (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] : ringChar 𝓀[k] = p := by
  let e : 𝓀[ℚ_[p]] ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv p)).trans PadicInt.residueField
  have : CharP 𝓀[ℚ_[p]] p := charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  have : CharP 𝓀[k] p := charP_of_injective_algebraMap (algebraMap 𝓀[ℚ_[p]] 𝓀[k]).injective p
  exact ringChar.eq 𝓀[k] p


/-- The conclusion of `exists_sylow_absoluteGaloisGroup` transports along an isomorphism of
topological groups: pull `P` and `A` back along `e`. -/
theorem exists_sylow_of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (q : ℕ)
    (h : ∃ P A : Subgroup H, IsClosed (P : Set H) ∧ IsProP q P ∧
      (∀ U : OpenNormalSubgroup H, ¬ q ∣ (P ⊔ U.toSubgroup).index) ∧
      (∀ g ∈ P, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) ∧ (∃ a ∈ P, ∃ b ∈ P, a * b ≠ b * a) ∧
      A ≤ P ∧ IsClosed (A : Set H) ∧ (∀ g ∈ P, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A ≠ ⊥) :
    ∃ P A : Subgroup G, IsClosed (P : Set G) ∧ IsProP q P ∧
      (∀ U : OpenNormalSubgroup G, ¬ q ∣ (P ⊔ U.toSubgroup).index) ∧
      (∀ g ∈ P, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) ∧ (∃ a ∈ P, ∃ b ∈ P, a * b ≠ b * a) ∧
      A ≤ P ∧ IsClosed (A : Set G) ∧ (∀ g ∈ P, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A ≠ ⊥ := by
  obtain ⟨P, A, hPc, hPq, hPi, htf, ⟨a, ha, b, hb, hab⟩, hAP, hAc, hAn, hAcomm, hA⟩ := h
  have hP : IsProPSylow q P := isProPSylow_iff.mpr ⟨hPc, hPq, fun U ↦ by
    rw [Subgroup.index_map_mk'_eq_index_sup]
    exact hPi U⟩
  have hP' := hP.map_continuousMulEquiv e.symm
  have hmap : P.map (e.symm : H →* G) = P.comap (e : G →* H) := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩
    rintro ⟨y, hy, rfl⟩
    change e (e.symm y) ∈ P
    rwa [e.apply_symm_apply]
  rw [hmap] at hP'
  have he : ∀ x y : G, e x = e y → x = y := fun x y h ↦ e.injective h
  refine ⟨P.comap (e : G →* H), A.comap (e : G →* H), hP'.isClosed, hP'.isProP, fun U ↦ ?_,
    fun g hg n hn hgn ↦ ?_, ⟨e.symm a, ?_, e.symm b, ?_, fun h ↦ hab ?_⟩,
    Subgroup.comap_mono hAP, hAc.preimage e.continuous, fun g hg x hx ↦ ?_,
    fun x hx y hy ↦ ?_, ?_⟩
  · rw [← Subgroup.index_map_mk'_eq_index_sup]
    exact hP'.not_dvd_index U
  · refine e.injective ?_
    rw [map_one]
    exact htf _ hg n hn (by rw [← map_pow, hgn, map_one])
  · change e (e.symm a) ∈ P
    rwa [e.apply_symm_apply]
  · change e (e.symm b) ∈ P
    rwa [e.apply_symm_apply]
  · simpa using congrArg e h
  · change e (g * x * g⁻¹) ∈ A
    rw [map_mul, map_mul, map_inv]
    exact hAn _ hg _ hx
  · refine he _ _ ?_
    rw [map_mul, map_mul]
    exact hAcomm _ hx _ hy
  · obtain ⟨⟨x, hx⟩, hx1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hA
    refine (Subgroup.ne_bot_iff_exists_ne_one).mpr ⟨⟨e.symm x, ?_⟩, fun h ↦ hx1 ?_⟩
    · change e (e.symm x) ∈ A
      rwa [e.apply_symm_apply]
    · have h' : e.symm x = 1 := congrArg Subtype.val h
      exact Subtype.ext (by simpa using congrArg e h')

/-- A change of algebraic closure is continuous for the Krull topologies. -/
theorem continuous_algEquiv_autCongr {k A B : Type*} [Field k] [Field A] [Field B]
    [Algebra k A] [Algebra k B] (φ : A ≃ₐ[k] B) : Continuous (AlgEquiv.autCongr φ) := by
  refine OAI.NumberTheory.Transcendence.continuous_krull_iff.mpr fun x hx σ ↦ ?_
  filter_upwards
    [OAI.NumberTheory.Transcendence.eventually_krull_apply_eq (hx.algHom φ.symm.toAlgHom) σ]
    with τ hτ
  exact congrArg φ hτ

end SectionConjecture.Standard
