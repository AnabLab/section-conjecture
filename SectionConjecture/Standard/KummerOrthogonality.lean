import SectionConjecture.Standard.PoitouTate
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import SectionConjecture.Standard.GlobalTateForm
import SectionConjecture.Standard.KummerIsotropy
import SectionConjecture.Standard.MattuckRank
import SectionConjecture.Standard.TateH1Rank

/-!
# Orthogonality of global classes and global points at the places over `p`

The bound behind Lemma 5.3 (draft §5, proof of `lem:kcost`, `splitglobal.tex` l.483–501), for a
family `L_i` of completions of a number field `K` at the places over `p`, each once
(`completionsMap` bijective). Let `W` be the image of a submodule of `H¹(Gal(K̄/K), T_pA)` in
`∏ᵢ H¹(L_i, T_pA) / κ(A(L_i))`, and `G` the span of the Kummer classes of `A(K)` in
`∏ᵢ H¹(L_i, T_pA)`. Then `rank W + rank G ≤ [K : ℚ] dim A`
(`rank_map_kummerCost_add_rank_span_kummer_le`).

The proof is linear algebra on three inputs. With a nondegenerate pairing `e` on `T_pA` whose
localizations make the local Kummer images isotropic (`exists_topPairing_globalTateRep_isotropic`,
the Weil pairing of a polarization), a normalized trace `τ_i : H²(L_i, ℤ_p(1)) → ℤ_p` at each place
(`exists_linearMap_cycloInv_eq`) gives the pairing `B(x, y) = ∑ᵢ τ_i(x_i ∪ y_i)` on
`∏ᵢ H¹(L_i, T_pA)`.
* **Local duality**: the annihilator of `∏ᵢ κ(A(L_i))` lies in it up to torsion
  (`exists_nsmul_mem_kummerImage_of_forall_cup_kummer_eq_zero`).
* **Reciprocity**: the localizations of global classes are orthogonal to `G`
  (`finsum_cycloInv_locCyclo_cup`).
* **Local dimensions**: `rank κ(A(L_i)) = g [L_i : ℚ_p]` (`finrank_kummerImage_eq`), and
  `∑ᵢ [L_i : ℚ_p] = [K : ℚ]`.

`finrank_map_add_finrank_le` turns the first two into `rank W + rank G ≤ rank ∏ᵢ κ(A(L_i))`.
-/

open TauCeti SAV CategoryTheory TensorProduct Module

namespace SectionConjecture.Standard

noncomputable section

/-! ### Linear algebra -/

section LinearAlgebra

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [AddCommGroup M]
  [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N]

/-- **Orthogonality bounds ranks.** Let `B` be a bilinear form on a finite module `M` over a
Noetherian domain, `π : M → N` linear with `Q ≤ ker π`, and suppose that every `x` with
`B(x, Q) = 0` has a nonzero multiple in `Q`. If `U` and `G ≤ Q` are orthogonal, then
`rank π(U) + rank G ≤ rank Q`: lifts of independent elements of `π(U)` pair independently
against lifts of a maximal independent family of `Q / G`. -/
theorem finrank_map_add_finrank_le (B : M →ₗ[R] M →ₗ[R] R) (π : M →ₗ[R] N)
    {Q U G : Submodule R M} (hK : Q ≤ LinearMap.ker π) (hG : G ≤ Q)
    (hB : ∀ x, (∀ y ∈ Q, B x y = 0) → ∃ a : R, a ≠ 0 ∧ a • x ∈ Q)
    (horth : ∀ x ∈ U, ∀ y ∈ G, B x y = 0) :
    finrank R (U.map π) + finrank R G ≤ finrank R Q := by
  set G' := G.comap Q.subtype
  have hG' : finrank R G' = finrank R G := (Submodule.comapSubtypeEquivOfLe hG).finrank_eq
  have hq := G'.finrank_quotient_add_finrank
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank R (Q ⧸ G')))
  choose v hv using fun j ↦ G'.mkQ_surjective (u j)
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank R (U.map π)))
  choose l hlU hlw using fun j ↦ Submodule.mem_map.1 (w j).2
  let Φ : M →ₗ[R] (Fin (finrank R (Q ⧸ G')) → R) :=
    LinearMap.pi fun k ↦ B.flip (v k : M)
  -- an element of `U` orthogonal to the lifts `v k` is orthogonal to `Q`
  have key : ∀ x ∈ U, Φ x = 0 → ∃ a : R, a ≠ 0 ∧ a • x ∈ Q := by
    intro x hxU hx
    refine hB x fun y hy ↦ ?_
    obtain ⟨c, hc0, hc⟩ := exists_smul_mem_span_of_linearIndependent hu (G'.mkQ ⟨y, hy⟩)
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hc
    have hmem : c • (⟨y, hy⟩ : Q) - ∑ j, d j • v j ∈ G' := by
      refine (Submodule.Quotient.mk_eq_zero G').1 ?_
      change G'.mkQ _ = 0
      rw [map_sub, map_smul, map_sum]
      simp_rw [map_smul, hv]
      rw [hd, sub_self]
    have h := horth x hxU _ hmem
    have hv0 : ∀ j, B x (v j : M) = 0 := fun j ↦ congr_fun hx j
    simp only [map_sub, map_smul, map_sum, Submodule.subtype_apply, hv0, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hc0
  have hind : LinearIndependent R (Φ ∘ l) := by
    rw [Fintype.linearIndependent_iff] at hw ⊢
    intro g hg
    have hxU : ∑ j, g j • l j ∈ U := Submodule.sum_mem _ fun j _ ↦ U.smul_mem _ (hlU j)
    obtain ⟨a, ha0, ha⟩ := key _ hxU (by simpa only [Function.comp_apply, map_sum,
      map_smul] using hg)
    have hπ : π (a • ∑ j, g j • l j) = 0 := hK ha
    have h := hw (fun j ↦ a * g j) (by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul, hlw, map_smul, map_sum,
        Finset.smul_sum, mul_smul, Submodule.coe_zero] using hπ)
    exact fun j ↦ (mul_eq_zero.1 (h j)).resolve_left ha0
  have := hind.fintype_card_le_finrank
  simp only [Fintype.card_fin, finrank_fin_fun] at this
  omega

/-- The rank of a product of submodules is at most the sum of their ranks. -/
theorem finrank_pi_le {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, AddCommGroup (H i)]
    [∀ i, Module R (H i)] [∀ i, Module.Finite R (H i)] (κ : ∀ i, Submodule R (H i)) :
    finrank R (Submodule.pi Set.univ κ) ≤ ∑ i, finrank R (κ i) := by
  classical
  have hs (s : Finset ι) : Module.rank R
      ↥(s.sup fun i ↦ ((κ i).map (LinearMap.single R H i) : Submodule R (∀ i, H i))) ≤
      ∑ i ∈ s, Module.rank R (κ i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, Finset.sum_empty, rank_bot]
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      exact (Submodule.rank_add_le_rank_add_rank _ _).trans
        (add_le_add (rank_map_le _ _) ih)
  have h := hs Finset.univ
  rw [Finset.sup_univ_eq_iSup, Submodule.iSup_map_single, ← Module.finrank_eq_rank] at h
  simp_rw [← Module.finrank_eq_rank] at h
  exact_mod_cast h

end LinearAlgebra

/-! ### The normalized trace `H²(L, ℤ_p(1)) → ℤ_p` -/

section Trace

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ/p^k → ℚ/ℤ`, `a ↦ a / p^k`. -/
def zmodPowCircle (k : ℕ) : ZMod (p ^ k) →+ AddCircle (1 : ℚ) :=
  ZMod.lift (p ^ k) ⟨zmultiplesHom _ (((1 / (p ^ k : ℕ) : ℚ)) : AddCircle (1 : ℚ)), by
    rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast,
      mul_one_div_cancel (Nat.cast_ne_zero.2 (pow_ne_zero k (Fact.out : p.Prime).ne_zero)),
      AddCircle.coe_period]⟩

/-- `ℤ_p → ℚ/ℤ`, `a ↦ (a mod p^k) / p^k`. -/
def padicCircle (k : ℕ) : ℤ_[p] →+ AddCircle (1 : ℚ) :=
  (zmodPowCircle p k).comp (PadicInt.toZModPow k).toAddMonoidHom

theorem zmodPowCircle_intCast (k : ℕ) (n : ℤ) :
    zmodPowCircle p k n = n • (((1 / (p ^ k : ℕ) : ℚ)) : AddCircle (1 : ℚ)) := by
  rw [zmodPowCircle, ZMod.lift_coe]
  rfl

theorem zmodPowCircle_injective (k : ℕ) : Function.Injective (zmodPowCircle p k) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [← ZMod.intCast_zmod_cast a, zmodPowCircle_intCast, ← AddCircle.coe_zsmul,
    AddCircle.coe_eq_zero_iff] at ha
  obtain ⟨m, hm⟩ := ha
  have hpk : ((p ^ k : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  rw [← ZMod.intCast_zmod_cast a, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨m, ?_⟩
  have : ((a.cast : ℤ) : ℚ) = (p ^ k : ℕ) * m := by
    rw [zsmul_eq_mul, mul_one, zsmul_eq_mul] at hm
    rw [hm]
    field_simp
  exact_mod_cast this

/-- The levels `padicCircle p k` detect elements of `ℤ_p`. -/
theorem eq_zero_of_forall_padicCircle_eq_zero {a : ℤ_[p]} (h : ∀ k, padicCircle p k a = 0) :
    a = 0 := by
  refine PadicInt.ext_of_toZModPow.1 fun k ↦ ?_
  rw [map_zero]
  exact zmodPowCircle_injective p k ((h k).trans (map_zero _).symm)

theorem padicCircle_pow_mul (k : ℕ) (b : ℤ_[p]) : padicCircle p k (p ^ k * b) = 0 := by
  change zmodPowCircle p k (PadicInt.toZModPow k (p ^ k * b)) = 0
  rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, map_zero]

/-- **A compatible family of characters of `ℤ_p` is a multiple of `padicCircle`.** If
`ψ_k : ℤ_p → ℚ/ℤ` is killed by `p^k` and `ψ_k = p^j ψ_{k+j}`, then `ψ_k(a) = (c a mod p^k)/p^k`
for one `c ∈ ℤ_p`: the values `ψ_k(1)` are compatible residues of `c`. -/
theorem exists_padicCircle_eq (ψ : ℕ → ℤ_[p] →+ AddCircle (1 : ℚ))
    (htors : ∀ k a, p ^ k • ψ k a = 0) (hcomp : ∀ k j a, ψ k a = p ^ j • ψ (k + j) a) :
    ∃ c : ℤ_[p], ∀ k a, ψ k a = padicCircle p k (c * a) := by
  have hp0 (k : ℕ) : ((p ^ k : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  have hs (k : ℕ) : ∃ s : ZMod (p ^ k), zmodPowCircle p k s = ψ k 1 := by
    obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : AddCircle (1 : ℚ)) = ψ k 1 := QuotientAddGroup.mk_surjective _
    have h := htors k 1
    rw [← hq, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [zmodPowCircle_intCast, ← AddCircle.coe_zsmul, ← hq]
    congr 1
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
    rw [zsmul_eq_mul, hm, mul_one_div, mul_div_cancel_left₀ q (hp0 k)]
  choose s hs using hs
  have hsc (m n : ℕ) (h : m ≤ n) : ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (s n) = s m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    apply zmodPowCircle_injective p m
    rw [hs m, hcomp m j 1, ← hs (m + j), ← ZMod.intCast_zmod_cast (s (m + j)), map_intCast,
      zmodPowCircle_intCast, zmodPowCircle_intCast, smul_comm, ← AddCircle.coe_nsmul]
    congr 2
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [nsmul_eq_mul]
    push_cast
    rw [pow_add]
    field_simp
  let C : Subring (∀ k : ℕ, ZMod (p ^ k)) :=
    ⨅ (m : ℕ) (n : ℕ) (h : m ≤ n), ((ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp
      (Pi.evalRingHom (fun k ↦ ZMod (p ^ k)) n)).eqLocus (Pi.evalRingHom (fun k ↦ ZMod (p ^ k)) m)
  have hmemC (x : ∀ k : ℕ, ZMod (p ^ k)) : x ∈ C ↔
      ∀ m n (h : m ≤ n), ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (x n) = x m := by
    simp only [C, Subring.mem_iInf]
    rfl
  let F (k : ℕ) : C →+* ZMod (p ^ k) := (Pi.evalRingHom (fun k ↦ ZMod (p ^ k)) k).comp C.subtype
  have hF (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) :
      (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k₁))).comp (F k₂) = F k₁ :=
    RingHom.ext fun x ↦ (hmemC x.1).1 x.2 k₁ k₂ hk
  let c := PadicInt.lift hF ⟨s, (hmemC s).2 hsc⟩
  have hc (k : ℕ) : PadicInt.toZModPow k c = s k :=
    RingHom.congr_fun (PadicInt.lift_spec hF k) _
  refine ⟨c, fun k a ↦ ?_⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k a)
  have ha : a = (a.appr k : ℤ_[p]) + p ^ k * b := by rw [mul_comm, hb]; ring
  have hψ : ψ k (p ^ k * b) = 0 := by
    rw [show (p : ℤ_[p]) ^ k * b = (p ^ k) • b by rw [nsmul_eq_mul]; push_cast; ring, map_nsmul,
      htors]
  have hN (N : ℕ) : ψ k N = N • ψ k 1 := by rw [← map_nsmul, nsmul_one]
  rw [ha, map_add, hψ, add_zero, hN, mul_add, map_add, mul_left_comm, padicCircle_pow_mul,
    add_zero, mul_comm, ← nsmul_eq_mul, map_nsmul]
  congr 1
  rw [← hs k, ← hc k]
  rfl

end Trace

section Local

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [CharZero L]

/-- **The normalized trace `H²(G_L, ℤ_p(1)) → ℤ_p`**, for a nonarchimedean local field `L` of
characteristic zero: a `ℤ_p`-linear map `τ` with `inv_k(x) = (τ(x) mod p^k) / p^k` at every level
`p^k`. It is `λ t` for an isomorphism `t : H²(G_L, ℤ_p(1)) ≅ ℤ_p`
(`nonempty_linearEquiv_cycloRep_H2`), where `λ ∈ ℤ_p` collects the compatible invariants
(`cycloInv_eq_pow_nsmul`) of `t⁻¹(1)` (`exists_padicCircle_eq`). -/
theorem exists_linearMap_cycloInv_eq :
    ∃ τ : continuousCohomology 2 (cycloRep L p) →ₗ[ℤ_[p]] ℤ_[p],
      ∀ k x, cycloInv L p k x = padicCircle p k (τ x) := by
  obtain ⟨t⟩ := nonempty_linearEquiv_cycloRep_H2 L p
  have htors (k : ℕ) (x : continuousCohomology 2 (cycloRep L p)) :
      p ^ k • cycloInv L p k x = 0 := by
    have : NeZero ((p ^ k : ℕ) : L) :=
      ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
    exact nsmul_inv _
  obtain ⟨c, hc⟩ := exists_padicCircle_eq p
    (fun k ↦ (cycloInv L p k).comp t.symm.toLinearMap.toAddMonoidHom)
    (fun k a ↦ htors k _) (fun k j a ↦ cycloInv_eq_pow_nsmul L p _ k j)
  refine ⟨c • t.toLinearMap, fun k x ↦ ?_⟩
  simpa using hc k (t x)

end Local

/-! ### Global inputs -/

section Pairing

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharZero K] (A : AbVar K)
  (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]

variable (p) in
/-- **Standard result.** `T_pA` carries a nondegenerate equivariant pairing into `ℤ_p(1)`: the
Weil pairing of a polarization. An abelian variety is projective, so it has a polarization
`λ : A → A^∨`, an isogeny (D. Mumford, *Abelian Varieties*, §6, Application 1, and §8, Theorem 1).
The Weil pairings `e_{p^n} : A[p^n] × A^∨[p^n] → μ_{p^n}` are nondegenerate, Galois-equivariant
and compatible in `n` (Mumford, §20), and `e^λ(x, y) = e(x, λ y)` is nondegenerate on `T_pA`
because `λ(T_pA)` has finite index in `T_pA^∨` and `ℤ_p(1)` is torsion free (Mumford, §23;
J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry*, Springer, 1986, §16). For Jacobians
this is `exists_tatePairing` (`Standard/TatePairing.lean`). Proof: from openai/math's Riemann
form of a polarization of the complex points (`AGp.exists_weil`), whose `p`-adic Tate form is
nondegenerate and transforms by the cyclotomic character (`exists_complexTatePairing_of_weil`):
`A` descends to a countable subfield, which embeds in `ℂ`, and the form moves to `K̄`
(`hasTateForm_of_isAlgClosed`, `exists_topPairing_of_hasTateForm`). -/
theorem exists_topPairing_globalTateRep :
    ∃ e : TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p),
      ∀ x, (∀ y, e.bil x y = 0) → x = 0 :=
  have := IsAlgClosure.isAlgClosed (R := K) (K := Kb)
  exists_topPairing_of_hasTateForm (hasTateForm_of_isAlgClosed A Kb p)

variable {A Kb}

/-- A nondegenerate pairing over `K` stays nondegenerate along `ι : K̄ → F̄`: the comparison of
Tate modules is bijective (`bijective_tateComparison`) and that of `ℤ_p(1)` injective. -/
theorem nondegenerate_of_comparison {F : Type} [Field F] [Algebra K F]
    (ι : Kb →ₐ[K] AlgebraicClosure F)
    {e : TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p)}
    (he : ∀ x, (∀ y, e.bil x y = 0) → x = 0)
    {eF : TopPairing (tateRep A F p) (tateRep A F p) (cycloRep F p)}
    (heF : ∀ x y, eF.bil ((tateComparison ι).hom x) ((tateComparison ι).hom y) =
      (cycloComparison ι).hom (e.bil x y))
    (u : (tateRep A F p).V) (hu : ∀ v, eF.bil u v = 0) : u = 0 := by
  have hC : Function.Injective (cycloComparison (K := K) (Kb := Kb) (p := p) ι).hom := by
    intro a b h
    refine TateModule.ext fun n ↦ Subtype.ext ?_
    have h' : Units.map (ι : Kb →* AlgebraicClosure F)
        (Additive.toMul (TateModule.proj n (a : PadicTateTwist p Kb) : Additive Kbˣ)) =
        Units.map (ι : Kb →* AlgebraicClosure F)
          (Additive.toMul (TateModule.proj n (b : PadicTateTwist p Kb) : Additive Kbˣ)) :=
      congrArg (fun z : cycloRep F p ↦ Additive.toMul
        ((TateModule.proj n (z : PadicTateTwist p (AlgebraicClosure F)) :
          Additive (AlgebraicClosure F)ˣ))) h
    exact congrArg Additive.ofMul (Units.map_injective ι.injective h')
  obtain ⟨x, rfl⟩ := (bijective_tateComparison (A := A) (p := p) ι).2 u
  have hx : x = 0 := he x fun y ↦ hC (by rw [← heF, hu, map_zero])
  rw [hx, map_zero]

end Pairing

section Completions

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]
  {Lw : I → Type} [∀ i, Field (Lw i)] [∀ i, CharZero (Lw i)] [∀ i, Algebra K (Lw i)]
  [∀ i, Algebra ℚ_[p] (Lw i)]

omit [Fintype I] in
/-- `completionsMap` is `ℚ_p`-linear, so when it is bijective it is a `ℚ_p`-linear
isomorphism `ℚ_p ⊗_ℚ K ≅ ∏ᵢ L_i`. -/
theorem nonempty_linearEquiv_of_bijective_completionsMap
    (hL : Function.Bijective (completionsMap p K Lw)) :
    Nonempty (ℚ_[p] ⊗[ℚ] K ≃ₗ[ℚ_[p]] ∀ i, Lw i) := by
  let g : ℚ_[p] ⊗[ℚ] K →ₗ[ℚ_[p]] ∀ i, Lw i :=
    (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId ℚ_[p] (∀ i, Lw i))
      (AlgHom.pi fun i ↦ (algebraMap K (Lw i)).toRatAlgHom)).toLinearMap
  have hg (z : ℚ_[p] ⊗[ℚ] K) : g z = completionsMap p K Lw z := by
    induction z with
    | tmul a x => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  exact ⟨LinearEquiv.ofBijective g ((funext hg : ⇑g = _) ▸ hL)⟩

omit [Fintype I] in
/-- The completions at the places over `p` are finite over `ℚ_p`. -/
theorem finiteDimensional_of_bijective_completionsMap
    (hL : Function.Bijective (completionsMap p K Lw)) (i : I) : FiniteDimensional ℚ_[p] (Lw i) := by
  classical
  obtain ⟨g⟩ := nonempty_linearEquiv_of_bijective_completionsMap hL
  have : Module.Finite ℚ_[p] (∀ i, Lw i) := Module.Finite.equiv g
  exact Module.Finite.of_surjective (LinearMap.proj i) fun y ↦ ⟨Pi.single i y, by simp⟩

/-- **The local degrees at the places over `p` sum to the global degree**:
`∑ᵢ [L_i : ℚ_p] = [K : ℚ]`. -/
theorem sum_finrank_eq_of_bijective_completionsMap
    (hL : Function.Bijective (completionsMap p K Lw)) :
    ∑ i, finrank ℚ_[p] (Lw i) = finrank ℚ K := by
  obtain ⟨g⟩ := nonempty_linearEquiv_of_bijective_completionsMap hL
  have := finiteDimensional_of_bijective_completionsMap hL
  have (i : I) : Module.Free ℚ_[p] (Lw i) := Module.Free.of_divisionRing ℚ_[p] (Lw i)
  rw [← Module.finrank_pi_fintype, ← g.finrank_eq, Module.finrank_baseChange]

end Completions

section Mattuck

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] (A : AbVar k) (L : Type)
  [Field L] [Algebra k L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]

/-- **Standard result.** The integral Kummer image has rank `g [L : ℚ_p]`, for `L` finite over
`ℚ_p` and `g = dim A`. By Mattuck's theorem `A(L)` is a finite group times `ℤ_p^{g [L : ℚ_p]}`
(A. Mattuck, *Abelian varieties over `p`-adic ground fields*, Ann. of Math. 62 (1955), 92–119), and
the Kummer map is injective on `A(L)^∧_p` (the Kummer sequences, with `A(L)[p^∞]` finite; J. S.
Milne, *Arithmetic Duality Theorems*, 2nd ed., I.3), with image the `ℤ_p`-span of the image of
`A(L)`. Rationally this is `dim H¹_f(L, V_pA) = g [L : ℚ_p]` (S. Bloch and K. Kato,
*L-functions and Tamagawa numbers of motives*, Example 3.11). No Lean proof: Mathlib, TauCeti and
openai/math have no structure theorem for the points of an abelian variety over a `p`-adic
field. -/
theorem finrank_kummerImage_eq :
    finrank ℤ_[p] (kummerImage A L p) = A.dimNat * finrank ℚ_[p] L := by
  classical
  let : ValuativeRel L := finiteExtensionValuativeRel ℚ_[p] L
  let : TopologicalSpace L := finiteExtensionNormedFieldTopology ℚ_[p] L
  have : IsNonarchimedeanLocalField L := finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  have : Module.Finite ℤ_[p] (continuousCohomology 1 (tateRep A L p)) := finite_tateRep_H1 A L p
  obtain ⟨F, _, _, ⟨e⟩⟩ := exists_addEquiv_point_finite_prod_padicInt p A L
  set d := A.dimNat * finrank ℚ_[p] L
  -- the Kummer map on the factor `ℤ_p^d`, which is `ℤ_p`-linear and injective
  let ψ : (Fin d → ℤ_[p]) →+ continuousCohomology 1 (tateRep A L p) :=
    (kummer A L p).comp (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr F _))
  let ψL : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] continuousCohomology 1 (tateRep A L p) :=
    { ψ with map_smul' := map_padicInt_smul_tateRep_H1 ψ }
  have hinj : Function.Injective ψL := by
    refine (injective_iff_map_eq_zero ψL).2 fun v hv ↦ funext fun i ↦ ?_
    refine PadicInt.ext_of_toZModPow.1 fun n ↦ ?_
    obtain ⟨Q, hQ⟩ := exists_pow_nsmul_eq_of_kummer_eq_zero _ hv n
    have h := congrArg (fun P ↦ (e P).2 i) hQ
    simp only [map_nsmul, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply, AddMonoidHom.inr_apply] at h
    rw [Pi.zero_apply, map_zero, ← h, Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul, map_mul,
      map_natCast, ZMod.natCast_self, zero_mul]
  -- `|F|` times the Kummer image lies in the image of `ℤ_p^d`
  set N := kummerImage A L p
  have hle : LinearMap.range ψL ≤ N := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.subset_span ⟨_, rfl⟩
  have hm : Nat.card F ≠ 0 := Nat.card_pos.ne'
  have hmN : N ≤ (LinearMap.range ψL).comap ((Nat.card F : ℤ_[p]) • LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, rfl⟩
    refine ⟨Nat.card F • (e P).2, ?_⟩
    change kummer A L p (e.symm (0, _)) = ((Nat.card F : ℤ_[p]) • kummer A L p P)
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
    congr 1
    apply e.injective
    rw [AddEquiv.apply_symm_apply, map_nsmul]
    exact Prod.ext (card_nsmul_eq_zero').symm rfl
  -- so the quotient is torsion, and the ranks agree
  let N' := (LinearMap.range ψL).comap N.subtype
  have h1 : finrank ℤ_[p] N' = d := by
    rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fin_fun]
  have h2 : finrank ℤ_[p] (N ⧸ N') = 0 := by
    refine Module.finrank_eq_zero_iff.2 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := N'.mkQ_surjective x
    refine ⟨Nat.card F, Nat.cast_ne_zero.2 hm, ?_⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hmN y.2
  rw [← N'.finrank_quotient_add_finrank, h1, h2, zero_add]

end Mattuck

/-! ### Local duality for the Kummer image -/

section KummerDuality

variable {k : Type} [Field k] [CharZero k] {A : AbVar k} {L : Type} [Field L] [Algebra k L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]
  {p : ℕ} [Fact p.Prime]

open scoped ValuativeRel in
variable (A L p) in
/-- **Standard result.** The integral Kummer image has half the rank of `H¹(G_L, T_pA)`, for `L` a
nonarchimedean local field of characteristic zero with residue characteristic `ℓ`. If `ℓ = p`, then
`A(L)` is a finite group times `ℤ_p^{g [L : ℚ_p]}` (A. Mattuck, *Abelian varieties over `p`-adic
ground fields*, Ann. of Math. 62 (1955), 92–119), the Kummer map is injective on `A(L)^∧_p` with
image the `ℤ_p`-span of the image of `A(L)`, and `dim H¹(G_L, V_pA) = 2g [L : ℚ_p]` by Tate's local
Euler characteristic formula, since `H⁰ = H² = 0` (J. S. Milne, *Arithmetic Duality Theorems*,
2nd ed., I.2.8; J.-P. Serre, *Galois Cohomology*, II.5.7, Theorem 5). If `ℓ ≠ p`, both ranks are
`0`. This is the rational form of the order count in the proof of Milne, *Arithmetic Duality
Theorems*, I.3.4. No Lean proof: Mathlib, TauCeti and openai/math have no local Tate duality and no
local cohomology of abelian varieties. -/
theorem finrank_tateRep_H1_eq_two_mul_finrank_kummerImage :
    Module.finrank ℤ_[p] (continuousCohomology 1 (tateRep A L p)) =
      2 * Module.finrank ℤ_[p] (kummerImage A L p) := by
  obtain ⟨ℓ, _, hℓ, _, _⟩ := exists_padicAlgebra_of_isNonarchimedeanLocalField L
  by_cases hp : ((p : ℕ) : 𝓀[L]) = 0
  · -- `L` is finite over `ℚ_p`: Tate's rank formula and Mattuck's theorem
    have hq : (ringChar 𝓀[L]).Prime := CharP.char_is_prime 𝓀[L] _
    obtain rfl : ℓ = p :=
      ((Nat.prime_dvd_prime_iff_eq hq Fact.out).1 ((ringChar.spec 𝓀[L] ℓ).1 hℓ)).symm.trans
        ((Nat.prime_dvd_prime_iff_eq hq Fact.out).1 ((ringChar.spec 𝓀[L] p).1 hp))
    rw [finrank_tateRep_H1_eq, finrank_kummerImage_eq, mul_assoc]
  · -- away from `p`, `H¹(G_L, T_pA)` is finite, so both ranks vanish
    have := finite_tateRep_H1_of_natCast_ne_zero A L p hp
    have := finite_tateRep_H1 A L p
    have h0 : Module.finrank ℤ_[p] (continuousCohomology 1 (tateRep A L p)) = 0 := by
      refine Module.finrank_eq_zero_iff.2 fun x ↦
        ⟨(Nat.card (continuousCohomology 1 (tateRep A L p)) : ℤ_[p]),
          Nat.cast_ne_zero.2 Nat.card_pos.ne', ?_⟩
      rw [Nat.cast_smul_eq_nsmul]
      exact card_nsmul_eq_zero'
    rw [h0, Nat.eq_zero_of_le_zero ((Submodule.finrank_le (kummerImage A L p)).trans h0.le)]

/-- **The Kummer image is its own annihilator, up to torsion** (fact 1 of the comment on #650):
for a nondegenerate equivariant pairing `e : T_pA × T_pA → ℤ_p(1)` for which the Kummer image is
isotropic (`hiso`), a class of `H¹(G_L, T_pA)` whose cup product with every local Kummer class
vanishes has a nonzero multiple in the integral Kummer image. For abelian varieties and the Weil
pairing of a polarization this is Tate's local duality (Milne, *Arithmetic Duality Theorems*,
I.3.4); `hiso` holds for the localizations of the pairing of
`exists_topPairing_globalTateRep_isotropic`.

Proof: the cup product pairing is nondegenerate up to torsion
(`exists_nsmul_eq_zero_of_forall_cup_eq_zero`), the Kummer image is isotropic (`hiso`), and it has
half the rank of `H¹(G_L, T_pA)` (`finrank_tateRep_H1_eq_two_mul_finrank_kummerImage`). -/
theorem exists_nsmul_mem_kummerImage_of_forall_cup_kummer_eq_zero
    (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (he : ∀ x, (∀ y, e.bil x y = 0) → x = 0)
    (hiso : ∀ P Q : A.Point L, e.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0)
    (x : continuousCohomology 1 (tateRep A L p))
    (hx : ∀ Q : A.Point L, e.cup 1 1 x (kummer A L p Q) = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ m • x ∈ kummerImage A L p := by
  obtain ⟨f⟩ := nonempty_linearEquiv_cycloRep_H2 L p
  have := finite_tateRep_H1 A L p
  let B := (e.cup 1 1).compr₂ f.toLinearMap
  have hB : ∀ a b, B a b = 0 ↔ e.cup 1 1 a b = 0 := fun a b ↦ f.map_eq_zero_iff
  have hKer : ∀ y : continuousCohomology 1 (tateRep A L p),
      (∀ Q, B y (kummer A L p Q) = 0) → kummerImage A L p ≤ LinearMap.ker (B y) :=
    fun y hy ↦ Submodule.span_le.2 (by rintro _ ⟨Q, rfl⟩; exact hy Q)
  obtain ⟨a, ha0, ha⟩ := exists_smul_mem_of_forall_apply_eq_zero B (kummerImage A L p)
    (fun y hy ↦ by
      obtain ⟨m, hm0, hm⟩ := exists_nsmul_eq_zero_of_forall_cup_eq_zero e he y
        fun z ↦ (hB y z).1 (hy z)
      exact ⟨m, Nat.cast_ne_zero.2 hm0, by rw [Nat.cast_smul_eq_nsmul]; exact hm⟩)
    (fun b hb c hc ↦ by
      have hP : ∀ P, B (kummer A L p P) c = 0 := fun P ↦
        hKer _ (fun Q ↦ (hB _ _).2 (hiso P Q)) hc
      exact (show kummerImage A L p ≤ LinearMap.ker (B.flip c) from
        Submodule.span_le.2 (by rintro _ ⟨P, rfl⟩; exact hP P)) hb)
    (finrank_tateRep_H1_eq_two_mul_finrank_kummerImage A L p).le
    (fun c hc ↦ hKer x (fun Q ↦ (hB _ _).2 (hx Q)) hc)
  refine ⟨p ^ a.valuation, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, ?_⟩
  have hu : (↑(PadicInt.unitCoeff ha0)⁻¹ : ℤ_[p]) * a = ((p ^ a.valuation : ℕ) : ℤ_[p]) := by
    rw [Units.inv_mul_eq_iff_eq_mul, Nat.cast_pow]
    exact PadicInt.unitCoeff_spec ha0
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← hu, mul_smul]
  exact Submodule.smul_mem _ _ ha

end KummerDuality

/-! ### The bound -/

section Bound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (A : AbVar K)
  {Kb : Type} [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] {I : Type} [Fintype I]
  {Lw : I → Type} [∀ i, Field (Lw i)] [∀ i, CharZero (Lw i)] [∀ i, Algebra K (Lw i)]
  [∀ i, Algebra ℚ_[p] (Lw i)]

/-- **Orthogonality of global classes and global points at the places over `p`** (draft §5,
proof of `lem:kcost`, `splitglobal.tex` l.489–501). Let the `L_i` be the completions of `K` at
the places over `p`, each once (`completionsMap` bijective), and `ι i : K̄ → L̄_i` extend
`K → L_i`. For any submodule `U` of `H¹(Gal(K̄/K), T_pA)`, the image `W` of `U` in
`∏ᵢ H¹(L_i, T_pA) / κ(A(L_i))` and the span `G` of the Kummer classes of `A(K)` in
`∏ᵢ H¹(L_i, T_pA)` satisfy `rank W + rank G ≤ [K : ℚ] dim A`.

The `L_i` are finite over `ℚ_p` (`finiteDimensional_of_bijective_completionsMap`), hence
nonarchimedean local fields (TauCeti's `finiteExtension_isNonarchimedeanLocalField`). Pair
`∏ᵢ H¹(L_i, T_pA)` with itself by `B(x, y) = ∑ᵢ τ_i(x_i ∪ y_i)`, for a nondegenerate pairing on
`T_pA` whose localizations make the Kummer images isotropic
(`exists_topPairing_globalTateRep_isotropic`) and the normalized traces
(`exists_linearMap_cycloInv_eq`). The annihilator of `∏ᵢ κ(A(L_i))` lies in it up to torsion
(`exists_nsmul_mem_kummerImage_of_forall_cup_kummer_eq_zero`), and `U` is orthogonal to `G` by
reciprocity (`finsum_cycloInv_locCyclo_cup`), so `rank W + rank G ≤ ∑ᵢ rank κ(A(L_i))`
(`finrank_map_add_finrank_le`). That is `∑ᵢ g [L_i : ℚ_p] = g [K : ℚ]`
(`finrank_kummerImage_eq`, `sum_finrank_eq_of_bijective_completionsMap`). -/
theorem rank_map_kummerCost_add_rank_span_kummer_le
    (hL : Function.Bijective (completionsMap p K Lw)) (ι : ∀ i, Kb →ₐ[K] AlgebraicClosure (Lw i))
    (U : Submodule ℤ_[p] (continuousCohomology 1 (globalTateRep A Kb p))) :
    Module.rank ℤ_[p] (U.map (LinearMap.pi fun i ↦ (kummerImage A (Lw i) p).mkQ ∘ₗ
        (ConcreteCategory.hom (locTate (A := A) (p := p) (ι i) 1)).toLinearMap)) +
      Module.rank ℤ_[p] (Submodule.span ℤ_[p] (Set.range fun (P : A.Point K) (i : I) ↦
        kummer A (Lw i) p (A.map (Algebra.ofId K (Lw i)) P))) ≤
      (Module.finrank ℚ K * A.dimNat : ℕ) := by
  classical
  have hfin : ∀ i, Module.Finite ℚ_[p] (Lw i) := finiteDimensional_of_bijective_completionsMap hL
  let : ∀ i, ValuativeRel (Lw i) := fun i ↦ finiteExtensionValuativeRel ℚ_[p] (Lw i)
  let : ∀ i, TopologicalSpace (Lw i) := fun i ↦ finiteExtensionNormedFieldTopology ℚ_[p] (Lw i)
  have : ∀ i, IsNonarchimedeanLocalField (Lw i) :=
    fun i ↦ finiteExtension_isNonarchimedeanLocalField ℚ_[p] (Lw i)
  have : ∀ i, Module.Finite ℤ_[p] (continuousCohomology 1 (tateRep A (Lw i) p)) :=
    fun i ↦ finite_tateRep_H1 A (Lw i) p
  let κ (i : I) : Submodule ℤ_[p] (continuousCohomology 1 (tateRep A (Lw i) p)) :=
    kummerImage A (Lw i) p
  let Kum := Submodule.pi Set.univ κ
  let loc : continuousCohomology 1 (globalTateRep A Kb p) →ₗ[ℤ_[p]]
      ∀ i, continuousCohomology 1 (tateRep A (Lw i) p) :=
    LinearMap.pi fun i ↦ (ConcreteCategory.hom (locTate (A := A) (p := p) (ι i) 1)).toLinearMap
  let π : (∀ i, continuousCohomology 1 (tateRep A (Lw i) p)) →ₗ[ℤ_[p]]
      ∀ i, continuousCohomology 1 (tateRep A (Lw i) p) ⧸ κ i :=
    LinearMap.pi fun i ↦ (κ i).mkQ ∘ₗ LinearMap.proj i
  let G : Submodule ℤ_[p] (∀ i, continuousCohomology 1 (tateRep A (Lw i) p)) :=
    Submodule.span ℤ_[p] (Set.range fun (P : A.Point K) (i : I) ↦
      kummer A (Lw i) p (A.map (Algebra.ofId K (Lw i)) P))
  have hmap : U.map (LinearMap.pi fun i ↦ (kummerImage A (Lw i) p).mkQ ∘ₗ
      (ConcreteCategory.hom (locTate (A := A) (p := p) (ι i) 1)).toLinearMap) =
      (U.map loc).map π := by
    rw [← Submodule.map_comp]
    rfl
  -- the pairing
  obtain ⟨e, he, hiso⟩ := exists_topPairing_globalTateRep_isotropic A Kb p
  choose eL heL using fun i ↦ exists_topPairing_comparison (ι i) e
  choose τ hτ using fun i ↦ exists_linearMap_cycloInv_eq p (Lw i)
  have hτinj (i : I) (z) (hz : τ i z = 0) : z = 0 :=
    eq_zero_of_forall_cycloInv_eq_zero z fun k ↦ by rw [hτ, hz, map_zero]
  let B : (∀ i, continuousCohomology 1 (tateRep A (Lw i) p)) →ₗ[ℤ_[p]]
      (∀ i, continuousCohomology 1 (tateRep A (Lw i) p)) →ₗ[ℤ_[p]] ℤ_[p] :=
    ∑ i, (((eL i).cup 1 1).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)).compr₂ (τ i)
  have hBapp (x y : ∀ i, continuousCohomology 1 (tateRep A (Lw i) p)) :
      B x y = ∑ i, τ i ((eL i).cup 1 1 (x i) (y i)) := by
    simp [B, LinearMap.sum_apply]
  -- local duality: the annihilator of `Kum` lies in `Kum` up to torsion
  have hB (x) (hx : ∀ y ∈ Kum, B x y = 0) : ∃ a : ℤ_[p], a ≠ 0 ∧ a • x ∈ Kum := by
    have hloc (i : I) : ∃ m : ℕ, m ≠ 0 ∧ m • x i ∈ κ i := by
      refine exists_nsmul_mem_kummerImage_of_forall_cup_kummer_eq_zero (eL i)
        (nondegenerate_of_comparison (ι i) he (heL i)) (hiso (Lw i) (ι i) (eL i) (heL i)) (x i)
        fun Q ↦ hτinj i _ ?_
      have hy : Pi.single i (kummer A (Lw i) p Q) ∈ Kum := by
        refine Submodule.mem_pi.2 fun j _ ↦ ?_
        by_cases hij : j = i
        · rw [hij, Pi.single_eq_same]
          exact Submodule.subset_span ⟨Q, rfl⟩
        · simp [Pi.single_eq_of_ne hij]
      have h := hx _ hy
      rw [hBapp, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (by simp)] at h
      simpa using h
    choose m hm0 hm using hloc
    refine ⟨((∏ i, m i : ℕ) : ℤ_[p]), Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦
      hm0 i), Submodule.mem_pi.2 fun i _ ↦ ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [Pi.smul_apply, Nat.cast_smul_eq_nsmul, hk, mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem _ k (hm i)
  have hK : Kum ≤ LinearMap.ker π := fun x hx ↦ LinearMap.mem_ker.2 <| funext fun i ↦
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_pi.1 hx i trivial)
  have hG : G ≤ Kum := Submodule.span_le.2 <| by
    rintro _ ⟨P, rfl⟩
    exact Submodule.mem_pi.2 fun i _ ↦ Submodule.subset_span ⟨_, rfl⟩
  -- reciprocity: global classes are orthogonal to global points
  have horth : ∀ x ∈ U.map loc, ∀ y ∈ G, B x y = 0 := by
    rintro _ ⟨c, -, rfl⟩ y hy
    refine (Submodule.span_le (p := LinearMap.ker (B (loc c)))).2 ?_ hy
    rintro _ ⟨P, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hBapp]
    have hz (i : I) : (eL i).cup 1 1 (loc c i)
        (kummer A (Lw i) p (A.map (Algebra.ofId K (Lw i)) P)) =
        locCyclo (ι i) 2 (e.cup 1 1 c (globalKummer A Kb p P)) := by
      rw [← locTate_globalKummer (ι i) P]
      exact (e.cup_map (eL i) (decompHom (ι i)) (tateComparison (ι i)) (tateComparison (ι i))
        (cycloComparison (ι i)) (fun x y ↦ (heL i x y).symm) 1 1 c _).symm
    refine (Finset.sum_congr rfl fun i _ ↦ congrArg (τ i) (hz i)).trans ?_
    refine eq_zero_of_forall_padicCircle_eq_zero p fun k ↦ ?_
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ (hτ i k _).symm).trans ?_
    have := finsum_cycloInv_locCyclo_cup A hL ι e c (globalKummer A Kb p P) k
    rwa [finsum_eq_sum_of_fintype] at this
  have hle := finrank_map_add_finrank_le B π hK hG hB horth
  have hKap := finrank_pi_le κ
  have hdim : ∑ i, finrank ℤ_[p] (κ i) = finrank ℚ K * A.dimNat := by
    simp only [κ, finrank_kummerImage_eq]
    rw [← Finset.mul_sum, sum_finrank_eq_of_bijective_completionsMap hL, mul_comm]
  rw [hmap, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank]
  exact_mod_cast (hle.trans hKap).trans hdim.le

end Bound

end

end SectionConjecture.Standard
