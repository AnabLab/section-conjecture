import SectionConjecture.Standard.TateDuality
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Poitou–Tate duality for `V_pA` in its self-annihilator form (statements)

The second part of item LD of the plan on #557 (#706), in the form posted on #706. The bound
`eq:pt` of the draft (`splitglobal.tex` l.358–376, #708) uses that the image of the global
cohomology `H¹(G_{L,S}, V_pA)` in `⊕_{w ∈ S} H¹(L_w, V_pA)` is its own annihilator, by
Poitou–Tate duality and rational Weil self-duality.

**Only the places over `p` matter, and no `G_{L,S}` is needed.** At a place `w ∤ p`,
`H¹(L_w, V_pA) = 0` by the local Euler characteristic, since `H⁰ = H² = 0` there. So every class of
`H¹(Gal(L̄/L), V_pA)` is rationally trivial at each `w ∤ p`, in particular unramified outside `p`
and the places of bad reduction, and `H¹(G_L, V_pA) = H¹(G_{L,S}, V_pA)`. The statements below are
over `Gal(L̄/L)`, and the sums run over the places over `p`.

**The places over `p`.** For a number field `L`, a finite family of nonarchimedean local fields
`L_i`, each an `L`-algebra and a `ℚ_p`-algebra, is the family of completions of `L` at the places
over `p`, each once, exactly when the canonical map `ℚ_p ⊗_ℚ L → ∏ᵢ L_i` is bijective
(`completionsMap`). The structure of nonarchimedean local field on each `L_i` is unique
(F. K. Schmidt), so nothing below depends on it. `ι i : L̄ → L̄_i` is any extension of `L → L_i`;
the localization of a class does not depend on its choice.

**The pairing** is a parameter, as in `Standard/TateDuality.lean`: a Galois-equivariant pairing
`e : T_pA × T_pA → ℤ_p(1)` over `L`, nondegenerate for the second statement, and local pairings
`eL i` over the `L_i` that agree with `e` along the comparison maps.

## Statements

* `finsum_cycloInv_locCyclo_cup`: **isotropy.** For global classes `c, c'`, the local invariants of
  `c ∪ c'` at the places over `p` sum to zero, at every level `p^k`. This is reciprocity
  (Albert–Brauer–Hasse–Noether, NSW (8.1.17)) for the levels of the global class `c ∪ c'`; the other
  places contribute nothing, since there `c` is torsion and `H²(L_w, ℤ_p(1))` is torsion free (or
  zero).
* `exists_locTate_eq_nsmul_of_forall_finsum_cycloInv_cup_eq_zero`: **maximality, up to torsion.**
  A family of local classes orthogonal to all global classes has a nonzero multiple that is the
  localization of a global class.

When `p` splits completely in `K`, the completions over `p` are `ℚ_p` along the embeddings
`σ : K →+* ℚ_p` (`bijective_completionsMap_embQp`, proved), and isotropy against Kummer classes
of global points is `finsum_cycloInv_locCyclo_cup_globalKummer` (fact 2 of the comment on #650),
proved from `finsum_cycloInv_locCyclo_cup`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §4 (Poitou–Tate) and I.6.15
  (orthogonality of Kummer images, for `finsum_cycloInv_locCyclo_cup_globalKummer`).
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.17) (the
  sum formula `0 → Br(k) → ⊕_v Br(k_v) → ℚ/ℤ → 0`) and Chapter VIII, §6 (the Poitou–Tate
  sequence).
-/

open TauCeti SAV CategoryTheory TensorProduct

namespace SectionConjecture.Standard

noncomputable section

section General

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] {I : Type} (Lw : I → Type)
  [∀ i, Field (Lw i)] [∀ i, CharZero (Lw i)] [∀ i, Algebra L (Lw i)]
  [∀ i, Algebra ℚ_[p] (Lw i)] [CharZero L]

/-- The canonical map `ℚ_p ⊗_ℚ L → ∏ᵢ L_i`. It is bijective exactly when the `L_i` are the
completions of `L` at the places over `p`, each once. -/
def completionsMap : ℚ_[p] ⊗[ℚ] L →ₐ[ℚ] (∀ i, Lw i) :=
  AlgHom.pi fun i ↦ Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw i)).toRatAlgHom
    (algebraMap L (Lw i)).toRatAlgHom

variable {p L Lw} [NumberField L] [Finite I] [∀ i, ValuativeRel (Lw i)]
  [∀ i, TopologicalSpace (Lw i)] [∀ i, IsNonarchimedeanLocalField (Lw i)]
  (A : AbVar L) {Lb : Type} [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]

/-- **Standard result.** Isotropy of the global image (reciprocity). Let the `L_i` be the
completions of `L` at the places over `p` (`completionsMap` bijective), and `ι i : L̄ → L̄_i` extend
`L → L_i`. For every equivariant pairing `e : T_pA × T_pA → ℤ_p(1)` over `L` and all
`c, c' ∈ H¹(Gal(L̄/L), T_pA)`, the local invariants of `c ∪ c'` at the places over `p` sum to zero,
at every level `p^k`.

This is the sum formula of Albert–Brauer–Hasse–Noether for the levels of the global class
`c ∪ c' ∈ H²(Gal(L̄/L), ℤ_p(1))`: the exact sequence `0 → Br(L) → ⊕_w Br(L_w) → ℚ/ℤ → 0`
(Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, (8.1.17)). At a finite place
`w ∤ p`, `H¹(L_w, T_pA)` is finite and `H²(L_w, ℤ_p(1)) ≅ ℤ_p` is torsion free, and at the infinite
places `H²(L_w, ℤ_p(1)) = 0`, so the other places contribute nothing. No Lean proof: Mathlib,
TauCeti and openai/math have no Brauer reciprocity sum and no Poitou–Tate duality. -/
theorem finsum_cycloInv_locCyclo_cup (hL : Function.Bijective (completionsMap p L Lw))
    (ι : ∀ i, Lb →ₐ[L] AlgebraicClosure (Lw i))
    (e : TopPairing (globalTateRep A Lb p) (globalTateRep A Lb p) (globalCycloRep L Lb p))
    (c c' : continuousCohomology 1 (globalTateRep A Lb p)) (k : ℕ) :
    ∑ᶠ i, cycloInv (Lw i) p k (locCyclo (ι i) 2 (e.cup 1 1 c c')) = 0 := by
  sorry

/-- **Standard result.** The global image is its own annihilator, up to torsion (Poitou–Tate duality
with rational Weil self-duality; `splitglobal.tex` l.358–361). Let the `L_i` be the completions of
`L` at the places over `p` (`completionsMap` bijective), `ι i : L̄ → L̄_i` extend `L → L_i`, `e` a
nondegenerate equivariant pairing `T_pA × T_pA → ℤ_p(1)` over `L`, and `eL i` local pairings that
agree with `e` along the comparison maps. If a family `x` of local classes in `H¹(G_{L_i}, T_pA)` is
orthogonal to the localizations of all global classes, then a nonzero multiple of `x` is the
localization of a global class.

Rationally: by Poitou–Tate, the image of `H¹(G_{L,S}, V)` in `⊕_{w ∈ S} H¹(L_w, V)` is the exact
annihilator of the image of `H¹(G_{L,S}, V^*(1))` (Milne, *Arithmetic Duality Theorems*, I.4.10;
Neukirch–Schmidt–Wingberg, VIII §6), and `e` identifies `V` with `V^*(1)`. The places `w ∤ p`
drop out because `H¹(L_w, V) = 0`, and `H¹(G_{L,S}, V) = H¹(G_L, V)`. No Lean proof: Mathlib,
TauCeti and openai/math have no Poitou–Tate duality. -/
theorem exists_locTate_eq_nsmul_of_forall_finsum_cycloInv_cup_eq_zero
    (hL : Function.Bijective (completionsMap p L Lw)) (ι : ∀ i, Lb →ₐ[L] AlgebraicClosure (Lw i))
    (e : TopPairing (globalTateRep A Lb p) (globalTateRep A Lb p) (globalCycloRep L Lb p))
    (he : ∀ x, (∀ y, e.bil x y = 0) → x = 0)
    (eL : ∀ i, TopPairing (tateRep A (Lw i) p) (tateRep A (Lw i) p) (cycloRep (Lw i) p))
    (heL : ∀ i x y, (eL i).bil ((tateComparison (ι i)).hom x) ((tateComparison (ι i)).hom y) =
      (cycloComparison (ι i)).hom (e.bil x y))
    (x : ∀ i, continuousCohomology 1 (tateRep A (Lw i) p))
    (hx : ∀ (c : continuousCohomology 1 (globalTateRep A Lb p)) (k : ℕ),
      ∑ᶠ i, cycloInv (Lw i) p k ((eL i).cup 1 1 (x i) (locTate (ι i) 1 c)) = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ c : continuousCohomology 1 (globalTateRep A Lb p),
      ∀ i, locTate (ι i) 1 c = m • x i := by
  sorry

end General

/-! ### The case where `p` splits completely -/

section Split

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

instance (σ : K →+* ℚ_[p]) : Algebra ℚ_[p] (EmbQp p σ) := inferInstanceAs (Algebra ℚ_[p] ℚ_[p])

variable (p) in
/-- **When `p` splits completely in `K`, the completions over `p` are the `ℚ_p` along the
embeddings `σ : K →+* ℚ_p`**: the canonical map `ℚ_p ⊗_ℚ K → ∏_σ ℚ_p` is bijective. It is
`ℚ_p`-linear and onto by Dedekind's independence of the characters `σ`, and both sides have
dimension `[K : ℚ]` over `ℚ_p`. -/
theorem bijective_completionsMap_embQp (hsplit : Nat.card (K →+* ℚ_[p]) = Module.finrank ℚ K) :
    Function.Bijective (completionsMap p K (EmbQp p : (K →+* ℚ_[p]) → Type)) := by
  classical
  let g : ℚ_[p] ⊗[ℚ] K →ₗ[ℚ_[p]] ((K →+* ℚ_[p]) → ℚ_[p]) :=
    (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId ℚ_[p] ((K →+* ℚ_[p]) → ℚ_[p]))
      (AlgHom.pi fun σ : K →+* ℚ_[p] ↦ σ.toRatAlgHom)).toLinearMap
  have hg (z : ℚ_[p] ⊗[ℚ] K) : g z = completionsMap p K (EmbQp p) z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; rfl
    | tmul a x => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]; rfl
  have hsurj : Function.Surjective g := by
    rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
    intro φ hφ
    -- the values of `φ` on the standard basis are the coefficients of a vanishing combination of
    -- the characters `σ`
    have hgx (x : K) : g ((1 : ℚ_[p]) ⊗ₜ[ℚ] x) = fun σ ↦ σ x := by
      funext σ
      simp [g]
    have hc : ∀ x : K, ∑ σ : K →+* ℚ_[p], φ (Pi.single σ 1) * σ x = 0 := by
      intro x
      have h := LinearMap.congr_fun hφ ((1 : ℚ_[p]) ⊗ₜ[ℚ] x)
      rw [LinearMap.dualMap_apply, LinearMap.zero_apply, hgx,
        ← Finset.univ_sum_single (fun σ : K →+* ℚ_[p] ↦ σ x), map_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [show (Pi.single σ (σ x) : (K →+* ℚ_[p]) → ℚ_[p]) = σ x • Pi.single σ 1 from by
        ext τ
        by_cases h : τ = σ <;> simp [h], map_smul, smul_eq_mul, mul_comm]
    have hli := (linearIndependent_monoidHom K ℚ_[p]).comp
      (fun σ : K →+* ℚ_[p] ↦ (σ : K →* ℚ_[p])) fun σ τ h ↦ RingHom.ext fun x ↦
        DFunLike.congr_fun h x
    have h0 := Fintype.linearIndependent_iff.1 hli (fun σ ↦ φ (Pi.single σ 1))
      (funext fun x ↦ by simpa [Finset.sum_apply] using hc x)
    exact (Pi.basisFun ℚ_[p] (K →+* ℚ_[p])).ext fun σ ↦ by simpa using h0 σ
  have hdim : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℚ] K) =
      Module.finrank ℚ_[p] ((K →+* ℚ_[p]) → ℚ_[p]) := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, ← hsplit,
      Nat.card_eq_fintype_card]
  have hbij : Function.Bijective g :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩
  exact (funext hg : ⇑g = _) ▸ hbij

variable (A : AbVar K) (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] (p)

/-- **Reciprocity against Kummer classes of global points** (fact 2 of the comment on #650). Let
`p` split completely in `K`, so that the places over `p` are the embeddings `σ : K →+* ℚ_p`, with
completion `EmbQp p σ`, and let `ι σ : K̄ → ℚ̄_p` extend `σ`. For every equivariant pairing
`e : T_pA × T_pA → ℤ_p(1)`, every `c ∈ H¹(Gal(K̄/K), T_pA)` and `Q ∈ A(K)`, the local invariants of
`c ∪ κ(Q)` at the places over `p` sum to zero, at every level `p^k`. This is the isotropy
`finsum_cycloInv_locCyclo_cup` for `c' = κ(Q)`, since the `EmbQp p σ` are the completions over `p`
(`bijective_completionsMap_embQp`); compare Milne, *Arithmetic Duality Theorems*, I.6.15. -/
theorem finsum_cycloInv_locCyclo_cup_globalKummer
    (hsplit : Nat.card (K →+* ℚ_[p]) = Module.finrank ℚ K)
    (e : TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p))
    (ι : ∀ σ : K →+* ℚ_[p], Kb →ₐ[K] AlgebraicClosure (EmbQp p σ))
    (c : continuousCohomology 1 (globalTateRep A Kb p)) (Q : A.Point K) (k : ℕ) :
    ∑ᶠ σ : K →+* ℚ_[p], cycloInv (EmbQp p σ) p k
      (locCyclo (ι σ) 2 (e.cup 1 1 c (globalKummer A Kb p Q))) = 0 :=
  finsum_cycloInv_locCyclo_cup A (bijective_completionsMap_embQp p hsplit) ι e c _ k

end Split

end

end SectionConjecture.Standard
