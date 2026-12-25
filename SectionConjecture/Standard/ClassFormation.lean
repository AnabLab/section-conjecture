import SectionConjecture.Standard.ClassFormation.Cyclic
import SectionConjecture.Standard.ClassFormation.High
import SectionConjecture.Standard.ClassFormation.Shapiro
import SectionConjecture.Standard.ClassFormation.Shift

/-!
# Tate–Nakayama for finite discrete modules

The definitions and the statement of the class formation axioms are in
`SectionConjecture.Standard.ClassFormation.Basic`. We use the two exact sequences
for Ext and the compatibility of the Yoneda product with Shapiro's isomorphisms.
Higher Ext vanishes by primary decomposition and restriction to a Sylow subgroup
of the finite action group. The cyclic case uses Tate's cup product theorem on
finite quotients and inflation to continuous cohomology.
-/

namespace SectionConjecture.Standard

open CategoryTheory Abelian

universe u

namespace DiscreteMod

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H]

section

variable [CompactSpace G]

variable {C : DiscreteMod G} {inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}

private theorem induced_two (U : OpenNormalSubgroup G) (A : Type u)
    [AddCommGroup A] [Finite A]
    (hC : ∀ p : ℕ, p.Prime → p ∣ Nat.card A → IsPClassFormation p C inv) :
    Function.Bijective (alphaMap (invTop inv) (finiteCoind U A) 2 le_rfl) := by
  refine induced_alphaMap U A 2 le_rfl hC fun p hp hd k ↦ ?_
  have h := hC p hp hd
  have hu := U.toOpenSubgroup.isOpen
  exact bijective_alphaMap_two_trivialZMod _ _ (pow_pos hp.pos k) _
    (h.inv_injective _ hu) (fun a ha ↦ h.inv_surjective_pPrimary _ hu a ⟨k, ha⟩)
    (h.subsingleton_one _ hu)

private theorem surjective_two (M : DiscreteMod G) [Finite M.obj.V]
    (hC : ∀ p : ℕ, p.Prime → p ∣ Nat.card M.obj.V → IsPClassFormation p C inv) :
    Function.Surjective (alphaMap (invTop inv) M 2 le_rfl) := by
  obtain ⟨U, _, Q, _, _, f, g, w, hS⟩ := exists_finiteCoind_shortExact M
  exact surjective_alphaMap_two_of_shortExact _ hS (induced_two U M.obj.V hC).2

/-- The two passes through the long exact sequences in Milne I, proof of
Theorem 1.8. Surjectivity holds without any higher cohomology input. -/
theorem bijective_two_of_high (M : DiscreteMod G) [Finite M.obj.V]
    (hC : ∀ p : ℕ, p.Prime → p ∣ Nat.card M.obj.V → IsPClassFormation p C inv)
    (hh : ∀ p : ℕ, p.Prime → p ∣ Nat.card M.obj.V → ∀ U : Subgroup G,
      IsOpen (U : Set G) → ∀ r : ℕ, 3 ≤ r →
        Function.Bijective (fun x : cohSub U C r ↦ p • x)) :
    Function.Bijective (alphaMap (invTop inv) M 2 le_rfl) ∧
      ∀ r, 3 ≤ r → Subsingleton (Ext M C r) := by
  refine ⟨?_, subsingleton_ext_of_high M hC hh⟩
  obtain ⟨U, _, Q, hQ, hd, f, g, w, hS⟩ := exists_finiteCoind_shortExact M
  have hc (p : ℕ) (hp : p.Prime) (hq : p ∣ Nat.card Q.obj.V) :=
    hC p hp (hd p hp hq)
  exact bijective_alphaMap_two_of_shortExact _ hS (induced_two U M.obj.V hC)
    (subsingleton_ext_of_high Q hc (fun p hp he ↦ hh p hp (hd p hp he)) 3 le_rfl)
    (surjective_two Q hc)

end

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Standard result.** Tate–Nakayama for a class formation, in degrees `r ≥ 2`. Let `G` be a
profinite group, `C` a discrete `G`-module with maps `inv` and `M` a finite discrete `G`-module
such that `(G, C, inv)` is a `p`-class formation (`IsPClassFormation`) for every prime `p` dividing
the order of `M`. Then `α²(G, M) : Ext²_G(M, C) → Hom(H⁰(G, M), ℚ/ℤ)`, `x ↦ (y ↦ inv(y ∘ x))`, is
bijective, and `Ext^r_G(M, C) = 0` for `r ≥ 3`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Theorem 1.13 (a),
p. 25 (for `r ≥ 3` the target `H^{2-r}(G, M)^*` is zero), applied to the `p`-primary components of
`M`, one prime at a time; it comes from Theorem 1.8 and its proof, pp. 21–24, which uses the
Tate–Nakayama theorem for finite groups (Milne, Theorem 0.3; J.-P. Serre, *Local Fields*, IX §8).
Piece A of the plan on issue #1768. Searched Mathlib, TauCeti, openai/math and ClassFieldTheory.
TauCeti has Artin–Tate class formations on finite layers, `TauCeti.ClassFieldTheory.ClassFormation`
(`NumberTheory/ClassFieldTheory/Formation/ClassFormation.lean`), with Tate's theorem `tateIso`
(Tate cohomology of the finite layers, in every degree) and the Artin map; it has no `Ext`, no
maps `α^r` and no Tate–Nakayama theorem for a module `M`. None of the others has class formations;
ClassFieldTheory has the class-field axiom for idèle classes, without `Ext`. -/
theorem bijective_alphaMap_two_and_subsingleton_ext (C : DiscreteMod G)
    (inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ))
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
    (hC : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → IsPClassFormation p C inv) :
    Function.Bijective (alphaMap (invTop inv) (of G M) 2 le_rfl) ∧
      ∀ r, 3 ≤ r → Subsingleton (Ext (of G M) C r) := by
  have : Finite (of G M).obj.V := ‹Finite M›
  exact bijective_two_of_high (of G M) hC fun p hp hd ↦
    (hC p hp hd).bijective_high_open hp

section

variable {C : DiscreteMod G} {inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}

-- Express the degree-two statement for a bundled discrete module, so it applies to cokernels.
private theorem bijective_two_finite (M : DiscreteMod G) [Finite M.obj.V]
    (hC : ∀ p : ℕ, p.Prime → p ∣ Nat.card M.obj.V → IsPClassFormation p C inv) :
    Function.Bijective (alphaMap (invTop inv) M 2 le_rfl) := by
  rcases M with ⟨@⟨A, hA, hM, ρ⟩, hopen⟩
  have he : hM = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  subst hM
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : DistribMulAction G A :=
    { smul := fun g x ↦ ρ g x
      one_smul := fun x ↦ by change ρ 1 x = x; rw [map_one]; rfl
      mul_smul := fun g h x ↦ by change ρ (g * h) x = ρ g (ρ h x); rw [map_mul]; rfl
      smul_zero := fun g ↦ map_zero (ρ g)
      smul_add := fun g ↦ map_add (ρ g) }
  let : ContinuousSMul G A := continuousSMul_iff_stabilizer_isOpen.mpr hopen
  have : Finite A := ‹Finite _›
  exact (bijective_alphaMap_two_and_subsingleton_ext C inv A hC).1

-- The first pass gives surjectivity for every finite module. Applying it also to
-- the quotient in the short exact sequence gives the other half of the five lemma.
private theorem alphaMap_one_shift (M : DiscreteMod G) [Finite M.obj.V]
    (hC : ∀ p : ℕ, p.Prime → p ∣ Nat.card M.obj.V → IsPClassFormation p C inv)
    (hα : ∀ p : ℕ, p.Prime → p ∣ Nat.card M.obj.V →
      ∀ U : Subgroup G, IsOpen (U : Set G) → ∀ k : ℕ,
        Function.Bijective (alphaMap (inv U) (trivialZMod U (p ^ k)) 1 (by decide))) :
    Function.Surjective (alphaMap (invTop inv) M 1 (by decide)) ∧
        ((∀ Q : DiscreteMod G, Finite Q.obj.V →
           (∀ p : ℕ, p.Prime → p ∣ Nat.card Q.obj.V → p ∣ Nat.card M.obj.V) →
             Function.Surjective (alphaMap (invTop inv) Q 1 (by decide))) →
         Function.Bijective (alphaMap (invTop inv) M 1 (by decide))) := by
  obtain ⟨U, _, Q, hQ, hd, f, g, w, hS⟩ := exists_finiteCoind_shortExact M
  have hB := induced_alphaMap U M.obj.V 1 (by decide) hC fun p hp hp' ↦
    hα p hp hp' U.toSubgroup U.toOpenSubgroup.isOpen
  have hQ₂ := bijective_two_finite Q fun p hp hd' ↦ hC p hp (hd p hp hd')
  let B := finiteCoind U M.obj.V
  let : Finite (G ⧸ U.toSubgroup) :=
    U.toSubgroup.quotient_finite_of_isOpen U.toOpenSubgroup.isOpen
  let e := finiteCoindEquiv U M.obj.V
  have : Finite B.obj.V := Finite.of_equiv _ e.symm.toEquiv
  have hB₂ := bijective_two_finite B fun p hp hd' ↦ hC p hp (by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun] at hd'
    exact hp.dvd_of_dvd_pow hd')
  exact ⟨surjective_alphaMap_one_of_shortExact _ hS hB hQ₂ hB₂.1,
    fun hs ↦ bijective_alphaMap_one_of_shortExact _ hS hB hQ₂ hB₂.1 (hs Q hQ hd)⟩

end

/-- **Standard result.** Tate–Nakayama for a class formation, in degree one. Let `G` be a
profinite group, `C` a discrete `G`-module with maps `inv` and `M` a finite discrete `G`-module
such that, for every prime `p` dividing the order of `M`, `(G, C, inv)` is a `p`-class formation
(`IsPClassFormation`) and `α¹(U, ℤ/p^m) : Ext¹_U(ℤ/p^m, C) → Hom(H¹(U, ℤ/p^m), ℚ/ℤ)` is bijective
for every open subgroup `U` and every `m`. Then
`α¹(G, M) : Ext¹_G(M, C) → Hom(H¹(G, M), ℚ/ℤ)`, `x ↦ (y ↦ inv(y ∘ x))`, is bijective.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Theorem 1.13 (b),
p. 25, applied to the `p`-primary components of `M`, from the proof of Theorem 1.8, pp. 21–24.
Piece A of the plan on issue #1768. Searched as for
`bijective_alphaMap_two_and_subsingleton_ext`. -/
theorem bijective_alphaMap_one (C : DiscreteMod G)
    (inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ))
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
    (hC : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → IsPClassFormation p C inv)
    (hα : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → ∀ U : Subgroup G, IsOpen (U : Set G) → ∀ m : ℕ,
      Function.Bijective (alphaMap (inv U) (trivialZMod U (p ^ m)) 1 (by norm_num))) :
    Function.Bijective (alphaMap (invTop inv) (of G M) 1 (by norm_num)) := by
  have : Finite (of G M).obj.V := ‹Finite M›
  refine (alphaMap_one_shift (of G M) hC hα).2 fun Q hQ hd ↦ ?_
  exact (alphaMap_one_shift Q (fun p hp h ↦ hC p hp (hd p hp h))
    (fun p hp h ↦ hα p hp (hd p hp h))).1

end DiscreteMod

end SectionConjecture.Standard
