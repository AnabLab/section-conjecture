/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Solvable
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Sylow
import Mathlib.GroupTheory.Nilpotent
import TauCeti.GroupTheory.Solvable
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction

/-!
# Reducing `H¹ = 0` and `#H² ∣ #G` to subquotients of prime order

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RepresentationTheory/Homological/GroupCohomology/PrimeIndex.lean`.
Includes the joint injectivity lemma from
`TauCeti/RepresentationTheory/Homological/GroupCohomology/Sylow.lean` at the same commit.
Uses the pinned spelling `Sylow.isPGroup'` for the projection.

Let `A` be a representation of a finite group `G`. Suppose that for every prime `p`, every
`p`-subgroup `H` of `G` and every normal subgroup `N` of prime index in `H`,

```text
H¹(H ⧸ N, A^N) = 0    and    #H²(H ⧸ N, A^N) ∣ [H : N].
```

Then `H¹(G, A) = 0` (`isZero_groupCohomology_one_of_prime_index`) and the order of `H²(G, A)`
divides `#G` (`natCard_groupCohomology_two_dvd_natCard_of_prime_index`). No solvability of `G`
is assumed.

This is the Sylow and tower argument by which, for the idele classes `C_L` of a finite Galois
extension `L/K` of number fields, the vanishing of `H¹(Gal(L/K), C_L)` and the second fundamental
inequality in its cohomological form `#H²(Gal(L/K), C_L) ∣ [L : K]` are reduced to cyclic
extensions of prime degree. For those, the two hypotheses follow from the two fundamental
inequalities through the Herbrand quotient.

## Main statements

* `TauCeti.groupCohomology.isZero_groupCohomology_one_of_prime_index`: `H¹(G, A) = 0`.
* `TauCeti.groupCohomology.natCard_groupCohomology_two_dvd_natCard_of_prime_index`: the order of
  `H²(G, A)` divides `#G`; in particular `H²(G, A)` is finite.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, §5 (the proof of Theorem 5.1), and
  Chapter II, §1 (restriction to Sylow subgroups and the inflation-restriction sequence).
-/

public section

universe u

open CategoryTheory Limits Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

section

variable [Finite G] (A : Rep k G) (n : ℕ)

/-- **Restriction to the Sylow subgroups is jointly injective** (Milne II 1.33): an element of
`Hⁿ⁺¹(G, A)` whose restriction vanishes, for every prime `p` dividing the order of `G`, on some
Sylow `p`-subgroup is zero. -/
theorem eq_zero_of_map_sylow_eq_zero {x : groupCohomology A (n + 1)}
    (h : ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∃ P : Sylow p G,
      map (P : Subgroup G).subtype (𝟙 (res (P : Subgroup G).subtype A)) (n + 1) x = 0) :
    x = 0 := by
  suffices hsub : ∀ (m : ℕ) (y : groupCohomology A (n + 1)), m ∣ Nat.card G → 0 < m →
      m • y = 0 → (∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∃ P : Sylow p G,
        map (P : Subgroup G).subtype (𝟙 (res (P : Subgroup G).subtype A)) (n + 1) y = 0) →
      y = 0 from
    hsub _ x dvd_rfl Nat.card_pos (natCard_nsmul_eq_zero x) h
  intro m
  -- Peel the primes off `m`: an element killed by `p ^ m * a` with `p ∤ a` has `a • y` killed by
  -- `p ^ m` and by restriction to a Sylow `p`-subgroup, hence `a • y = 0`.
  induction m using Nat.recOnPrimePow with
  | zero => exact fun _ _ h0 _ _ ↦ absurd h0 (lt_irrefl 0)
  | one => exact fun y _ _ hy _ ↦ by simpa using hy
  | prime_pow_mul a p m hp _ hm ih =>
    intro y hdiv hpos hy hres
    have : Fact p.Prime := ⟨hp⟩
    have hpdiv : p ∣ Nat.card G :=
      ((dvd_pow_self p hm.ne').trans (dvd_mul_right _ _)).trans hdiv
    obtain ⟨P, hP⟩ := hres p hpdiv
    exact ih y ((dvd_mul_left _ _).trans hdiv) (Nat.pos_of_mul_pos_left hpos)
      (eq_zero_of_pow_nsmul_eq_zero_of_map_sylow_eq_zero A (n + 1) p P (j := m)
        (by rw [← mul_smul, hy]) (by rw [map_nsmul, hP, smul_zero])) hres

end

/- The proof first treats a finite `p`-group by induction on its order: it is solvable, so it has a
normal subgroup of prime index, the inflation-restriction sequence
`0 ⟶ H¹(H ⧸ N, A^N) ⟶ H¹(H, A) ⟶ H¹(N, A)` is always exact, and
`natCard_groupCohomology_two_dvd_natCard` bounds `H²` once `H¹` vanishes on every subgroup. The
restrictions to one Sylow `p`-subgroup for each prime `p` together detect every class in positive
degree (`eq_zero_of_map_sylow_eq_zero`). So `H¹(G, A)` vanishes, and `H²(G, A)` embeds in the
product of the `H²(P, A)` over these Sylow subgroups `P`, whose order divides `∏ #P = #G`.

As in `TauCeti.RepresentationTheory.Homological.GroupCohomology.Solvable`, subgroups of `G` enter
through injective homomorphisms `H →* G`, so that a subgroup of a subgroup is again one, by
composition. -/

/-- The `p`-group case of `isZero_groupCohomology_one_of_prime_index`: `H¹(H, A)` vanishes for
every finite `p`-group `H` of order `n` mapping injectively to `G`. -/
private theorem isZero_groupCohomology_one_res_of_isPGroup [Finite G] (A : Rep k G)
    (h1 : ∀ (p : ℕ) [Fact p.Prime] (H : Type u) [Group H], IsPGroup p H → ∀ (f : H →* G),
      Function.Injective f → ∀ (N : Subgroup H) [N.Normal], N.index.Prime →
        IsZero (groupCohomology ((res f A).quotientToInvariants N) 1))
    (p : ℕ) [Fact p.Prime] (n : ℕ) : ∀ (H : Type u) [Group H], IsPGroup p H → ∀ (f : H →* G),
      Function.Injective f → Nat.card H = n → IsZero (groupCohomology (res f A) 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ hH f hf hn
  have : Finite H := Finite.of_injective f hf
  have : Group.IsSolvable H := have := hH.isNilpotent; inferInstance
  rcases subsingleton_or_nontrivial H with _ | _
  · exact isZero_groupCohomology_succ_of_subsingleton (res f A) 0
  obtain ⟨N, hN, hp⟩ := Group.IsSolvable.exists_normal_index_prime H
  have hlt : Nat.card N < n := by
    have := hp.two_le
    have : 0 < Nat.card N := Nat.card_pos
    have := hn ▸ N.card_mul_index
    nlinarith
  -- `H¹(H ⧸ N, A^N) ⟶ H¹(H, A) ⟶ H¹(N, A)` is exact with vanishing outer terms
  have hS := H1InfRes_exact (res f A) N
  exact hS.isZero_X₂ ((h1 p H hH f hf N hp).eq_of_src _ _)
    ((ih _ hlt N (hH.to_subgroup N) (f.comp N.subtype) (hf.comp Subtype.val_injective)
      rfl).eq_of_tgt _ _)

/-- The `p`-group case of `natCard_groupCohomology_two_dvd_natCard_of_prime_index`, for a `p`-group
`H` mapping injectively to `G`. -/
private theorem natCard_groupCohomology_two_res_dvd_of_isPGroup [Finite G] (A : Rep k G)
    (h1 : ∀ (p : ℕ) [Fact p.Prime] (H : Type u) [Group H], IsPGroup p H → ∀ (f : H →* G),
      Function.Injective f → ∀ (N : Subgroup H) [N.Normal], N.index.Prime →
        IsZero (groupCohomology ((res f A).quotientToInvariants N) 1))
    (h2 : ∀ (p : ℕ) [Fact p.Prime] (H : Type u) [Group H], IsPGroup p H → ∀ (f : H →* G),
      Function.Injective f → ∀ (N : Subgroup H) [N.Normal], N.index.Prime →
        Nat.card (groupCohomology ((res f A).quotientToInvariants N) 2) ∣ N.index)
    (p : ℕ) [Fact p.Prime] (H : Type u) [Group H] (hH : IsPGroup p H) (f : H →* G)
    (hf : Function.Injective f) :
    Nat.card (groupCohomology (res f A) 2) ∣ Nat.card H := by
  have : Finite H := Finite.of_injective f hf
  have : Group.IsSolvable H := have := hH.isNilpotent; inferInstance
  refine natCard_groupCohomology_two_dvd_natCard (res f A)
    (fun H' _ f' hf' => isZero_groupCohomology_one_res_of_isPGroup A h1 p _ H'
      (hH.of_injective f' hf') (f.comp f') (hf.comp hf') rfl)
    (fun H' _ f' hf' => h2 p H' (hH.of_injective f' hf') (f.comp f') (hf.comp hf'))

/-- **`H¹` vanishes if it does on the subquotients of prime order.** Let `A` be a representation
of a finite group `G`. Suppose that for every prime `p`, every `p`-subgroup `H` of `G` (given as
an injective homomorphism `f : H →* G`) and every normal subgroup `N` of prime index in `H`,
`H¹(H ⧸ N, A^N) = 0`. Then `H¹(G, A) = 0`. -/
theorem isZero_groupCohomology_one_of_prime_index [Finite G] (A : Rep k G)
    (h1 : ∀ (p : ℕ) [Fact p.Prime] (H : Type u) [Group H], IsPGroup p H → ∀ (f : H →* G),
      Function.Injective f → ∀ (N : Subgroup H) [N.Normal], N.index.Prime →
        IsZero (groupCohomology ((res f A).quotientToInvariants N) 1)) :
    IsZero (groupCohomology A 1) := by
  refine isZero_of_isZero_sylow A 0 fun p _ _ => ?_
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  exact ⟨P, isZero_groupCohomology_one_res_of_isPGroup A h1 p _ P P.isPGroup'
    (P : Subgroup G).subtype Subtype.val_injective rfl⟩

/-- **The order of `H²` divides that of the group if it does on the subquotients of prime
order.** Let `A` be a representation of a finite group `G`. Suppose that for every prime `p`, every
`p`-subgroup `H` of `G` (given as an injective homomorphism `f : H →* G`) and every normal subgroup
`N` of prime index in `H`, `H¹(H ⧸ N, A^N) = 0` and the order of `H²(H ⧸ N, A^N)` divides `[H : N]`.
Then the order of `H²(G, A)` divides `#G`; in particular `H²(G, A)` is finite. -/
theorem natCard_groupCohomology_two_dvd_natCard_of_prime_index [Finite G] (A : Rep k G)
    (h1 : ∀ (p : ℕ) [Fact p.Prime] (H : Type u) [Group H], IsPGroup p H → ∀ (f : H →* G),
      Function.Injective f → ∀ (N : Subgroup H) [N.Normal], N.index.Prime →
        IsZero (groupCohomology ((res f A).quotientToInvariants N) 1))
    (h2 : ∀ (p : ℕ) [Fact p.Prime] (H : Type u) [Group H], IsPGroup p H → ∀ (f : H →* G),
      Function.Injective f → ∀ (N : Subgroup H) [N.Normal], N.index.Prime →
        Nat.card (groupCohomology ((res f A).quotientToInvariants N) 2) ∣ N.index) :
    Nat.card (groupCohomology A 2) ∣ Nat.card G := by
  classical
  -- one Sylow subgroup for each prime factor of `#G`
  have hprime (p : (Nat.card G).primeFactors) : Fact (p : ℕ).Prime :=
    ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let P (p : (Nat.card G).primeFactors) : Sylow p G := Classical.arbitrary _
  -- the restrictions to these Sylow subgroups, which are jointly injective
  let Φ : groupCohomology A 2 →+
      ∀ p, groupCohomology (res (P p : Subgroup G).subtype A) 2 :=
    AddMonoidHom.pi fun p => (map (P p : Subgroup G).subtype (𝟙 _) 2).hom.toAddMonoidHom
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun x hx => eq_zero_of_map_sylow_eq_zero A 1 ?_
    intro p _ hp
    exact ⟨P ⟨p, Nat.mem_primeFactors.2 ⟨Fact.out, hp, Nat.card_pos.ne'⟩⟩, congrFun hx _⟩
  have hP (p : (Nat.card G).primeFactors) :
      Nat.card (groupCohomology (res (P p : Subgroup G).subtype A) 2) ∣ Nat.card (P p) := by
    exact natCard_groupCohomology_two_res_dvd_of_isPGroup A h1 h2 p _ (P p).isPGroup'
      (P p : Subgroup G).subtype Subtype.val_injective
  calc Nat.card (groupCohomology A 2)
      ∣ Nat.card (∀ p, groupCohomology (res (P p : Subgroup G).subtype A) 2) :=
      AddSubgroup.card_dvd_of_injective Φ hΦ
    _ = ∏ p, Nat.card (groupCohomology (res (P p : Subgroup G).subtype A) 2) := Nat.card_pi
    _ ∣ ∏ p, Nat.card (P p) := Finset.prod_dvd_prod_of_dvd _ _ fun p _ => hP p
    _ = Nat.card G := by
      simp_rw [Sylow.card_eq_multiplicity]
      rw [Finset.prod_coe_sort (Nat.card G).primeFactors fun p => p ^ (Nat.card G).factorization p,
        ← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'

end TauCeti.groupCohomology
