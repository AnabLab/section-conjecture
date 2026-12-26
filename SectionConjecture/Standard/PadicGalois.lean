import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import SectionConjecture.Standard.HenselianGalois
import SectionConjecture.Standard.PadicGaloisResidueChar
import SectionConjecture.Standard.PadicGaloisValueGroup
import SectionConjecture.Standard.PadicallyClosed
import SectionConjecture.Standard.PadicallyClosedCriterion
import SectionConjecture.Standard.KummerFinite
import SectionConjecture.Standard.PopLemma
import SectionConjecture.Standard.PadicSylow

/-!
# Absolute Galois characterization of p-adically closed fields
-/

namespace SectionConjecture.Standard

open FirstOrder
open scoped FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- **Standard result.** Let `k` be a finite extension of `ℚ_p` and `q ≠ p` a prime. Then `G_k`
has a Sylow pro-`q` subgroup `P ≅ ℤ_q ⋊ ℤ_q`: it is torsion-free, not abelian, and its tame
inertia part `A ≅ ℤ_q` is a nontrivial closed normal abelian subgroup. L. Gitin, J. Koenigsmann
and B. Stock, arXiv:2602.08095v2, Prop. 2.29 and Rem. 2.30, p. 16, for `k = ℚ_p`; the proof
there, by Fact 2.22 (ii) and Thm. 2.27, applies to every finite `k`, the generator of the right
factor acting on `A` by the `q`-part of `#(residue field)`, which is not a root of unity.
`G_k` is torsion-free because `k` is not formally real (Artin–Schreier, ibid. Thm. 1.1).
The Sylow conditions are those of `TauCeti.IsProPSylow`, spelled out as in
`exists_henselian_of_sylow`.

Searched Mathlib, openai/math and the other pinned dependencies (TauCeti included) for Sylow
subgroups and tame quotients of local Galois groups. -/
theorem exists_sylow_of_padic (p : ℕ) [Fact p.Prime] (k N : Type) [Field k] [Field N]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N]
    [Algebra.IsAlgebraic k N] (q : ℕ) [Fact q.Prime] (hqp : q ≠ p) :
    ∃ P A : Subgroup Gal(N/k), IsClosed (P : Set Gal(N/k)) ∧ TauCeti.IsProP q P ∧
      (∀ U : OpenNormalSubgroup Gal(N/k), ¬ q ∣ (P ⊔ U.toSubgroup).index) ∧
      (∀ g ∈ P, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) ∧ (∃ a ∈ P, ∃ b ∈ P, a * b ≠ b * a) ∧
      A ≤ P ∧ IsClosed (A : Set Gal(N/k)) ∧ (∀ g ∈ P, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A ≠ ⊥ := by
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  have := TauCeti.finiteExtension_valuativeExtension ℚ_[p] k
  have : IsAlgClosure k N := ⟨inferInstance, inferInstance⟩
  let φ : N ≃ₐ[k] AlgebraicClosure k := IsAlgClosure.equiv k N (AlgebraicClosure k)
  let e : Gal(N/k) ≃ₜ* Field.absoluteGaloisGroup k :=
    { toMulEquiv := AlgEquiv.autCongr φ
      continuous_toFun := continuous_algEquiv_autCongr φ
      continuous_invFun := continuous_algEquiv_autCongr φ.symm }
  exact exists_sylow_of_continuousMulEquiv e q (exists_sylow_absoluteGaloisGroup k q
    (by rwa [ringChar_residueField_of_padic p k]))

/-- A field `E` whose absolute Galois group is that of a finite extension `k` of `ℚ_p` carries a
henselian valuation of residue characteristic `p`. Here the input is, for each prime `q ≠ p`, a
henselian valuation `v_q` of residue characteristic `≠ q` with value group not `q`-divisible,
which `exists_henselian_of_sylow` and `exists_sylow_of_padic` provide (Step 1.1).
L. Gitin, J. Koenigsmann and B. Stock, arXiv:2602.08095v2, §5, Steps 1.1–1.5, pp. 75–79,
for `k = ℚ_p`: the canonical henselian valuation is finer than every `v_q`, and the roots of
unity and cyclotomic extensions of `E` (Lem. 3.4, Lem. 3.6) exclude residue characteristic `q`
and `0`. For finite `k` this is part of J. Koenigsmann, *From p-rigid elements to valuations
(with a Galois-characterization of p-adic fields)*, J. reine angew. Math. 465 (1995), 165–182,
proof of Thm. 4.1, and of F. Pop, J. reine angew. Math. 392 (1988), 145–175, (1.4).

The proof (`PadicGaloisResidueChar.lean`) is more direct: already `v_q`, for any one `q ≠ p`, has
residue characteristic `p`. Otherwise adjoining a `q`-th root of an element whose value is not
divisible by `q` would not change the number of `p`-th power classes. -/
theorem exists_henselian_residueChar_of_galois_equiv
    (p : ℕ) [Fact p.Prime] (k N : Type) [Field k] [Field N] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N] [Algebra.IsAlgebraic k N]
    (E M : Type) [Field E] [CharZero E] [Field M] [Algebra E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e) (he' : Continuous e.symm)
    (hE : ∀ q : ℕ, q.Prime → q ≠ p → ∃ V : ValuationSubring E, HenselianLocalRing V ∧
      (q : IsLocalRing.ResidueField V) ≠ 0 ∧
      ∃ x : E, x ≠ 0 ∧ ∀ y : E, V.valuation x ≠ V.valuation y ^ q) :
    ∃ V : ValuationSubring E, HenselianLocalRing V ∧ V.valuation (p : E) < 1 := by
  obtain ⟨q, hpq, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hqp : q ≠ p := by omega
  obtain ⟨V, hV, -, x, hx0, hx⟩ := hE q hq hqp
  exact ⟨V, hV, valuation_natCast_lt_one_of_galois_equiv e he he' V hq hqp hx0 hx⟩

/-- **Standard result.** If the absolute Galois group of `E` is that of a finite extension `k`
of `ℚ_p`, and `V` is a henselian valuation of `E` with `|p| < 1`, then some value `γ` with
`|p| ≤ γ < 1` is not a `p`-th power in the value group of `V`.

This is the part of the Galois characterization of p-adically closed fields that is not
elementary. L. Gitin, J. Koenigsmann and B. Stock, arXiv:2602.08095v2, §5, Step 2.1, p. 79, for
`k = ℚ_p`: in the standard decomposition `E → Ev₀ → Ev_p → Ev` of `V` at `p` (Thm. 2.46,
Rem. 2.47, pp. 23–24) the rank-one valuation `v̄_p` of `Ev₀` has value group `Λ = Γ₀ / Γ_p` not
`p`-divisible. Otherwise the Transfer Lemma (Cor. 4.10, p. 61, by tilting) would make `G_{Ev₀}`,
a quotient of `G_E`, the absolute Galois group of a field of characteristic `p`; since `v₀E` is
`p`-divisible, Lem. 3.25 and Lem. 3.27 exclude this. A coset of `pΛ` other than `pΛ` meets
`(0, v̄_p(p)]`: if `Λ` is dense since `pΛ` is dense too, and if `Λ = ℤ τ` at `τ` or at `v̄_p(p)`.
A lift to `Γ₀` of an element of that coset is not in `p Γ_V`, and lies in `(0, v(p)]` when chosen
suitably (multiplicatively: `|p| ≤ γ < 1`). For finite `k` the conclusion follows from the
Galois characterization of J. Koenigsmann, *From p-rigid elements to valuations (with a
Galois-characterization of p-adic fields)*, J. reine angew. Math. 465 (1995), 165–182, Thm. 4.1,
and F. Pop, *Galoissche Kennzeichnung p-adisch abgeschlossener Körper*, J. reine angew. Math. 392
(1988), 145–175: `E` is p-adically closed, with p-valuation `O`. Two henselian valuations are
comparable when one has a residue field that is not separably closed (A. J. Engler and
A. Prestel, *Valued fields*, Springer, 2005, Thm. 4.4.2), so `V ⊆ O`, and then `V = O` since the
finite residue field of `O` has only the trivial valuation, or `V ⊇ O`, and then `V = O` since
`|p| < 1` and `v_O(p)` is a multiple of the least positive value. So the value `|π|` of a
uniformizer of `O` is as claimed: `|p| ≤ |π| < 1`, and `|π| = β ^ p` with `β < 1` would give
`β ≤ |π|`, so `|π| ≤ |π| ^ p < |π|`. This holds for every `p`, `p = 2` included, and every rank.

The rest of the proof of `exists_isPValuation_of_galois_equiv` is proved here: `Eˣ / Eˣᵖ` is
finite (`finiteIndex_range_pow_of_galois_equiv'`, from Kummer theory) and Pop's Lemma
(`exists_isPValuation_of_finiteIndex`) then gives the p-valuation. No proof of the
characterization, of the Transfer Lemma or of tilting was found in Mathlib, openai/math or the
other pinned dependencies (searched for perfectoid fields, tilting, Fontaine–Wintenberger,
p-adically closed fields and the standard decomposition; AINTLIB's `AdicSpaces` project has the
tilt of a perfectoid ring, with `sorry`s and without the Galois equivalence).

This needs further decomposition. -/
theorem exists_valuation_not_pow_of_galois_equiv
    (p : ℕ) [Fact p.Prime] (k N : Type) [Field k] [Field N] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N] [Algebra.IsAlgebraic k N]
    (E M : Type) [Field E] [CharZero E] [Field M] [Algebra E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e) (he' : Continuous e.symm)
    (V : ValuationSubring E) [HenselianLocalRing V] (hp : V.valuation (p : E) < 1) :
    ∃ x : E, V.valuation (p : E) ≤ V.valuation x ∧ V.valuation x < 1 ∧
      ∀ y : E, V.valuation x ≠ V.valuation y ^ p := by
  sorry

/-- If the absolute Galois group of `E` is that of a finite extension `k` of `ℚ_p`, a henselian
valuation of `E` of residue characteristic `p` is a p-valuation: `V / pV` is finite.
L. Gitin, J. Koenigsmann and B. Stock, arXiv:2602.08095v2, §5, Steps 2.1–2.2 and the start of
Step 3, pp. 79–80, for `k = ℚ_p`: in the standard decomposition at `p` (Thm. 2.46) the rank-one
part is not `p`-divisible by the Transfer Lemma (Cor. 4.10), hence discrete with finite residue
field by Pop's Lemma (Lem. 3.20), and the valuation it induces on that finite field is trivial.
For finite `k` this is part of J. Koenigsmann, J. reine angew. Math. 465 (1995), proof of
Thm. 4.1. Here `Eˣ / Eˣᵖ` is finite by Kummer theory, some value in `[|p|, 1)` is not a `p`-th
power (`exists_valuation_not_pow_of_galois_equiv`), and Pop's Lemma in the form
`exists_isPValuation_of_finiteIndex` concludes. -/
theorem exists_isPValuation_of_galois_equiv
    (p : ℕ) [Fact p.Prime] (k N : Type) [Field k] [Field N] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N] [Algebra.IsAlgebraic k N]
    (E M : Type) [Field E] [CharZero E] [Field M] [Algebra E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e) (he' : Continuous e.symm)
    (V : ValuationSubring E) [HenselianLocalRing V] (hp : V.valuation (p : E) < 1) :
    ∃ d : ℕ, IsPValuation p d V := by
  have := finiteIndex_range_pow_of_galois_equiv' (p := p) e he he'
  exact exists_isPValuation_of_finiteIndex V
    (exists_valuation_not_pow_of_galois_equiv p k N E M e he he' V hp)

/-- If the absolute Galois group of `E` is that of a finite extension `k` of `ℚ_p`, a henselian
p-valuation of `E` has a `ℤ`-group as value group. L. Gitin, J. Koenigsmann and B. Stock,
arXiv:2602.08095v2, §5, Step 3.2, p. 80, with Fact 5.2, p. 74, for `k = ℚ_p`: the convex
subgroup generated by `v(p)` is `≅ ℤ`, and the quotient by it is `q`-divisible for `q ≠ p` by
Step 1.1 (`(vE : q vE) = q`, from `G_k` alone) and `p`-divisible by Step 2.1. For finite `k`
this is part of J. Koenigsmann, J. reine angew. Math. 465 (1995), proof of Thm. 4.1.

The proof (`PadicGaloisValueGroup.lean`) counts `ℓ`-th power classes for `E` and `k` instead: by
Kummer theory the counts agree over corresponding finite extensions. -/
theorem isPresburgerGroup_of_galois_equiv
    (p : ℕ) [Fact p.Prime] (k N : Type) [Field k] [Field N] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N] [Algebra.IsAlgebraic k N]
    (E M : Type) [Field E] [CharZero E] [Field M] [Algebra E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e) (he' : Continuous e.symm)
    (V : ValuationSubring E) [HenselianLocalRing V] {d : ℕ} (hV : IsPValuation p d V) :
    IsPresburgerGroup V.ValueGroupˣ := by
  exact isPresburgerGroup_of_absoluteGaloisGroup_equiv e he he' hV

/-- **Standard result.** The Galois characterization of p-adically closed fields: a field whose
absolute Galois group is topologically isomorphic to that of a finite extension of `ℚ_p` is
p-adically closed. J. Koenigsmann, *From p-rigid elements to valuations (with a
Galois-characterization of p-adic fields)*, J. reine angew. Math. 465 (1995), 165–182,
Thm. 4.1 (`G_K` isomorphic to an open subgroup of `G_{ℚ_p}`); I. Efrat, *A Galois-theoretic
characterization of p-adically closed fields*, Israel J. Math. 91 (1995), 273–284, Thm. A for
`p ≠ 2`. This is J. Koenigsmann, arXiv:math/0305226v1, Fact 2.1 (4) ⇒ (1), p. 8.

Searched Mathlib, openai/math and the other pinned dependencies for Koenigsmann, Efrat, Pop and
the Galois characterization of p-adically closed fields. This needs further decomposition. -/
theorem exists_isPadicallyClosed_of_galois_equiv
    (p : ℕ) [Fact p.Prime] (k N : Type) [Field k] [Field N] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N] [Algebra.IsAlgebraic k N]
    (E M : Type) [Field E] [CharZero E] [Field M] [Algebra E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e) (he' : Continuous e.symm) :
    ∃ (d : ℕ) (V : ValuationSubring E), IsPadicallyClosed p d V := by
  have hE (q : ℕ) (hq : q.Prime) (hqp : q ≠ p) : ∃ V : ValuationSubring E,
      HenselianLocalRing V ∧ (q : IsLocalRing.ResidueField V) ≠ 0 ∧
        ∃ x : E, x ≠ 0 ∧ ∀ y : E, V.valuation x ≠ V.valuation y ^ q := by
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨P, A, hPc, hPq, hPi, hPt, ⟨a, ha, b, hb, hab⟩, hAP, hAc, hAn, hAa, hA⟩ :=
      exists_sylow_of_padic p k N q hqp
    let f : Gal(N/k) →* Gal(M/E) := e.symm.toMonoidHom
    have hf : Function.Injective f := e.symm.injective
    have hcoe (H : Subgroup Gal(N/k)) : (H.map f : Set Gal(M/E)) = e ⁻¹' H := by
      ext x
      exact Subgroup.mem_map_equiv (f := e.symm)
    refine exists_henselian_of_sylow q E M (P.map f) (A.map f) ?_ ?_ ?_ ?_ ?_
      (Subgroup.map_mono hAP) ?_ ?_ ?_ ?_
    · rw [hcoe]
      exact hPc.preimage he
    · exact hPq.of_surjective (f.subgroupMap P)
        (continuous_induced_rng.mpr (he'.comp continuous_subtype_val))
        (f.subgroupMap_surjective P)
    · intro U hU
      let U₀ := OpenNormalSubgroup.comap U f he'
      have hmap : (P ⊔ U₀.toSubgroup).map f = P.map f ⊔ U.toSubgroup := by
        rw [Subgroup.map_sup]
        congr 1
        exact Subgroup.map_comap_eq_self_of_surjective e.symm.surjective _
      apply hPi U₀
      have h : ((P ⊔ U₀.toSubgroup).map f).index = (P ⊔ U₀.toSubgroup).index :=
        Subgroup.index_map_equiv (H := P ⊔ U₀.toSubgroup) e.symm
      rw [← h, hmap]
      exact hU
    · rintro _ ⟨g, hg, rfl⟩ n hn hgn
      rw [← map_pow] at hgn
      rw [hPt g hg n hn (hf (hgn.trans (map_one f).symm)), map_one]
    · refine ⟨fun φ ↦ hab (hf ?_)⟩
      let a' : P.map f := ⟨f a, a, ha, rfl⟩
      let b' : P.map f := ⟨f b, b, hb, rfl⟩
      have h : a' * b' = b' * a' := φ.injective (by rw [map_mul, map_mul, mul_comm])
      simpa [a', b'] using congrArg Subtype.val h
    · rw [hcoe]
      exact hAc.preimage he
    · rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
      exact ⟨g * x * g⁻¹, hAn g hg x hx, by simp⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul, hAa x hx y hy]
    · exact (Subgroup.map_eq_bot_iff_of_injective A hf).not.mpr hA
  obtain ⟨V, hV, hp⟩ := exists_henselian_residueChar_of_galois_equiv p k N E M e he he' hE
  obtain ⟨d, hd⟩ := exists_isPValuation_of_galois_equiv p k N E M e he he' V hp
  exact ⟨d, V, (isPadicallyClosed_iff p hd).mpr
    ⟨hV, isPresburgerGroup_of_galois_equiv p k N E M e he he' V hd⟩⟩

/-- **Standard result.** J. Koenigsmann, *On the ‘section conjecture’ in anabelian
geometry*, arXiv:math/0305226v1, Fact 2.1 (4) ⇒ (3), p. 8. If the absolute
Galois group of a characteristic-zero field is topologically isomorphic to that of
a finite extension of ℚₚ, its ring theory is the theory of some finite extension
of ℚₚ. The two finite extensions need not be identified by this step.

Searched Mathlib, openai/math and the other pinned dependencies for Koenigsmann,
the Galois characterization of p-adically closed fields and p-adic closures.
This needs further decomposition. -/
theorem exists_padic_model_of_galois_equiv
    (p : ℕ) [Fact p.Prime] (k N : Type) [Field k] [Field N] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N] [Algebra.IsAlgebraic k N]
    (E M : Type) [Field E] [CharZero E] [Field M] [Algebra E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e) (he' : Continuous e.symm) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ_[p] L),
      FiniteDimensional ℚ_[p] L ∧ (E ≅[Language.ring] L) := by
  obtain ⟨d, V, hV⟩ := exists_isPadicallyClosed_of_galois_equiv p k N E M e he he'
  obtain ⟨L, _, _, hL, -, hEL⟩ := exists_padic_model_of_isPadicallyClosed p hV
  exact ⟨L, _, _, hL, hEL⟩

end SectionConjecture.Standard
