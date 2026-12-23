import SectionConjecture.LogBound.Division.Clearing
import SectionConjecture.LogBound.Division.Law

/-!
# Repeated doubling on the fixed chart

In Lemma 12.2, multiply by 2 after multiplying by D. The vertical
correction for 2D is the sum of the new correction and twice the
old one. Retain the previous denominator as a factor, so that
invertibility at the end implies invertibility at every step.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Division

open AV Vertical Vertical.Family Clearing

noncomputable section

namespace Formula

variable {k : Type} [Field k] {σ : Type} {n D : ℕ}

/-- Index the denominator, group entries and section discrepancy. -/
abbrev Index (σ : Type) (n : ℕ) := Option (σ ⊕ Fin n)

/-- All fixed polynomials in one list. -/
def list (T : Formula k σ n) : Index σ n → MvPolynomial σ k :=
  pack T.den (Sum.elim T.point T.shift)

variable {T : Formula k σ n} (H : Forms T.list) (F : Formula k σ n)

/-- Substitute the current denominator and numerators into a
fixed homogenized polynomial. -/
def next (j : Index σ n) : MvPolynomial σ k :=
  aeval (pack F.den F.point) (H.num j)

/-- The update depends only on the fixed doubling law. -/
def double : Formula k σ n where
  den := F.den * next H F none
  point j := F.den * next H F (some (.inl j))
  shift i := F.den * next H F (some (.inr i)) + 2 * F.shift i * next H F none

/-- Evaluation of the homogeneous substitution. -/
theorem next_eval {A : Type} [CommRing A] [Algebra k A] (z p : σ → A)
    (hp : ∀ j, aeval z (F.point j) = aeval z F.den * p j) (j : Index σ n) :
    aeval z (next H F j) = aeval z F.den ^ H.power * aeval p (T.list j) := by
  have he : aeval z ∘ pack F.den F.point =
      pack (aeval z F.den) (fun i => aeval z F.den * p i) := by
    funext i
    cases i with
    | none => rfl
    | some i => exact hp i
  rw [next, comp_aeval_apply]
  exact (congrArg (fun w => aeval w (H.num j)) he).trans (H.spec j _ _)

variable {G : AbVar k} {O : OriginChart G} {V : Family G n} {s : V.Normalized O}
  {u : σ → O.R}

/-- The next denominator factors into a power of the old one and
the duplication denominator at the intermediate point. -/
theorem den_eval {A : Type} [CommRing A] [Algebra k A] (z p : σ → A)
    (hp : ∀ j, aeval z (F.point j) = aeval z F.den * p j) :
    aeval z (double H F).den = aeval z F.den ^ (H.power + 1) * aeval p T.den := by
  change aeval z (F.den * _) = _
  rw [map_mul, next_eval H F z p hp, pow_succ', mul_assoc]
  rfl

/-- Correctness over arbitrary algebras, including the sign of the
affine part of (12.6). -/
theorem computes_double (ht : Computes s u 2 T) (hf : Computes s u D F) :
    Computes s u (2 * D) (double H F) where
  zero := by
    rw [den_eval H F _ (O.origin ∘ u) (at_zero hf).1]
    exact mul_ne_zero (pow_ne_zero _ hf.zero) ht.zero
  apply := by
    intro A _ _ q z B hB
    have hb : IsUnit (aeval z F.den) := by
      change IsUnit (aeval z (F.den * next H F none)) at hB
      rw [map_mul] at hB
      exact isUnit_of_mul_isUnit_left hB
    obtain ⟨p, w, hp, hw, hq, hv⟩ := hf.apply q hb
    have he : B = aeval z F.den ^ (H.power + 1) * aeval (p ∘ u) T.den :=
      den_eval H F z (p ∘ u) hq
    have hb' : IsUnit (aeval (p ∘ u) T.den) :=
      isUnit_of_mul_isUnit_right (he ▸ hB)
    obtain ⟨r, a, hr, ha, hl, hm⟩ := ht.apply p hb'
    refine ⟨r, a + 2 • w, ?_, ?_, ?_, ?_⟩
    · rw [mul_smul, hp, hr]
    · rw [map_add, map_nsmul, ha, hw, smul_sub, mul_smul]
      abel
    · intro j
      change aeval z (F.den * next H F (some (.inl j))) = _
      rw [map_mul, next_eval H F z (p ∘ u) hq, he]
      change _ * (_ * aeval (p ∘ u) (T.point j)) = _
      rw [hl, pow_succ']
      ring
    · intro j
      change aeval z (F.den * next H F (some (.inr j)) +
        2 * F.shift j * next H F none) = _
      rw [map_add, map_mul, map_mul, map_mul, map_ofNat, next_eval H F z (p ∘ u) hq,
        next_eval H F z (p ∘ u) hq, he, Pi.add_apply, Pi.smul_apply, two_smul]
      change _ * (_ * aeval (p ∘ u) (T.shift j)) +
        2 * aeval (q ∘ u) (F.shift j) * (_ * aeval (p ∘ u) T.den) = _
      rw [hm, hv, pow_succ']
      unfold z
      ring

/-- The actual sequence computed by log₂(D) applications of a
single formula. -/
def iterate (H : Forms T.list) : ℕ → Formula k σ n
  | 0 => identity k σ n
  | j + 1 => double H (iterate H j)

theorem computes_iterate (ht : Computes s u 2 T) (j : ℕ) :
    Computes s u (2 ^ j) (iterate H j) := by
  induction j with
  | zero => exact computes_identity s u
  | succ j ih =>
    rw [pow_succ', iterate]
    exact computes_double H _ ht ih

end Formula

end
end SectionConjecture.LogBound.Division
