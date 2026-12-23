import SectionConjecture.LogBound.Division.Doubling
import SectionConjecture.LogBound.Division.Presentation

/-!
# The same duplication formulas at every level

For Lemma 12.2 the affine presentation and the duplication formulas
are fixed before the cutoff, the approximation index and the choice
of division point. The denominator of the iterated formula is
allowed precisely when every intermediate point before the final
one belongs to the fixed principal open.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Division

open AV Vertical Formula Clearing

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {σ : Type} {n : ℕ} {V : Family G n}

/-- Data fixed before any division. -/
structure Tower (s : V.Normalized O) (u : σ → O.R) where
  chart : Presentation k u
  law : Formula k σ n
  computes : Computes s u 2 law
  forms : Forms law.list

namespace Tower

variable {s : V.Normalized O} {u : σ → O.R}

/-- A normed extension is used to choose the principal open at
the origin. The formulas themselves are over k. -/
theorem exists_for (L : Type) [NormedField L] [Algebra k L] [Finite σ]
    (s : V.Normalized O) (hu : Algebra.adjoin k (Set.range u) = ⊤) : Nonempty (Tower s u) := by
  obtain ⟨B⟩ := Presentation.exists_for hu
  obtain ⟨T, ht⟩ := Formula.exists_for L s u hu 2
  obtain ⟨H⟩ := Clearing.forms T.list
  exact ⟨⟨B, T, ht, H⟩⟩

variable (b : Tower s u) {L : Type} [Field L] [Algebra k L]

/-- The formula after r doubling steps. -/
def level (r : ℕ) := iterate b.forms r

theorem works (r : ℕ) : Computes s u (2 ^ r) (b.level r) :=
  computes_iterate b.forms b.computes r

/-- Membership in the one fixed open under all the intermediate
multiples. Only the group point is involved. -/
def Allowed (r : ℕ) (q : O.R →ₐ[k] L) : Prop :=
  ∀ j < r, ∃ p : O.R →ₐ[k] L, 2 ^ j • O.toChart.point q = O.toChart.point p ∧
    IsUnit (aeval (p ∘ u) b.law.den)

/-- Test the iterated denominator on the fixed open without changing
either the chart or the formulas as the exponent increases. -/
theorem unit_iff (r : ℕ) (q : O.R →ₐ[k] L) :
    IsUnit (aeval (q ∘ u) (b.level r).den) ↔ b.Allowed r q := by
  induction r with
  | zero =>
    constructor
    · intro _ j hj
      exact (Nat.not_lt_zero j hj).elim
    · intro _
      change IsUnit (aeval (q ∘ u) (1 : MvPolynomial σ k))
      rw [map_one]
      exact isUnit_one
  | succ r ih =>
    let z := q ∘ u
    let F := b.level r
    have he : b.level (r + 1) = double b.forms F := by rw [level, iterate]; rfl
    rw [he]
    constructor
    · intro h
      have hb : IsUnit (aeval z F.den) := by
        change IsUnit (aeval z (F.den * next b.forms F none)) at h
        rw [map_mul] at h
        exact isUnit_of_mul_isUnit_left h
      obtain ⟨p, _, hp, _, ht, _⟩ := (b.works r).apply q hb
      rw [den_eval b.forms F (q ∘ u) (p ∘ u) ht] at h
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact ih.mp hb j hj
      · exact ⟨p, hp, isUnit_of_mul_isUnit_right h⟩
    · intro h
      have hb := ih.mpr (fun j hj => h j (Nat.lt_succ_of_lt hj))
      obtain ⟨p, _, hp, _, ht, _⟩ := (b.works r).apply q hb
      obtain ⟨p', hp', hu⟩ := h r (Nat.lt_succ_self r)
      have he' : p = p' := O.toChart.point_injective (hp.symm.trans hp')
      subst p'
      rw [den_eval b.forms F (q ∘ u) (p ∘ u) ht]
      exact (hb.pow _).mul hu

/-- Nonvanishing can be checked at a single extension of the
coefficient field. Chart membership at intermediate powers therefore
needs to be exhibited at only one place. -/
theorem extension {M : Type} [Field M] [Algebra k M] (e : L →ₐ[k] M)
    (r : ℕ) (q : O.R →ₐ[k] L) : b.Allowed r (e.comp q) ↔ b.Allowed r q := by
  rw [← b.unit_iff, ← b.unit_iff]
  have he : aeval (e.comp q ∘ u) (b.level r).den = e (aeval (q ∘ u) (b.level r).den) := by
    rw [comp_aeval_apply]
    rfl
  rw [he, isUnit_iff_ne_zero, isUnit_iff_ne_zero, ne_eq, map_eq_zero_iff e e.injective]

end Tower

end
end SectionConjecture.LogBound.Division
