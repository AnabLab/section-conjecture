import SectionConjecture.LogBound.Complexity.Rate
import SectionConjecture.LogBound.Division.Numerators

/-!
# Bounds for the substitution (12.6)

The group denominators see no Lie variables. The extra vertical
correction is a function of the group variables alone. Thus every
entry of the substitution has Lie degree at most one regardless
of the number of doublings.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Complexity

open Division Division.Formula

noncomputable section

variable {k σ ρ : Type} [Field k] {n : ℕ} {T : Formula k σ n}
  {H : Clearing.Forms T.list}

/-- Weight one on both kinds of logarithm slots, zero elsewhere. -/
def lie : Slots σ ρ n → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem lie_le (j : Slots σ ρ n) : lie j ≤ 1 := by cases j <;> simp [lie]

/-- A group expression placed in the larger ring is still
independent of the logarithm variables. -/
theorem Built.group {S : Set k} {p : MvPolynomial σ k} {a : ℕ} (hp : Built S 0 p a 0) :
    Built S (lie : Slots σ ρ n → ℕ) (rename Sum.inl p) a 0 :=
  hp.rename_le _ (fun _ => le_rfl)

/-- Size and weight of one scaled affine coordinate. -/
theorem Built.linear {S : Set k} {w : σ → ℕ} {a D : ℕ} {p : MvPolynomial σ k}
    (h : Built S w p a 0) (h1 : 1 ∈ S) (hn : (-1 : k) ∈ S)
    (hd : 0 < D) (hd' : D ≤ a) (i : σ) (hi : w i = 1) :
    Built S w (p * (1 + (D : MvPolynomial σ k) * (X i - 1))) (5 * a) 1 := by
  have hx : Built S w (X i) 1 1 := hi ▸ (Built.var i : Built S w (X i) 1 (w i))
  have hv := (Built.natural h1 D hd).mul (hx.sub_one hn)
  have he : a + (1 + (D + (1 + 1))) ≤ 5 * a := by omega
  exact (h.mul ((Built.one h1).add hv)).increase he (by decide)

namespace Rate

variable {b : Rate H} {F : Formula k σ n} {a D : ℕ}

/-- Bound the shifted linear expression b(1+D(X−1)). -/
theorem Bounds.scaled (hf : b.Bounds F a) (hd : 0 < D) (hd' : D ≤ a)
    (j : ρ ⊕ Fin n) : Built b.constants lie (F.scaled D j) (5 * a) 1 := by
  rw [Formula.scaled]
  exact hf.den.group.linear b.one b.neg hd hd' (.inr j) rfl

/-- One uniform size and one uniform degree in the Lie variables
for the entire substitution, including the denominator. -/
theorem Bounds.pack (hf : b.Bounds F a) (hd : 0 < D) (hd' : D ≤ a)
    (j : Option (Slots σ ρ n)) :
    Built b.constants lie (Clearing.pack (F.bottom ρ) (F.top D) j) (6 * a) 1 := by
  have ha := hf.den.pos
  rcases j with _ | (i | i | i)
  · exact hf.den.group.increase (by omega) (by decide)
  · exact (hf.point i).group.increase (by omega) (by decide)
  · exact (hf.scaled hd hd' (.inl i)).increase (by omega) le_rfl
  · exact ((hf.scaled hd hd' (.inr i)).add (hf.shift i).group).increase (by omega) le_rfl

/-- Apply this to the fixed tower. The exponent depends only on
the fixed duplication formulas. -/
theorem substitution (b : Rate H) (r : ℕ) (j : Option (Slots σ ρ n)) :
    let F := iterate H r
    Built b.constants lie (Clearing.pack (F.bottom ρ) (F.top (2 ^ r)) j)
      (6 * (2 ^ r) ^ b.exponent) 1 :=
  (b.iterated r).pack (by positivity) (b.denominator_bound r) j

end Rate

end
end SectionConjecture.LogBound.Complexity
