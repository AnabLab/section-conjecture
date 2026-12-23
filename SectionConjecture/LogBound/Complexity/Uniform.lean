import SectionConjecture.LogBound.Complexity.Lie
import SectionConjecture.LogBound.Division.Ranks

/-!
# One exponent for the list of Lemma 12.2

The exponent in D is fixed by the group chart and the duplication
formulas. The affine equations and the homogenized target equations
affect only the finite set of constants and the multiplicative
factor. Monomial multiples through order R−1 cost at most R more
leaves and introduce no new constants.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Complexity

open AV Vertical Division Division.Formula

noncomputable section

variable {k σ ρ : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {n h : ℕ} {V : Family G n} {s : V.Normalized O} {u : σ → O.R}
  {b : Tower s u} {E : Equations.Relations.System k (Slots σ ρ n) h}

/-- Only this fixed finite system affects the implied constant.
In particular it precedes the choice of jet cutoff. -/
structure Bound (a : Rate b.forms) (H : Clearing.Forms E.poly) where
  constants : Set k
  finite : constants.Finite
  one : 1 ∈ constants
  size : ℕ
  pos : 1 ≤ size
  core : ∀ r j, Built constants lie ((b.level r).equations H b.chart (2 ^ r) j)
    (size * (2 ^ r) ^ a.exponent) size

namespace Bound

variable (a : Rate b.forms) (H : Clearing.Forms E.poly)

/-- Assemble the bound with the indicated sets of constants.
This also lets one prescribe their field of definition. -/
def assemble {S T : Set k} (hs : S.Finite) (hu : T.Finite) {A B : ℕ} (ha : 1 ≤ A)
    (ht : ∀ i, Built S lie (b.chart.chart ρ n i) A A)
    (hv : ∀ i, Built T (fun _ => 1) (H.num i) B B) : Bound a H := by
  let U := a.constants ∪ S ∪ T
  have hU : U.Finite := (a.finite.union hs).union hu
  have hc : a.constants ⊆ U := fun _ h => .inl (.inl h)
  have hl : S ⊆ U := fun _ h => .inl (.inr h)
  have hr : T ⊆ U := fun _ h => .inr h
  refine ⟨U, hU, hc a.one, A + B * 6, ha.trans (Nat.le_add_right _ _), ?_⟩
  intro r j
  let v := (2 ^ r) ^ a.exponent
  have hp : 1 ≤ v := by unfold v; exact Nat.one_le_pow _ _ (by positivity)
  cases j with
  | inl i =>
    have he := (ht i).enlarge hl
    have hm : A ≤ (A + B * 6) * v :=
      (Nat.le_add_right A _).trans (Nat.le_mul_of_pos_right _ hp)
    exact he.increase hm (Nat.le_add_right _ _)
  | inr i =>
    have he := (hv i).enlarge hr
    let F := b.level r
    let p := Clearing.pack (F.bottom ρ) (F.top (2 ^ r))
    have hf (j) : Built U lie (p j) (6 * v) (1 * 1) :=
      (a.substitution r j).enlarge hc
    have h := he.compose (n := 1) (b := 6 * v) (by omega) p hf
    rw [mul_one, ← mul_assoc] at h
    exact h.increase (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) (by omega)

/-- Choose the fixed constants once, with the exponent already set. -/
theorem exists_for [Finite σ] [Finite ρ] : Nonempty (Bound a H) := by
  obtain ⟨S, A, hs, ha, ht⟩ := Built.family (b.chart.chart ρ n)
  obtain ⟨T, B, hu, _, hv⟩ := Built.family H.num
  exact ⟨assemble a H hs hu ha (A := A) (B := B)
    (by simpa using ht lie 1 lie_le)
    (by simpa using hv (fun _ => 1) 1 (fun _ => le_rfl))⟩

variable {a H} (P : Bound a H)

/-- The full list of rows, including the monomial multipliers. -/
theorem rows (r R : ℕ) (j : Equations.Jet.Labels (Slots σ ρ n)
    (Fin b.chart.count ⊕ ↥(E.freeᶜ)) R) :
    Built P.constants lie (b.equations H r R j)
      ((R + P.size) * (2 ^ r) ^ a.exponent) (R + P.size) := by
  obtain ⟨⟨m, hm⟩, j⟩ := j
  have h := (Built.monomial_one P.one lie_le m).mul (P.core r j)
  have hd : 0 < (2 ^ r : ℕ) ^ a.exponent := by positivity
  rw [add_mul]
  exact h.increase (Nat.add_le_add_right
    (Nat.le_trans (Nat.succ_le_of_lt hm) (Nat.le_mul_of_pos_right _ hd)) _)
    (Nat.add_le_add_right hm.le _)

/-- Degree bounds for every supported monomial. The exponent comes
from the fixed rate, and D is absent in the second inequality. -/
theorem degrees (r R : ℕ) (j : Equations.Jet.Labels (Slots σ ρ n)
    (Fin b.chart.count ⊕ ↥(E.freeᶜ)) R) :
    (b.equations H r R j).totalDegree ≤ (R + P.size) * (2 ^ r) ^ a.exponent ∧
    ∀ m ∈ (b.equations H r R j).support, Finsupp.weight lie m ≤ R + P.size :=
  ⟨(P.rows r R j).degree, fun _ hm => (P.rows r R j).weight hm⟩

end Bound

end
end SectionConjecture.LogBound.Complexity
