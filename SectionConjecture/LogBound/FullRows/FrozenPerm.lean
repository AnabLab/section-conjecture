import SectionConjecture.LogBound.FullRows.ReadingGates
import SectionConjecture.LogBound.ValuedAction.Builders

/-!
# Port permutations before the frozen units

Lemma 22.1 (`lem:compile5`), P4 of the plan on #2100. At the receiver, the letter gates are the
frozen units of the atom gates `U₀ c * glPerm (P i)`. A port permutation before a frozen unit acts
as the permutation gate of its conjugate along the rows (`frozenGate_mul_perm`), and the frozen gate
of the identity is the identity gate (`frozenGate_one`).
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open Matrix
open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Arith Filter
open OAI.Analysis
open scoped Classical

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {J K : Type} [Field K] [NumberField K]
  [Fintype J]

section Unit

variable {X' P' : Type} [Fintype X'] [DecidableEq X'] [Fintype P'] [DecidableEq P']

omit [NumberField K] in
/-- The conjugate of a permutation of `P'` along `rel : X' ≃ P'`. -/
theorem frozenUnit_mul_perm (E : LocalPriceExtension p) (σ : K →+* ℂ_[p]) (y : J → ℂ_[p])
    (rel : X' ≃ P') (G : (Matrix P' P' (Puiseux J K))ˣ) (Q : Equiv.Perm P')
    (h : AbsoluteM σ y G.val) (h' : AbsoluteM σ y G.inv)
    (hQ : AbsoluteM σ y (G * glPerm (Puiseux J K) Q).val)
    (hQ' : AbsoluteM σ y (G * glPerm (Puiseux J K) Q).inv) :
    (frozenUnit E σ y rel (G * glPerm (Puiseux J K) Q) hQ hQ').val =
      (frozenUnit E σ y rel G h h').val * (rel.trans (Q.trans rel.symm)).pmat ℂ := by
  ext a b
  rw [PermutationMatrix.mul_pmat, submatrix_apply]
  change relabel _ rel (liftM _ hQ) a b = relabel _ rel (liftM _ h) a _
  rw [relabel_apply, relabel_apply]
  congr 1
  apply Subtype.ext
  simp only [liftM, of_apply, Units.val_mul, glPerm_val, PermutationMatrix.mul_pmat,
    submatrix_apply, id, Equiv.trans_apply, Equiv.apply_symm_apply]

omit [NumberField K] in
/-- The frozen unit of the identity is the identity. -/
theorem frozenUnit_one (E : LocalPriceExtension p) (σ : K →+* ℂ_[p]) (y : J → ℂ_[p])
    (rel : X' ≃ P') (h : AbsoluteM σ y (1 : (Matrix P' P' (Puiseux J K))ˣ).val)
    (h' : AbsoluteM σ y (1 : (Matrix P' P' (Puiseux J K))ˣ).inv) :
    frozenUnit E σ y rel 1 h h' = 1 := by
  ext a b
  change relabel _ rel (liftM _ h) a b = (1 : Matrix X' X' ℂ) a b
  rw [relabel_apply, one_apply]
  by_cases hab : a = b
  · subst hab
    have e : liftM (1 : (Matrix P' P' (Puiseux J K))ˣ).val h (rel a) (rel a) = 1 :=
      Subtype.ext (by simp [liftM])
    rw [ite_eq_left rfl, e, map_one]
  · have e : liftM (1 : (Matrix P' P' (Puiseux J K))ˣ).val h (rel a) (rel b) = 0 :=
      Subtype.ext (by simp [liftM, rel.injective.ne hab])
    rw [ite_eq_right hab, e, map_zero]

end Unit

variable {ι : Type}

omit [NumberField K] in
/-- **A port permutation before the frozen unit** (P4 (b) of the plan for `lem:compile5`). The
gate of the frozen units of `G k * Q k` acts as the permutation gate of the conjugates of `Q k`
along the rows, followed by the gate of the frozen units of `G k`. -/
theorem frozenGate_mul_perm [ValuedLatticeLaws] (W : ValuedEnvironment ι) (R : Reg ι)
    (P' : ι → Type) [∀ k, Fintype (P' k)] [∀ k, DecidableEq (P' k)]
    (E : ι → LocalPriceExtension p) (σ : ι → K →+* ℂ_[p]) (y : ι → J → ℂ_[p])
    (rel : ∀ k, R k ≃ P' k) (G : ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ)
    (Q : ∀ k, Equiv.Perm (P' k)) (good : ι → Prop)
    (h : ∀ k, good k → AbsoluteM (σ k) (y k) (G k).val)
    (h' : ∀ k, good k → AbsoluteM (σ k) (y k) (G k).inv) (hb)
    (hQ : ∀ k, good k → AbsoluteM (σ k) (y k) (G k * glPerm (Puiseux J K) (Q k)).val)
    (hQ' : ∀ k, good k → AbsoluteM (σ k) (y k) (G k * glPerm (Puiseux J K) (Q k)).inv) (hbQ)
    (w : ValuedOriginComponent W R) :
    (frozenGate W R P' E σ y rel (fun k => G k * glPerm (Puiseux J K) (Q k)) good hQ hQ'
        hbQ).act w =
      (frozenGate W R P' E σ y rel G good h h' hb).act
        ((ValuedAction.Gate.perm W R fun k => (rel k).trans ((Q k).trans (rel k).symm)).act w) := by
  apply Component.ext
  simp only [ValuedAction.Gate.value]
  rw [ValuedLattice.push_push]
  apply ValuedLattice.push_congr
  obtain ⟨c, hc⟩ := hb
  filter_upwards [hc] with k hk'
  obtain ⟨hk, -⟩ := hk'
  simp only [ValuedAction.Gate.mat, frozenGate_matrix _ _ _ _ _ _ _ _ _ _ _ _ hk]
  exact frozenUnit_mul_perm _ _ _ _ _ _ _ _ _ _

omit [NumberField K] in
/-- **The frozen gate of the identity is the identity gate** (P4 (c)). -/
theorem frozenGate_one [ValuedLatticeLaws] (W : ValuedEnvironment ι) (R : Reg ι)
    (P' : ι → Type) [∀ k, Fintype (P' k)] [∀ k, DecidableEq (P' k)]
    (E : ι → LocalPriceExtension p) (σ : ι → K →+* ℂ_[p]) (y : ι → J → ℂ_[p])
    (rel : ∀ k, R k ≃ P' k) (good : ι → Prop)
    (h : ∀ k, good k → AbsoluteM (σ k) (y k) (1 : (Matrix (P' k) (P' k) (Puiseux J K))ˣ).val)
    (h' : ∀ k, good k → AbsoluteM (σ k) (y k) (1 : (Matrix (P' k) (P' k) (Puiseux J K))ˣ).inv)
    (hb) :
    frozenGate W R P' E σ y rel (fun _ => 1) good h h' hb = ValuedAction.Gate.identity W R := by
  have hm : (frozenGate W R P' E σ y rel (fun _ => 1) good h h' hb).matrix =
      (ValuedAction.Gate.identity W R).matrix := by
    funext k
    by_cases hk : good k
    · rw [frozenGate_matrix _ _ _ _ _ _ _ _ _ _ _ _ hk, frozenUnit_one]
      rfl
    · exact dite_eq_right hk
  generalize frozenGate W R P' E σ y rel (fun _ => 1) good h h' hb = D at hm
  cases D
  cases hm
  rfl

end
end SectionConjecture.LogBound.FullRows
