import SectionConjecture.LogBound.ValuedScan.Split

/-!
# Endpoint and adjacent volumes for the valued scan

Equation (22.1) and the flag calculation in §21. Condition on the
past. For adjacent windows the remaining coordinates split in the
order specified by [S] `neighbor_bijective`. Volumes here all use
the original normalization, before multiplying by the window count.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedScan

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open Gain (Cut)
open scoped Classical Kronecker

open Schanuel.Window

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {P : ℕ} [NeZero P] (p : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)] (X : Reg ι)

variable [ValuedLatticeLaws] {m X} {d : Bulk ι}
  (x : ValuedLattice W d ((belt P m).prod X).toFrame)

/-- Restriction to the suffix, including the present. -/
def tail : ValuedLattice W d ((aisle p m).prod X).toFrame :=
  x.pull _ (blot p m X) (blot_inj p m X)

/-- The present at the original bulk. -/
abbrev piece : ValuedLattice W d ((rack m).prod X).toFrame :=
  ValuedGain.present (cutAt p m X) x

/-- At the first window the entire register remains. -/
theorem first (hp : p.val = 0) : vol (tail p x) = vol x := by
  let c := cutAt p m X
  have e (i) : c.r i * c.n i = 1 := by
    change blot p m X i * (blot p m X i)ᴴ = 1
    rw [blot, conjTranspose_kronecker, ← mul_kronecker_mul, first_iso _ _ hp,
      conjTranspose_one, Matrix.mul_one, one_kronecker_one]
  change vol (x.pull _ c.r c.inj_r) = _
  rw [← ValuedLattice.push_eq_pull x _ c.n c.r c.surj_n c.inj_r c.nr e]
  refine vol_read _ _ _ _ (fun i => Prod.map (seat p (m i)) id) ?_ ?_
  · intro i
    apply Function.Bijective.prodMap _ Function.bijective_id
    exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨seat_inj .., by simp [span, hp]⟩
  · intro i
    change (blot p m X i)ᴴ = _
    rw [blot, cut, conjTranspose_kronecker, conjTranspose_conjTranspose,
      conjTranspose_one, rd_tensor]

/-- At the last window no future remains. -/
theorem last (hp : p.val + 1 = P) : vol (piece p x) = vol (tail p x) := by
  change vol ((tail p x).push _ (Window.read p m X) (read_surj p m X)) = _
  refine vol_read _ _ _ _ (fun i => Prod.map (slot p (m i)) id) ?_ ?_
  · intro i
    apply Function.Bijective.prodMap _ Function.bijective_id
    have e : p.val * m i + m i = P * m i := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, hp]
    exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨slot_inj .., by simp [span, ← e]⟩
  · intro i
    rw [Window.read, see, rd_tensor]

variable {p} {q : Fin P}

/-- Between consecutive windows the present and the next suffix
account exactly for the current suffix. -/
theorem adjacent (h : q.val = p.val + 1) :
    vol (piece p x) + vol (tail q x) = vol (tail p x) := by
  let N : Mats ((aisle p m).prod X).toFrame ((aisle q m).prod X).toFrame :=
    fun i => (rd (nextSeat (m i) h))ᴴ ⊗ₖ 1
  have comp (i) : blot p m X i * N i = blot q m X i := by
    dsimp only [N]
    rw [blot, ← mul_kronecker_mul, neighbor_cut, Matrix.mul_one]
    rfl
  have inj (i) : Inj (N i) := by
    intro a b hab
    apply blot_inj q m X i
    rw [← comp, ← mulVec_mulVec, ← mulVec_mulVec, hab]
  have next : tail q x = (tail p x).pull _ N inj := by
    rw [tail, tail, ValuedLattice.pull_pull]
    exact ValuedLattice.pull_congr _ (.of_forall fun i => (comp i).symm)
  rw [next]
  let f i := (Prod.map (Sum.elim (slot p (m i)) (nextSeat (m i) h)) (id : X i → X i)) ∘
    (Equiv.sumProdDistrib ..).symm
  refine vol_split (tail p x) _ _ (Window.read p m X) N (read_surj p m X) inj f
    (fun i => ((neighbor_bijective _ h).prodMap Function.bijective_id).comp
      (Equiv.sumProdDistrib ..).symm.bijective) ?_
  intro i
  dsimp only [N]
  rw [Window.read, see, conjTranspose_kronecker, conjTranspose_conjTranspose,
    conjTranspose_one, rd_tensor, rd_tensor]
  ext (a | b) j <;> rfl

/-- The sum over all presents recovers the original volume. This
includes the case of a single window. -/
theorem total : ∑ j : Fin P, vol (piece j x) = vol x := by
  cases P with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let f := fun j : Fin (n + 1) => vol (tail j x)
    have e := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
    have h (i : Fin n) : vol (piece i.castSucc x) = f i.castSucc - f i.succ :=
      eq_sub_of_add_eq (adjacent x (q := i.succ) rfl)
    rw [Fin.sum_univ_castSucc, last _ _ rfl, ← first 0 x rfl]
    simp_rw [h]
    rw [Finset.sum_sub_distrib, sub_add_eq_add_sub, e, add_sub_cancel_right]

end
end SectionConjecture.LogBound.ValuedScan
