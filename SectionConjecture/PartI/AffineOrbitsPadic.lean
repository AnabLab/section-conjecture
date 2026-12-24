import SectionConjecture.PartI.AffineOrbits
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Reducing a `p`-adic matrix `1 + p E` modulo `p ^ m`

For draft Lemma 4.2 (`lem:splitcount`). The linear part of the Frobenius action on the lifts is a
matrix `1 + p E` over `ℤ_p` with `det E ≠ 0`, reduced modulo `p ^ m`. The reduction `D` satisfies
the hypotheses of `card_orbits_affine_le`: `D = p E' + 1`, and `B (D - 1) = p ^ v` with `v`
independent of `m`. Here `v = v_p(det E) + 1` and `B` is the reduction of `u⁻¹ adj(E)`, where
`det E = u p ^ {v - 1}` with `u` a unit.

`exists_finset_zpow_orbit_reps` transports an orbit count along an equivariant bijection: if
`e : S ≃ X` turns `g` into `F`, some `#(orbits of F)` elements of `S` meet every `g`-orbit.
-/

namespace SectionConjecture

open Matrix PadicInt

variable {p : ℕ} [Fact p.Prime] {f : ℕ}

/-- `A *ᵥ` on `(ℤ/p^m)^f`, for a matrix `A` over `ℤ_p`. -/
private noncomputable def endOfMatrix (m : ℕ) (A : Matrix (Fin f) (Fin f) ℤ_[p]) :
    AddMonoid.End (Fin f → ZMod (p ^ m)) :=
  ((A.map (toZModPow m)).mulVecLin).toAddMonoidHom

private theorem endOfMatrix_apply (m : ℕ) (A : Matrix (Fin f) (Fin f) ℤ_[p])
    (y : Fin f → ℤ_[p]) :
    endOfMatrix m A (fun i => toZModPow m (y i)) = fun i => toZModPow m ((A *ᵥ y) i) := by
  funext i
  exact (RingHom.map_mulVec (toZModPow m) A y i).symm

private theorem end_ext (m : ℕ) {g h : AddMonoid.End (Fin f → ZMod (p ^ m))}
    (H : ∀ y : Fin f → ℤ_[p], g (fun i => toZModPow m (y i)) = h (fun i => toZModPow m (y i))) :
    g = h := by
  ext x : 1
  have hx : (fun i => toZModPow m (((x i).val : ℕ) : ℤ_[p])) = x := by
    funext i
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [← hx]
  exact H _

private theorem natCast_end_apply (m c : ℕ) (y : Fin f → ℤ_[p]) :
    (c : AddMonoid.End (Fin f → ZMod (p ^ m))) (fun i => toZModPow m (y i)) =
      fun i => toZModPow m (((c : ℤ_[p]) • y) i) := by
  rw [AddMonoid.End.natCast_apply]
  funext i
  simp [nsmul_eq_mul]

/-- **Reduction of `1 + p E` modulo `p ^ m`.** For `E` over `ℤ_p` with `det E ≠ 0` there is `v`
such that for every `m`, `1 + p E` acts on `(ℤ/p^m)^f` by a unit `D = p E' + 1` with
`B (D - 1) = p ^ v` for some `B`. -/
theorem exists_reduction_one_add_mul (E : Matrix (Fin f) (Fin f) ℤ_[p]) (hE : E.det ≠ 0) :
    ∃ v : ℕ, ∀ m : ℕ, ∃ (D : (AddMonoid.End (Fin f → ZMod (p ^ m)))ˣ)
      (E' B : AddMonoid.End (Fin f → ZMod (p ^ m))),
      (D : AddMonoid.End _) = (p : AddMonoid.End _) * E' + 1 ∧
      B * ((D : AddMonoid.End _) - 1) = ((p ^ v : ℕ) : AddMonoid.End _) ∧
      ∀ w : Fin f → ℤ_[p], (D : AddMonoid.End _) (fun i => toZModPow m (w i)) =
        fun i => toZModPow m ((w + (p : ℤ_[p]) • (E *ᵥ w)) i) := by
  set u := unitCoeff hE
  obtain ⟨w, hw⟩ : ∃ w, E.det.valuation = w := ⟨_, rfl⟩
  have hu : E.det = (u : ℤ_[p]) * (p : ℤ_[p]) ^ w := hw ▸ unitCoeff_spec hE
  have key (y : Fin f → ℤ_[p]) : (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • adjugate E) *ᵥ
      ((p : ℤ_[p]) • (E *ᵥ y)) = ((p ^ (w + 1) : ℕ) : ℤ_[p]) • y := by
    rw [mulVec_smul, mulVec_mulVec, smul_mul, adjugate_mul, smul_smul, hu, ← mul_assoc,
      Units.inv_mul, one_mul, smul_mulVec, one_mulVec, smul_smul, Nat.cast_pow, ← pow_succ']
  refine ⟨w + 1, fun m => ?_⟩
  set E' := endOfMatrix m E
  have hpm : ((p ^ m : ℕ) : AddMonoid.End (Fin f → ZMod (p ^ m))) = 0 := by
    ext x : 1
    rw [AddMonoid.End.natCast_apply]
    funext i
    simp [nsmul_eq_mul]
  have hnil : IsNilpotent ((p : AddMonoid.End (Fin f → ZMod (p ^ m))) * E') :=
    ⟨m, by rw [(Nat.cast_commute p E').mul_pow, ← Nat.cast_pow, hpm, zero_mul]⟩
  refine ⟨hnil.isUnit_add_one.unit, E', endOfMatrix m (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • adjugate E),
    hnil.isUnit_add_one.unit_spec, ?_, ?_⟩
  · rw [hnil.isUnit_add_one.unit_spec, add_sub_cancel_right]
    refine end_ext m fun y => ?_
    rw [End.mul_apply', End.mul_apply', natCast_end_apply, endOfMatrix_apply,
      natCast_end_apply, endOfMatrix_apply]
    rw [key]
  · intro w
    rw [hnil.isUnit_add_one.unit_spec, End.add_apply', End.mul_apply',
      endOfMatrix_apply, natCast_end_apply, AddMonoid.End.one_apply]
    funext i
    simp [add_comm]

/-- If `e : S ≃ X` conjugates `g` to `F`, then at most `#(X / ⟨F⟩)` elements of `S` meet every
orbit of `g`. -/
theorem exists_finset_zpow_orbit_reps {S X : Type*} [Finite X] (e : S ≃ X) (F : Equiv.Perm X)
    (g : Equiv.Perm S) (he : ∀ s, e (g s) = F (e s)) :
    ∃ R : Finset S, R.card ≤ Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers F) X) ∧
      ∀ s, ∃ r ∈ R, ∃ k : ℤ, s = (g ^ k) r := by
  classical
  have hpow (k : ℤ) : ∀ s, e ((g ^ k) s) = (F ^ k) (e s) := by
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [_root_.zpow_add_one, _root_.zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        ih, he]
    | pred k ih =>
      intro s
      rw [_root_.zpow_sub_one, _root_.zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        ih]
      congr 1
      rw [Equiv.Perm.eq_inv_iff_eq, ← he]
      exact congrArg e (g.apply_symm_apply s)
  let Qt := MulAction.orbitRel.Quotient (Subgroup.zpowers F) X
  let : Fintype Qt := Fintype.ofFinite _
  refine ⟨Finset.univ.image fun c : Qt => e.symm c.out, ?_, fun s => ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact Finset.card_image_le.trans (Finset.card_univ).le
  obtain ⟨⟨h, hh⟩, hx⟩ := MulAction.orbitRel_apply.mp
    (@Quotient.mk_out _ (MulAction.orbitRel (Subgroup.zpowers F) X) (e s))
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  refine ⟨e.symm (Quotient.mk (MulAction.orbitRel _ X) (e s)).out,
    Finset.mem_image_of_mem _ (Finset.mem_univ _), -k, ?_⟩
  rw [← hx]
  change s = (g ^ (-k)) (e.symm ((F ^ k) (e s)))
  rw [← hpow, Equiv.symm_apply_apply, _root_.zpow_neg]
  exact ((g ^ k).symm_apply_apply s).symm

end SectionConjecture
