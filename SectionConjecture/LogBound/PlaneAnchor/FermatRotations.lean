import SectionConjecture.LogBound.PlaneAnchor.RotationLaws
import SectionConjecture.LogBound.PlaneAnchor.FermatGraph

/-!
# The two Fermat rotations on the fibre

Prefix piece III (part of #2920). Let `j` map the affine Fermat curve into a fibre `X`, and
let `ρx`, `ρy` be maps of `X` that restrict along `j` to the rotations `r` and `s` of the
curve. Suppose the transports `Tx`, `Ty` move loops by `ρx`, `ρy` (`RotLaw`). Then:
* `Tx ^ d = 1`, `Ty ^ d = 1` and `Tx Ty = Ty Tx`, from `ρ ^ d = id` and `ρx ρy = ρy ρx`;
* the words `Tx ^ a Ty ^ b` move the base square `δ = square d 0 0` to every translate
  `r ^ i s ^ j δ` (`square_reach`).

So the functional `ℓ` "value on `j ∘ δ`" and its translates by the words detect a class
once the translated squares do (`fermat_rotations`). By `FermatGraph.detect` the squares
detect on the affine curve (`squares_detect`). What remains is that restriction to the
affine chart is injective on `H¹` (the hypothesis `hinj`).

These are the inputs `ox`, `oy`, `comm` and `detect` of
`FermatFibreSpan.fermat_fibre_span`, with `ℓ := loopFunctional sB ((square d 0 0).map j)`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatRotations

open OAI.NumberTheory.Transcendence Betti RotationLaws FermatGraph

variable {d : ℕ} [NeZero d]

theorem ζ_pow_mul (i : ℕ) : ζ d ^ (d * i) = 1 := by
  rw [pow_mul, show ζ d ^ d = 1 from (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).pow_eq_one,
    one_pow]

theorem rot_apply (i j : ℕ) (q : Curve d) :
    (rot d i j q : ℂ × ℂ) = (ζ d ^ i * q.1.1, ζ d ^ j * q.1.2) := rfl

/-- Rotations compose by adding exponents. -/
theorem rot_rot (a b i j : ℕ) (q : Curve d) : rot d a b (rot d i j q) = rot d (i + a) (j + b) q :=
  Subtype.ext <| by simp only [rot_apply, pow_add, mul_assoc, mul_comm (ζ d ^ a),
    mul_comm (ζ d ^ b)]

theorem rot_zero (q : Curve d) : rot d 0 0 q = q :=
  Subtype.ext <| by simp only [rot_apply, pow_zero, one_mul]

/-- A rotation by multiples of `d` is the identity. -/
theorem rot_dvd (i j : ℕ) (q : Curve d) : rot d (d * i) (d * j) q = q :=
  Subtype.ext <| by simp only [rot_apply, ζ_pow_mul, one_mul]

theorem arcAt_apply (i j : ℕ) (t : unitInterval) : arcAt d i j t = rot d i j (arc d t) := rfl

/-- A rotation moves each translated square to another one. -/
theorem rot_square (a b i j : ℕ) (t : unitInterval) :
    rot d a b (square d i j t) = square d (i + a) (j + b) t := by
  simp only [square, Path.trans_apply, Path.symm_apply, Function.comp_apply, arcAt_apply,
    apply_dite (rot d a b), rot_rot]
  simp only [Nat.add_right_comm i a 1, Nat.add_right_comm j b 1]

/-- The translated squares are the rotations of the base square. -/
theorem square_eq_rot (i j : ℕ) (t : unitInterval) :
    square d i j t = rot d i j (square d 0 0 t) := by
  rw [rot_square, zero_add, zero_add]

variable {X : Type} [TopologicalSpace X] {V : Type} [AddCommGroup V] [Module ℚ V]
  {sB : V ≃ₗ[ℚ] cohom ℚ X 1} (j : C(Curve d, X))

/-- Iterates of a map that restricts to a rotation. -/
theorem itr_comp_j {ρ : C(X, X)} {a b : ℕ} (hj : ∀ q, ρ (j q) = j (rot d a b q)) (k : ℕ)
    (q : Curve d) : itr ρ k (j q) = j (rot d (a * k) (b * k) q) := by
  induction k with
  | zero => simp only [mul_zero]; exact congrArg j (rot_zero q).symm
  | succ k ih =>
    change ρ (itr ρ k (j q)) = _
    rw [ih, hj, rot_rot, mul_add_one, mul_add_one]

/-- **The words move the base square to every translate**: the value of `w` on
`j ∘ r ^ i s ^ k δ` is the value of `Tx ^ a Ty ^ b w` on `j ∘ δ`, for a suitable `a`, `b`. -/
theorem square_reach {Tx Ty : V ≃ₗ[ℚ] V} {ρx ρy : C(X, X)} (hx : RotLaw sB Tx ρx)
    (hy : RotLaw sB Ty ρy) (hjx : ∀ q, ρx (j q) = j (rot d 1 0 q))
    (hjy : ∀ q, ρy (j q) = j (rot d 0 1 q)) (w : V) (i k : ℕ) :
    ∃ a b : ℕ, loopFunctional sB ((square d 0 0).map j.continuous) ((Tx ^ a * Ty ^ b) w) =
      loopValue ((square d i k).map j.continuous) (sB w) := by
  refine ⟨(d - 1) * i, (d - 1) * k, ?_⟩
  have h := ((hy.pow ((d - 1) * k)).comp (hx.pow ((d - 1) * i)))
    w _ ((square d i k).map j.continuous)
  rw [h, loopFunctional_apply]
  refine congrFun (congrArg DFunLike.coe (loopValue_congr fun t => ?_)) _
  have hd : ∀ m, m + (d - 1) * m = d * m := fun m => by
    rw [← one_add_mul, Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))]
  change j (square d 0 0 t) = itr ρx ((d - 1) * i) (itr ρy ((d - 1) * k) (j (square d i k t)))
  rw [itr_comp_j j hjy, itr_comp_j j hjx, rot_rot, rot_square, zero_mul, zero_mul, add_zero,
    zero_add, one_mul, one_mul, hd, hd, square_eq_rot (d * i), rot_dvd]

/-- **The two rotations of the fibre.** Transports that move loops by commuting maps of
order `d`, restricting along `j` to the rotations of the curve, have order `d`, commute, and
detect a class through the base square, once the translated squares detect (`aff`). -/
theorem fermat_rotations {Tx Ty : V ≃ₗ[ℚ] V} {ρx ρy : C(X, X)} (hx : RotLaw sB Tx ρx)
    (hy : RotLaw sB Ty ρy) (ox : ∀ a, (⇑ρx)^[d] a = a) (oy : ∀ a, (⇑ρy)^[d] a = a)
    (hc : ∀ a, ρx (ρy a) = ρy (ρx a)) (hjx : ∀ q, ρx (j q) = j (rot d 1 0 q))
    (hjy : ∀ q, ρy (j q) = j (rot d 0 1 q))
    (aff : ∀ w, (∀ i k, loopValue ((square d i k).map j.continuous) (sB w) = 0) → w = 0) :
    Tx ^ d = 1 ∧ Ty ^ d = 1 ∧ Tx * Ty = Ty * Tx ∧
      ∀ w, (∀ k l : ℕ,
        loopFunctional sB ((square d 0 0).map j.continuous) ((Tx ^ k * Ty ^ l) w) = 0) →
          w = 0 := by
  have hd : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have back : ∀ (ρ : C(X, X)), (∀ a, (⇑ρ)^[d] a = a) → ∀ a, ρ (itr ρ (d - 1) a) = a :=
    fun ρ o a => by rw [itr_apply, ← Function.iterate_succ_apply' ρ, Nat.succ_eq_add_one, hd, o]
  refine ⟨hx.pow_eq_one ox, hy.pow_eq_one oy, hx.comm hy hc
    ((itr ρx (d - 1)).comp (itr ρy (d - 1))) fun a => ?_, fun w h => aff w fun i k => ?_⟩
  · change ρy (ρx (itr ρx (d - 1) (itr ρy (d - 1) a))) = a
    rw [back ρx ox, back ρy oy]
  · obtain ⟨a, b, e⟩ := square_reach j hx hy hjx hjy w i k
    rw [← e, h]

/-- **The squares detect on the fibre** if restriction along `j` is injective on `H¹`:
`FermatGraph.detect` on the affine curve. -/
theorem squares_detect
    (hinj : ∀ c : cohom ℚ X 1, (∀ (q₀ : Curve d) (q : Path q₀ q₀),
      loopValue (q.map j.continuous) c = 0) → c = 0) (w : V)
    (h : ∀ i k, loopValue ((square d i k).map j.continuous) (sB w) = 0) : w = 0 := by
  have h0 : (pull ℚ j).H 1 (sB w) = 0 :=
    detect d _ fun i k => by rw [loopValue_pull]; exact h i k
  apply sB.injective
  rw [map_zero]
  exact hinj _ fun q₀ q => by rw [← loopValue_pull, h0, map_zero]

end SectionConjecture.LogBound.PlaneAnchor.FermatRotations
