import SectionConjecture.LogBound.TorusCharts.SpreadRoot
import SectionConjecture.LogBound.TorusActions.NamedRoots

/-!
# The coordinate covers in a full level marking

Trmark 386–404. Use the power equation of a unit on the original
spread. The generator slot has the half-power equation with right
side `-1`, so every section gives a primitive generator. A choice of
a root of the increment transports the whole fibre of the cover.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.DyadicCover

open OAI.NumberTheory.Transcendence Polynomial

variable {R : Type} [CommRing R] (u : Rˣ) (b : ℕ)

/-- The full power cover of one original coordinate. -/
abbrev RingAt := AdjoinRoot (X ^ (2 ^ b : ℕ) - C (u : R))

theorem finite : Module.Finite R (RingAt u b) :=
  (monic_X_pow_sub_C _ (by positivity : (2 ^ b : ℕ) ≠ 0)).finite_adjoinRoot

theorem nonzero [Nontrivial R] : Nontrivial (RingAt u b) := by
  apply (AdjoinRoot.nontrivial_iff_of_monic (monic_X_pow_sub_C _ (by positivity))).mpr
  rw [degree_X_pow_sub_C (by positivity)]
  positivity

theorem etale (h : IsUnit (2 : R)) : Algebra.Etale R (RingAt u b) :=
  TorusCharts.Spread.etale (monic_X_pow_sub_C _ (by positivity))
    (separable_X_pow_sub_C_unit u (by simpa using h.pow b))

private theorem root_pow :
    AdjoinRoot.root (X ^ (2 ^ b : ℕ) - C (u : R)) ^ (2 ^ b : ℕ) =
      algebraMap R (RingAt u b) u := by
  have h := AdjoinRoot.eval₂_root (X ^ (2 ^ b : ℕ) - C (u : R))
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

/-- The distinguished root, before specializing the cover. -/
def root : (RingAt u b)ˣ :=
  ((isUnit_pow_iff (by positivity : (2 ^ b : ℕ) ≠ 0)).mp
    ((root_pow u b).symm ▸ u.isUnit.map (algebraMap R (RingAt u b)) :
      IsUnit (AdjoinRoot.root (X ^ (2 ^ b : ℕ) - C (u : R)) ^ (2 ^ b : ℕ)))).unit

variable {K : Type} [Field K] {x y : R →+* K}

/-- The power equation at any geometric point. -/
theorem power (s : Sol x (RingAt u b)) :
    Units.map s.toRingHom.toMonoidHom (root u b) ^ (2 ^ b : ℕ) =
      Units.map x.toMonoidHom u := by
  apply Units.ext
  change (s (AdjoinRoot.root (X ^ (2 ^ b : ℕ) - C (u : R)))) ^ (2 ^ b : ℕ) = x u
  rw [← map_pow, root_pow, s.commutes]

private theorem eqn (z : Kˣ) (hz : z ^ (2 ^ b : ℕ) = Units.map x.toMonoidHom u) :
    eval₂ x (z : K) (X ^ (2 ^ b : ℕ) - C (u : R)) = 0 := by
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
  exact congrArg Units.val hz

/-- All choices occur, with no repetitions, even for a split cover. -/
def values (x : R →+* K) :
    Sol x (RingAt u b) ≃ {z : Kˣ // z ^ (2 ^ b : ℕ) = Units.map x.toMonoidHom u} where
  toFun s := ⟨_, power u b s⟩
  invFun z := ⟨AdjoinRoot.lift x z.val (eqn u b z.val z.property), fun _ =>
    AdjoinRoot.lift_of (eqn u b z.val z.property)⟩
  left_inv s := by
    apply Sol.ext
    intro a
    refine DFunLike.congr_fun (AdjoinRoot.ringHom_ext (g := s.toRingHom) ?_ ?_) a
    · exact RingHom.ext fun r =>
        (AdjoinRoot.lift_of (eqn u b _ (power u b s))).trans (s.commutes r).symm
    · exact AdjoinRoot.lift_root (eqn u b _ (power u b s))
  right_inv z := Subtype.ext (Units.ext (AdjoinRoot.lift_root (eqn u b z.val z.property)))

variable (d : Kˣ) (hd : Units.map x.toMonoidHom u * d ^ (2 ^ b : ℕ) = Units.map y.toMonoidHom u)

/-- Continue every choice at once by the fixed root of the increment. -/
def carry (hd : Units.map x.toMonoidHom u * d ^ (2 ^ b : ℕ) = Units.map y.toMonoidHom u) :
    Sol x (RingAt u b) ≃ Sol y (RingAt u b) :=
  (values u b x).trans ((Equiv.subtypeEquiv (Equiv.mulRight d) (by
    intro z
    simp only [Equiv.coe_mulRight, mul_pow, ← hd, mul_left_inj])).trans (values u b y).symm)

theorem carry_root (s : Sol x (RingAt u b)) :
    Units.map (carry u b d hd s).toRingHom.toMonoidHom (root u b) =
      Units.map s.toRingHom.toMonoidHom (root u b) * d := by
  change (values u b y (carry u b d hd s)).val = _
  unfold carry
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The half power at the generator slot excludes all smaller orders. -/
theorem primitive {z : R →+* ℂ} (s : Sol z (RingAt (-1 : Rˣ) b)) :
    IsPrimitiveRoot (Units.map s.toRingHom.toMonoidHom (root (-1) b)) (2 ^ (b + 1)) := by
  have h : (↑(Units.map s.toRingHom.toMonoidHom (root (-1) b)) : ℂ) ^ (2 ^ b : ℕ) = -1 := by
    rw [← Units.val_pow_eq_pow_val, power]
    change z (-1) = -1
    simp
  apply IsPrimitiveRoot.coe_units_iff.mp
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_prime_pow
  · rw [h]
    norm_num
  · rw [pow_succ, pow_mul, h]
    norm_num

end SectionConjecture.LogBound.MarkedCharts.DyadicCover
