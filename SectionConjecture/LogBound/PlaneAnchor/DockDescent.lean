import SectionConjecture.LogBound.CurveAnchor.Quotient

/-!
# Rational marking changes from lifted docks

Construct the quotient marking changes of C2.13 of the plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open Matrix OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

local notation "K" => ℚ_[2]
local notation "ψ" => algebraMap ℚ K

/-- A rational change on each lifted dock determines the rational changes
on the quotient. No compatible choice of splittings is required. -/
theorem rays_from_docks [Tangent.Current] {H J : Hall} {E : Tangent.Edge H.A J.A}
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (V : ArithmeticSystem 2 J n)
    (a : ∀ s : H.Mark, MarkedRay J E (H.loc s).toRingHom)
    (q : H.Mark → Matrix m n ℚ)
    (split : ∀ s, let Q := (q s).map ψ
                  let M := (V.tr _ _ (a s).inertia)⁻¹.val
                  ∃ (i : Matrix n m ℚ) (A : Matrix n n ℚ),
                    Q * i.map ψ = 1 ∧ Q * M = Q ∧ 1 - i.map ψ * Q = (M - 1) * A.map ψ)
    (sail : ∀ s t (p : Path.Homotopic.Quotient s t),
      (q t).map ψ * (V.tr _ _ ((a s).up (a t) (H.sail (p.map H.loc)))).val = (q s).map ψ)
    (T : ∀ s t : H.Mark, H.loc s = H.loc t → Matrix n n ℚ)
    (dock : ∀ s t e, (V.tr _ _ ((a s).up (a t) (H.dock e))).val = (T s t e).map ψ) :
    ∃ r : Rays E V m, r.a = a ∧ (∀ s, r.q s = (q s).map ψ) ∧
      ∀ s t e, (r.shift s t e).val * q s = q t * T s t e := by
  classical
  choose i A right fix dec using split
  have right_rat (s : H.Mark) : q s * i s = 1 := by
    apply Matrix.map_injective (algebraMap ℚ K).injective
    simpa only [Matrix.map_mul, Matrix.map_one, map_zero, map_one] using right s
  let B (s t : H.Mark) (e : H.loc s = H.loc t) := q t * T s t e * i s
  have ar (s t : H.Mark) (e : H.loc s = H.loc t) :
      B s t e * q s = q t * T s t e := by
    apply Matrix.map_injective (algebraMap ℚ K).injective
    simpa only [B, Matrix.map_mul, ← dock s t e] using
      quotient_ar (a s) (a t) (H.dock e) V
        ((q s).map ψ) ((q t).map ψ) ((i s).map ψ) ((A s).map ψ) (fix t) (dec s)
  have transport_inv (s t : H.Mark) (e : H.loc s = H.loc t) :
      T t s e.symm * T s t e = 1 := by
    apply Matrix.map_injective (algebraMap ℚ K).injective
    change (T t s e.symm * T s t e).map ψ = (1 : Matrix n n ℚ).map ψ
    rw [Matrix.map_mul, ← dock, ← dock, ← Units.val_mul, ← V.tr_trans]
    have comp :
        ((a s).up (a t) (H.dock e)).trans ((a t).up (a s) (H.dock e.symm)) =
          (a s).up (a s) (H.dock (e.trans e.symm)) := by
      conv_rhs => rw [H.dock_trans e e.symm]
      exact (E.up_trans _ _ _ _ _).symm
    rw [comp]
    unfold MarkedRay.up
    erw [H.dock_rfl, E.up_refl, V.tr_refl, Units.val_one]
    simp only [Matrix.map_one, map_zero, map_one]
  have inverse (s t : H.Mark) (e : H.loc s = H.loc t) :
      B t s e.symm * B s t e = 1 := by
    calc
      B t s e.symm * B s t e = B t s e.symm * B s t e * (q s * i s) := by
        rw [right_rat, Matrix.mul_one]
      _ = (B t s e.symm * (B s t e * q s)) * i s := by
        simp only [Matrix.mul_assoc]
      _ = (B t s e.symm * (q t * T s t e)) * i s := by rw [ar]
      _ = q s * (T t s e.symm * T s t e) * i s := by
        rw [← Matrix.mul_assoc, ar]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [transport_inv, Matrix.mul_one, right_rat]
  let shift (s t : H.Mark) (e : H.loc s = H.loc t) : GL m ℚ :=
    { val := B s t e
      inv := B t s e.symm
      val_inv := inverse t s e.symm
      inv_val := inverse s t e }
  refine ⟨{ a := a
            q := fun s ↦ (q s).map ψ
            i := fun s ↦ (i s).map ψ
            A := fun s ↦ (A s).map ψ
            right := right
            fix := fix
            dec := dec
            shift := shift
            sail := sail
            dock := ?_ }, rfl, fun _ ↦ rfl, ar⟩
  intro s t e
  change (q t).map ψ * (V.tr _ _ ((a s).up (a t) (H.dock e))).val =
    (B s t e).map ψ * (q s).map ψ
  rw [dock, ← Matrix.map_mul, ← Matrix.map_mul, ar]

end SectionConjecture.LogBound.CurveAnchor
