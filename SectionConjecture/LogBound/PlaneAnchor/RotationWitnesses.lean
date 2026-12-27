import SectionConjecture.LogBound.PlaneAnchor.FermatPeriod
import SectionConjecture.LogBound.PlaneAnchor.FermatSpan
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy

/-!
# Vertical plane loops and independent time loops

Let `ι : W → Z` be the inclusion of a fibre, `f : W → X` a coefficient map and `g : Z → Y` a time
map. Suppose that every pair of a loop in `X` and a loop in `Y` lifts, up to homotopy, to a loop
in `W`, and that the matrix of the lifted loop is read off from its loop in `X`. We lift the two
rotations and the twist of a Fermat curve to loops in the fibre with null-homotopic time
component, and every time loop to a loop in the fibre with trivial matrix. We also show that the
twist has no zero off-diagonal entry in the common eigenbasis of the two rotations. The matrix
part only uses that the twist fixes the vectors on which the functional `v` of the vanishing
cycle is zero, preserves the inverse cup matrix `J` and is not the identity.

This is step 10 of the C2 plan on issue #2721. The conclusions are the hypotheses that
`SectionConjecture.LogBound.PlaneAnchor.Fermat.span_full` and the tensor span need.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Routes

open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection
open Matrix

namespace RotationWitnesses

/-- If a matrix `T` fixes the vectors that a functional `v` without zero coordinates kills, then a
zero off-diagonal entry `T i j` forces row `i` of `T` to be row `i` of the identity. -/
theorem row_eq_one {n : Type} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ} {v : n → ℂ}
    (hv : ∀ j, v j ≠ 0) (fix : ∀ w : n → ℂ, v ⬝ᵥ w = 0 → T *ᵥ w = w)
    {i j : n} (hij : i ≠ j) (h0 : T i j = 0) : T i = (1 : Matrix n n ℂ) i := by
  funext k
  have h := congrFun (fix (v j • Pi.single k 1 - v k • Pi.single j 1) (by
    simp [dotProduct_sub, dotProduct_smul, mul_comm])) i
  simp only [mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.smul_apply, col_apply,
    smul_eq_mul, h0, mul_zero, sub_zero, Pi.single_eq_of_ne hij] at h
  rw [mul_left_cancel₀ (hv j) h, one_apply, Pi.single_apply]

/-- A matrix `T ≠ 1` that preserves `J` and fixes the kernel of the functional `v` has no zero
off-diagonal entry, if neither `v` nor `J *ᵥ v` has a zero coordinate. -/
theorem apply_ne_zero {n : Type} [Fintype n] [DecidableEq n] {T J : Matrix n n ℂ} {v : n → ℂ}
    (hv : ∀ j, v j ≠ 0) (hJ : ∀ i, (J *ᵥ v) i ≠ 0) (pres : T * J * Tᵀ = J)
    (fix : ∀ w : n → ℂ, v ⬝ᵥ w = 0 → T *ᵥ w = w) (move : T ≠ 1) {i j : n} (hij : i ≠ j) :
    T i j ≠ 0 := by
  intro h0
  have hrow := row_eq_one hv fix hij h0
  -- Row `i` of `J`, as a column vector, is fixed by `T`.
  have hTJ : (T * J) i = J i := by
    rw [mul_apply_eq_vecMul, hrow, ← mul_apply_eq_vecMul, one_mul]
  have hb : T *ᵥ J i = J i := by
    have h := congrFun pres i
    rwa [mul_apply_eq_vecMul, hTJ, vecMul_transpose] at h
  have hvb : v ⬝ᵥ J i ≠ 0 := by
    rw [dotProduct_comm]
    exact hJ i
  -- The functional does not kill this row, so `T` fixes every vector.
  refine move (ext_of_mulVec_single fun k => ?_)
  rw [one_mulVec]
  generalize (Pi.single k 1 : n → ℂ) = w
  have h := fix ((v ⬝ᵥ J i) • w - (v ⬝ᵥ w) • J i) (by
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring)
  rw [mulVec_sub, mulVec_smul, mulVec_smul, hb] at h
  exact smul_right_injective _ hvb (sub_left_injective h)

end RotationWitnesses

/-- Pass from the two rotation actions and the action at one node in
a single Fermat basis to three vertical plane loops and all independent
time loops at the same point of the final open. -/
theorem rotation_witnesses
    {X Y W Z B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace Z] {n : Type} [Fintype n] [DecidableEq n]
    (b : W) (ι : C(W, Z)) (base : Z → B) (fixed : ∀ v, base (ι v) = base (ι b))
    (f : C(W, X)) (g : C(Z, Y)) {t : X} (a : Path (f b) t)
    (both : ∀ (p : Path t t) (q : Path (g (ι b)) (g (ι b))), ∃ v : Path b b,
      (v.map f.continuous).Homotopic ((a.trans p).trans a.symm) ∧
      (v.map (g.continuous.comp ι.continuous)).Homotopic
        (((Path.refl _).trans q).trans (Path.refl _).symm))
    (M : Path (ι b) (ι b) → Matrix n n ℂ)
    (R : Path t t → Matrix n n ℂ) (hR : R (.refl _) = 1)
    (e : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ)
    (transport : ∀ (v : Path b b) (p : Path t t),
      (v.map f.continuous).Homotopic ((a.trans p).trans a.symm) →
      e (M (v.map ι.continuous)) = R p)
    (rx ry twist : Path t t) (x y : n → ℂ)
    (hx : R rx = diagonal x) (hy : R ry = diagonal y)
    {d : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ d)
    (χ : n ↪ Fin d × Fin d)
    (heig : ∀ i, (x i, y i) = (ζ ^ (χ i).1.val, ζ ^ (χ i).2.val))
    (J : Matrix n n ℂ)
    (invx : ∀ i j, x i * x j * J i j = J i j)
    (invy : ∀ i j, y i * y j * J i j = J i j)
    (row : ∀ i, ∃ j, J i j ≠ 0)
    (v : n → ℂ)
    (hp : ∀ i, ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r + s < d ∧
      (v i = Fermat.period d r s ζ ∨ v i = star (Fermat.period d r s ζ)))
    (pres : R twist * J * (R twist)ᵀ = J)
    (fix : ∀ w : n → ℂ, v ⬝ᵥ w = 0 → (R twist) *ᵥ w = w)
    (move : R twist ≠ 1) :
    (∀ p : Path (g (ι b)) (g (ι b)), ∃ q : Path (ι b) (ι b), FixedBase base q ∧
      M q = 1 ∧ (q.map g.continuous).Homotopic p) ∧
    (Function.Injective fun i => (x i, y i)) ∧
    (∀ i j, i ≠ j → R twist i j ≠ 0) ∧
    ∀ A ∈ ({diagonal x, diagonal y, R twist} : Set (Matrix n n ℂ)),
      ∃ q : Path (ι b) (ι b), FixedBase base q ∧
        (q.map g.continuous).Homotopic (.refl _) ∧ e (M q) = A := by
  -- A pair of loops lifts to a vertical loop whose matrix is read off in `X`.
  have key : ∀ (p : Path t t) (r : Path (g (ι b)) (g (ι b))),
      ∃ q : Path (ι b) (ι b), FixedBase base q ∧
        (q.map g.continuous).Homotopic r ∧ e (M q) = R p := by
    intro p r
    obtain ⟨w, hw, hr⟩ := both p r
    refine ⟨w.map ι.continuous, fun s => fixed (w s), ?_, transport w p hw⟩
    rw [Path.refl_symm] at hr
    exact hr.trans ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans r))
  have sep : Function.Injective fun i => (x i, y i) := by
    intro i j hij
    simp only [heig, Prod.mk.injEq] at hij
    exact χ.injective (Prod.ext
      (Fin.ext (hz.pow_inj (χ i).1.isLt (χ j).1.isLt hij.1))
      (Fin.ext (hz.pow_inj (χ i).2.isLt (χ j).2.isLt hij.2)))
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    obtain ⟨r, s, hr, hs, hlt, h | h⟩ := hp i <;> rw [h]
    · exact Fermat.period_ne_zero hr hs hlt hz
    · exact star_ne_zero.mpr (Fermat.period_ne_zero hr hs hlt hz)
  refine ⟨fun p => ?_, sep, fun i j hij => RotationWitnesses.apply_ne_zero hv
    (Fermat.opposite x y sep J invx invy row v hv) pres fix move hij, ?_⟩
  · obtain ⟨q, hq, hqp, hM⟩ := key (.refl t) p
    exact ⟨q, hq, e.injective (by rw [hM, hR, map_one]), hqp⟩
  · rintro A (rfl | rfl | rfl)
    · exact hx ▸ key rx (.refl _)
    · exact hy ▸ key ry (.refl _)
    · exact key twist (.refl _)

end SectionConjecture.LogBound.PlaneAnchor.Routes
