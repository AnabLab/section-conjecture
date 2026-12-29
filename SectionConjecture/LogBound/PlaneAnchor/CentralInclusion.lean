import SectionConjecture.LogBound.PlaneAnchor.LimitFiltration
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-!
# Include the central panel in the Hom quotient

The central periods, in the corrected de Rham columns, give a map from the central panel
to the coinvariant panel (C2 steps 11, 12 and 17 of the plan on issue #2721, issue #3418).
The Betti matrix `B` and the de Rham matrix `E * (c⁻¹ • D)` are global. The local frames
supplied at each marking are only used to check that these matrices respect the mixed Hodge
structures (`CentralInclusion.isHom`) and the periods (`CentralInclusion.period`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitComparison

open Matrix LimitFrame LimitColumns
open scoped Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

namespace CentralInclusion

variable {n l y : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
  [DecidableEq y] [Fintype y]

/-- At one marking, the composite of the collapse `C` with the quotient map `G` is a morphism of
mixed Hodge structures. The projected flag agrees with the original one on `ker A`, which
contains the image of `C`. -/
theorem isHom {N : MHS l} {M : MHS n} {Y : MHS y} {A U : Matrix n n ℂ}
    {V : (Matrix (Fin 2) (Fin 2) ℂ)ˣ} {j k : Fin 2 → ℂ} {a b c : ℂ}
    {C : Matrix n l ℂ} {G : Matrix y n ℂ} {d : n → ℤ} {B : Matrix y l ℚ} (hc : c ≠ 0)
    (hj : V.val *ᵥ (c • ![-b, 1]) = j) (sq : A.mulVecLin ^ 2 = 0)
    (lower : ∀ i, (M.W i).map A.mulVecLin ≤ M.W (i - 1))
    (hf : M.F = push U (std d)) (hC : N.IsHom M C) (hAC : A * C = 0)
    (hGC : G * C = B.map (algebraMap ℚ ℂ))
    (hW : ∀ i, (M.W i).map G.mulVecLin ≤ Y.W i)
    (hF : ∀ p, (push (projection A j k a * (U ⊗ₖ V.invᵀ) * put ℂ n 1) (std d) p).map
      G.mulVecLin ≤ Y.F p) :
    N.IsHom Y (B.map (algebraMap ℚ ℂ)) := by
  obtain ⟨Z, -, hZ, hker⟩ := quotient_flag M A U V j k a b hc hj sq lower d hf
  refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨B, rfl⟩, ?_, ?_⟩
  · rintro w _ ⟨x, hx, rfl⟩
    rw [← hGC, mulVecLin_apply, ← mulVec_mulVec]
    exact hW w ⟨_, hC.map_W w ⟨x, hx, rfl⟩, rfl⟩
  · rintro p _ ⟨x, hx, rfl⟩
    rw [← hGC, mulVecLin_apply, ← mulVec_mulVec]
    have hA : C *ᵥ x ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hAC, zero_mulVec]
    have hZF : (⟨C *ᵥ x, hA⟩ : LinearMap.ker A.mulVecLin) ∈
        (Z.F p).comap (LinearMap.ker A.mulVecLin).subtype := by
      rw [hker p]
      exact hC.map_F p ⟨x, hx, rfl⟩
    refine hF p ⟨_, ?_, rfl⟩
    rw [← hZ]
    exact hZF

omit [DecidableEq l] [DecidableEq y] in
/-- At one marking, the period identity for the inclusion. The de Rham columns are divided by
the scale `c` of the invariant Legendre column. -/
theorem period {A U : Matrix n n ℂ} {V : (Matrix (Fin 2) (Fin 2) ℂ)ˣ} {j k : Fin 2 → ℂ}
    {a b c : ℂ} {C D : Matrix n l ℂ} {G E : Matrix y n ℂ} {B : Matrix y l ℂ}
    {P : Matrix l l ℂ} {R : Matrix y y ℂ} (hc : c ≠ 0)
    (hj : V.val *ᵥ (c • ![-b, 1]) = j) (hAC : A * C = 0) (hGC : G * C = B)
    (hD : U * D = C * P)
    (hE : R * E = G * (projection A j k a * (U ⊗ₖ V.invᵀ) * put ℂ n 1)) :
    R * (E * (c⁻¹ • D)) = B * P := by
  have h0 : A * (U * D) = 0 := by rw [hD, ← Matrix.mul_assoc, hAC, Matrix.zero_mul]
  rw [← Matrix.mul_assoc, hE, Matrix.mul_assoc, central A U V D h0 j k a b hc hj, hD,
    ← Matrix.mul_assoc, hGC]

end CentralInclusion

/-- From the central periods to the map of panels in the actual quotient frame.
D includes the correction F_J(j_Q) − F_J(j_P) for the contracted joining line.
With incidence Q − P the path Q → P reads −δ(1) as positive. -/
theorem central_inclusion {S : Hall} {n l y : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    [DecidableEq y] [Fintype y]
    (X : Panel 2 S l) (Y : Panel 2 S y)
    (B : Matrix y l ℚ) (D : Matrix n l S.A) (E : Matrix y n S.A) (c : S.Aˣ)
    (inj : Function.Injective B.mulVec)
    (ar : ∀ s t r, (Y.tr s t r).val * B.map (algebraMap ℚ ℚ_[2]) =
      B.map (algebraMap ℚ ℚ_[2]) * (X.tr s t r).val)
    (data : ∀ s : S.Mark, ∃ (M : MHS n) (A U : Matrix n n ℂ)
        (V : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (j k : Fin 2 → ℂ) (a b : ℂ)
        (C : Matrix n l ℂ) (G : Matrix y n ℂ) (d : n → ℤ),
      let Q := projection A j k a * (U ⊗ₖ V.invᵀ) * put ℂ n 1
      V.val *ᵥ (S.eval s c.val • ![-b, 1]) = j ∧
      A.mulVecLin ^ 2 = 0 ∧ (∀ i, (M.W i).map A.mulVecLin ≤ M.W (i - 1)) ∧
      M.F = push U (std d) ∧ (X.fiber s).IsHom M C ∧
      A * C = 0 ∧ G * C = B.map (algebraMap ℚ ℂ) ∧
      U * D.map (S.eval s) = C * (X.P s).val ∧
      (Y.P s).val * E.map (S.eval s) = G * Q ∧
      (∀ i, (M.W i).map G.mulVecLin ≤ (Y.fiber s).W i) ∧
      (∀ p, (push Q (std d) p).map G.mulVecLin ≤ (Y.fiber s).F p)) :
    ∃ ι : X.Map Y, ι.Mono ∧ ι.β = B ∧ ι.dR = E * (c.inv • D) := by
  have hc (s : S.Mark) : S.eval s c.val ≠ 0 := (c.isUnit.map (S.eval s)).ne_zero
  have hinv (s : S.Mark) : S.eval s c.inv = (S.eval s c.val)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, c.inv_val, map_one])
  refine ⟨{ β := B, ar := ar, morph := fun s => ?_, dR := E * (c.inv • D), comm := fun s => ?_ },
    inj, rfl, rfl⟩
  · obtain ⟨M, A, U, V, j, k, a, b, C, G, d, hj, sq, lower, hf, hC, hAC, hGC, -, -, hW, hF⟩ :=
      data s
    exact CentralInclusion.isHom (hc s) hj sq lower hf hC hAC hGC hW hF
  · obtain ⟨M, A, U, V, j, k, a, b, C, G, d, hj, -, -, -, -, hAC, hGC, hD, hE, -, -⟩ := data s
    have hmap : (E * (c.inv • D)).map (S.eval s) =
        E.map (S.eval s) * ((S.eval s c.val)⁻¹ • D.map (S.eval s)) := by
      rw [Matrix.map_mul, ← hinv s]
      congr 1
      ext i j
      simp
    rw [hmap]
    exact CentralInclusion.period (hc s) hj hAC hGC hD hE

end SectionConjecture.LogBound.PlaneAnchor.LimitComparison
