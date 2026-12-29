import SectionConjecture.LogBound.PlaneAnchor.LinkLift

/-!
# Matrix lemmas used in the comparison of a linked edge

Collect the linear algebra at the two specified ranks. The same
identities apply at all marks and on all pullbacks of the plane family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix LimitColumns Filter
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open scoped unitInterval Topology Matrix.Norms.Elementwise Kronecker

local notation "ψ" => algebraMap ℚ ℚ_[2]

/-- The Hom turn, tensor inertia, comparison of two logarithmic expansions,
and weight test, specialized to the ranks of the plane and Legendre systems. -/
structure Laws [Current] (n : Type) [Fintype n] [DecidableEq n] : Prop where
  hom_turn : ∀
      (D : GL n ℚ) (V : GL (Fin 2) ℚ)
      (_sd : (D.val - 1) ^ 2 = 0) (_sv : (V.val - 1) ^ 2 = 0)
      {j k : Fin 2 → ℚ} {a : ℚ} (_basis : IsUnit (frame j k)) (_ha : a ≠ 0)
      (_hj : (V.val - 1) *ᵥ j = 0) (_hk : (V.val - 1) *ᵥ k = a • j)
      (g : GL n ℚ) (h : GL (n × Fin 2) ℚ),
      let N := homLog (D.val - 1) (V.val - 1)
      let T := D.val ⊗ₖ V.invᵀ
      let q := g.val * projection (D.val - 1) j k a * h.val
      T = 1 + N + (2⁻¹ : ℚ) • N ^ 2 ∧
        Function.Surjective q.mulVec ∧
        LinearMap.ker q.mulVecLin =
          LinearMap.range (h.inv * T * h.val - 1).mulVecLin
  tensor_inertia : ∀ {S U : Hall} {e : Edge S.A U.A} {s : S.Pt}
      (a : MarkedRay U e s.toRingHom)
      (X : ArithmeticSystem 2 U n) (Y : ArithmeticSystem 2 U (Fin 2))
      (D B : GL n ℚ) (V C : GL (Fin 2) ℚ)
      (_hx : GeneralLinearGroup.map ψ B * X.tr _ _ a.inertia =
        GeneralLinearGroup.map ψ D⁻¹ * GeneralLinearGroup.map ψ B)
      (_hy : GeneralLinearGroup.map ψ C * Y.tr _ _ a.inertia =
        GeneralLinearGroup.map ψ V⁻¹ * GeneralLinearGroup.map ψ C)
      (N : Matrix (n × Fin 2) (n × Fin 2) ℚ) (_cube : N ^ 3 = 0)
      (_forward : D.val ⊗ₖ V.invᵀ = 1 + N + (2⁻¹ : ℚ) • N ^ 2),
      let h := glTens (B, glDual C)
      let F := h⁻¹ * glTens (D, glDual V) * h
      let M := (X.tensor Y.dual).tr _ _ a.inertia
      M = GeneralLinearGroup.map ψ F⁻¹ ∧
        LinearMap.range (F.inv - 1).mulVecLin = LinearMap.range (F.val - 1).mulVecLin ∧
        ∀ T : Matrix (n × Fin 2) (n × Fin 2) ℚ, M.val = T.map ψ →
          h.val * T = (1 + (-1 : ℚ) • N + ((-1 : ℚ) ^ 2 / 2) • N ^ 2) * h.val
  ray_comparison : ∀
      (A : Matrix n n ℂ) (L : Matrix (Fin 2) (Fin 2) ℂ)
      (_hA : A * A = 0) (_hL : L * L = 0)
      (Q : Matrix n (n × Fin 2) ℂ) (_hq : Q * homLog A L = 0)
      (B : GL n ℂ) (C : GL (Fin 2) ℂ)
      (P : I → GL n ℂ) (R : I → GL (Fin 2) ℂ)
      (U : I → Matrix n n ℂ) (V : I → Matrix (Fin 2) (Fin 2) ℂ)
      (z w : I → ℂ) {l : Filter I}
      (_hp : ∀ᶠ i in l, B.val * (P i).val = (1 + z i • A) * U i)
      (_hr : ∀ᶠ i in l, C.val * (R i).val = (1 + w i • L) * V i)
      {U₀ : Matrix n n ℂ} {V₀ : Matrix (Fin 2) (Fin 2) ℂ} {d : ℂ}
      (_hu : Tendsto U l (𝓝 U₀)) (_hv : Tendsto V l (𝓝 V₀)) (_inv : IsUnit V₀)
      (_hd : Tendsto (fun i => z i - w i) l (𝓝 d)),
      Tendsto (fun i => Q * (B.val ⊗ₖ C.invᵀ) * ((P i).val ⊗ₖ (R i).invᵀ)) l
        (𝓝 (Q * (((1 + d • A) * U₀) ⊗ₖ (V₀⁻¹)ᵀ)))
  ray_turn : ∀
      (A : Matrix n n ℚ) (L : Matrix (Fin 2) (Fin 2) ℚ)
      {j k : Fin 2 → ℚ} {a : ℚ}
      (_sq : A ^ 2 = 0) (_basis : IsUnit (frame j k)) (_ha : a ≠ 0)
      (_hj : L *ᵥ j = 0) (_hk : L *ᵥ k = a • j)
      (g : Matrix n n ℚ) (h T : Matrix (n × Fin 2) (n × Fin 2) ℚ)
      {c : ℚ} (_hc : c ≠ 0)
      (_ht : h * T = (1 + c • homLog A L + (c ^ 2 / 2) • (homLog A L) ^ 2) * h),
      let q := g * projection A j k a * h
      q * T = q ∧ ∀ r : ℕ,
        (LinearMap.ker ((T.map (algebraMap ℚ ℂ) - 1) ^ r).mulVecLin).map
            (q.map (algebraMap ℚ ℂ)).mulVecLin ≤
          (LimitWeight.weight (A.map (algebraMap ℚ ℂ)).mulVecLin ((r : ℤ) - 1)).map
            (g.map (algebraMap ℚ ℂ)).mulVecLin

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
