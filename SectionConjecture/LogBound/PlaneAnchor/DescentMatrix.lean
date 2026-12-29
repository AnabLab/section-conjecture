import SectionConjecture.LogBound.PlaneAnchor.AdaptedCollapse

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops

open Module Matrix OAI.NumberTheory.Transcendence Betti

/-- Changing the source basis of a collapse matrix by `m` keeps the zero waist rows,
reads the coordinates of `m k` in `c` on the other rows and keeps the image. -/
private theorem collapse_change {V W G B κ : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B] [Fintype κ] [DecidableEq κ]
    {φ : V →ₗ[ℚ] W} {b : Basis (G ⊕ B ⊕ G) ℚ W} {c : Basis (B ⊕ G) ℚ V}
    (h : LinearMap.toMatrix c b φ = collapseRows G B) (m : Basis κ ℚ V) (p : G → ℤ) :
    let A := LinearMap.toMatrix m b φ
    Function.Injective A.mulVec ∧
      LinearMap.range A.mulVecLin = LinearMap.ker (logRows B p).mulVecLin ∧
      (∀ i k, A (.inl i) k = 0) ∧
      ∀ t k, A (.inr t) k = c.repr (m k) t := by
  intro A
  set M := LinearMap.toMatrix m c LinearMap.id with hMdef
  have hA : A = Matrix.fromRows 0 M := by
    rw [show A = LinearMap.toMatrix m b (φ ∘ₗ LinearMap.id) from rfl,
      LinearMap.toMatrix_comp m c b, h, collapseRows, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
  have hM (v : κ → ℚ) : M *ᵥ v = c.equivFun (m.equivFun.symm v) := by
    have hv := LinearMap.toMatrix_mulVec_repr m c LinearMap.id (m.equivFun.symm v)
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply, LinearMap.id_apply,
      ← Basis.equivFun_apply] at hv
    exact hv
  have hinj : Function.Injective M.mulVec := by
    intro v w hvw
    simp only [hM] at hvw
    exact m.equivFun.symm.injective (c.equivFun.injective hvw)
  have hsurj : Function.Surjective M.mulVecLin := by
    intro w
    refine ⟨m.equivFun (c.equivFun.symm w), ?_⟩
    rw [Matrix.mulVecLin_apply, hM, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  have hcol : A.mulVecLin = (collapseRows G B).mulVecLin ∘ₗ M.mulVecLin := by
    rw [← Matrix.mulVecLin_mul, hA, collapseRows, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w hvw
    apply hinj
    have := congrArg (fun x => fun t => x (Sum.inr t)) hvw
    simpa [hA, Matrix.fromRows_mulVec] using this
  · rw [hcol, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
    exact (logRows_spec (J := B) p).2.2
  · intro i k
    rw [hA, Matrix.fromRows_apply_inl, Matrix.zero_apply]
  · intro t k
    rw [hA, Matrix.fromRows_apply_inr, hMdef, LinearMap.toMatrix_apply, LinearMap.id_apply]

/-- Read the geometric collapse in the given central marking, which need
not be the basis descended from the smooth marking. -/
theorem Descent.matrix_spec {X Y G B κ : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B] [Fintype κ] [DecidableEq κ]
    {f : C(Y, X)} {b : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ Y 1)}
    (D : Descent f b) (m : Basis κ ℚ (cohom ℚ X 1)) (p : G → ℤ) :
    let A := LinearMap.toMatrix m b (pullH ℚ f 1)
    Function.Injective A.mulVec ∧
      LinearMap.range A.mulVecLin = LinearMap.ker (logRows B p).mulVecLin ∧
      (∀ i k, A (.inl i) k = 0) ∧
      ∀ t k, A (.inr t) k = D.c.repr (m k) t :=
  collapse_change (D.spec p).1 m p

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops
