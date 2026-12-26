import SectionConjecture.LogBound.PlaneAnchor.FermatSpan
import SectionConjecture.LogBound.PlaneAnchor.VerticalFibre
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Dual
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Tensor
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TensorMonodromy

/-!
# Spanning the tensor monodromy by vertical loops at one mark

On a punctured plane chart, let `D` be the plane coefficient and `L` the Legendre coefficient.
Suppose that three vertical loops with null-homotopic Legendre projections act on `D` by two
rotations and a twist, and that every loop in the Legendre parameter space lifts to a vertical
loop acting trivially on `D`. Then the matrices of vertical loops on `D ⊗ L^∨` at the given mark
span the whole matrix algebra. This is step 10 (C2.10) of the C2 plan on issue #2721.

The plane matrices of the vertical loops that act trivially on `L^∨` form a multiplicatively
closed set containing the identity, so they span by `Fermat.span_full`. Following each such loop
by a lift of a Legendre loop realizes every Kronecker product of a plane matrix and a Legendre
response by one vertical loop, and `kron_full` finishes the proof.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection
open Matrix

namespace FibreSpanRotations

variable {J H : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- The constant loop has trivial matrix. -/
theorem loopMatrix_refl (V : ArithmeticSystem 2 J n) (x : J.Mark) :
    loopMatrix V x (.refl _) = 1 := by
  unfold loopMatrix
  rw [Path.Homotopic.Quotient.mk_refl, V.betti_refl, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The matrix of a concatenation is the product of the matrices in the reverse order. -/
theorem loopMatrix_trans (V : ArithmeticSystem 2 J n) (x : J.Mark)
    (p q : Path (J.loc x) (J.loc x)) :
    loopMatrix V x (p.trans q) = loopMatrix V x q * loopMatrix V x p := by
  unfold loopMatrix
  rw [Path.Homotopic.Quotient.mk_trans, V.betti_trans, Units.val_mul, Matrix.map_mul]

/-- A concatenation of loops with fixed base point has fixed base point. -/
theorem fixedBase_trans {b : Hom J H} {x : J.Pt} {p q : Path x x}
    (hp : FixedBase b.pt p) (hq : FixedBase b.pt q) : FixedBase b.pt (p.trans q) := by
  intro t
  rw [Path.trans_apply]
  split
  · exact hp _
  · exact hq _

/-- The plane matrices of vertical loops acting trivially on a second system `W` span the matrix
algebra, once they contain two rotations and a twist in a common eigenbasis. -/
theorem span_plane {m : Type} [DecidableEq m] [Fintype m] (b : Hom J H)
    (V : ArithmeticSystem 2 J n) (W : ArithmeticSystem 2 J m) (s : J.Mark)
    (e : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ)
    (x y : n → ℂ) (sep : Function.Injective fun i => (x i, y i))
    (T : Matrix n n ℂ) (nz : ∀ i j, i ≠ j → T i j ≠ 0)
    (plane : ∀ A ∈ ({diagonal x, diagonal y, T} : Set (Matrix n n ℂ)),
      ∃ q : Path (J.loc s) (J.loc s), FixedBase b.pt q ∧ loopMatrix W s q = 1 ∧
        e (loopMatrix V s q) = A) :
    Submodule.span ℂ (loopMatrix V s '' {q | FixedBase b.pt q ∧ loopMatrix W s q = 1}) = ⊤ := by
  set Q := {q : Path (J.loc s) (J.loc s) | FixedBase b.pt q ∧ loopMatrix W s q = 1}
  have mem : ∀ A ∈ ({diagonal x, diagonal y, T} : Set (Matrix n n ℂ)),
      A ∈ e '' (loopMatrix V s '' Q) := by
    intro A hA
    obtain ⟨q, hq, hW, rfl⟩ := plane A hA
    exact ⟨_, ⟨q, ⟨hq, hW⟩, rfl⟩, rfl⟩
  have full : Submodule.span ℂ (e '' (loopMatrix V s '' Q)) = ⊤ := by
    refine Fermat.span_full _ ?_ ?_ x y (mem _ (by simp)) (mem _ (by simp)) sep T
      (mem _ (by simp)) nz
    · exact ⟨1, ⟨.refl _, ⟨fun _ => rfl, loopMatrix_refl W s⟩, loopMatrix_refl V s⟩, map_one e⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨_, ⟨q.trans p, ⟨fixedBase_trans hq.1 hp.1, ?_⟩, loopMatrix_trans V s q p⟩,
        map_mul e _ _⟩
      rw [loopMatrix_trans, hp.2, hq.2, one_mul]
  have h : (Submodule.span ℂ (loopMatrix V s '' Q)).map e.toLinearEquiv.toLinearMap = ⊤ := by
    rw [Submodule.map_span]
    exact full
  exact (Submodule.map_eq_top_iff (e := e.toLinearEquiv)).mp h

end FibreSpanRotations

/-- Two rotations and a twist in a common eigenbasis, together with
independent Legendre loops, give the vertical span needed on a cover. -/
theorem fibre_span_of_rotations {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ n : Type} [DecidableEq n] [Fintype n]
    {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F) (D : Coeff P.star.U.H n) (L : Coeff P.star.U.H (Fin 2))
    (s : P.star.U.H.Mark) {Y : Type} [TopologicalSpace Y] (g : C(P.star.U.H.Pt, Y))
    (leg : MonodromySpan g L.dual.toArithmeticSystem s)
    (lift : ∀ p : Path (g (P.star.U.H.loc s)) (g (P.star.U.H.loc s)),
      ∃ q : Path (P.star.U.H.loc s) (P.star.U.H.loc s), FixedBase P.base.pt q ∧
        loopMatrix D.toArithmeticSystem s q = 1 ∧ (q.map g.continuous).Homotopic p)
    (e : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ)
    (x y : n → ℂ) (sep : Function.Injective fun i => (x i, y i))
    (T : Matrix n n ℂ) (nz : ∀ i j, i ≠ j → T i j ≠ 0)
    (plane : ∀ A ∈ ({diagonal x, diagonal y, T} : Set (Matrix n n ℂ)),
      ∃ q : Path (P.star.U.H.loc s) (P.star.U.H.loc s), FixedBase P.base.pt q ∧
        (q.map g.continuous).Homotopic (.refl _) ∧ e (loopMatrix D.toArithmeticSystem s q) = A) :
    ∃ t, FibreSpan P.base (D.tensor L.dual).toArithmeticSystem t := by
  obtain ⟨R, hR, hres⟩ := leg
  -- Loops with null-homotopic Legendre projection act trivially on the Legendre factor.
  have one : R (.refl _) = 1 := by
    rw [← hres (.refl _) (.refl _) (.refl _), FibreSpanRotations.loopMatrix_refl]
  have hD := FibreSpanRotations.span_plane P.base D.toArithmeticSystem L.dual.toArithmeticSystem
    s e x y sep T nz fun A hA => by
      obtain ⟨q, hq, hg, hA⟩ := plane A hA
      exact ⟨q, hq, (hres q _ hg).trans one, hA⟩
  rw [Set.image_eq_range] at hD
  refine ⟨s, kron_full hD hR _ ?_⟩
  -- One vertical loop realizes each pair of a plane matrix and a Legendre response.
  rintro ⟨q, hq, hq1⟩ p
  obtain ⟨r, hr, hr1, hrp⟩ := lift p
  have h1 : loopMatrix D.toArithmeticSystem s (q.trans r) =
      loopMatrix D.toArithmeticSystem s q := by
    rw [FibreSpanRotations.loopMatrix_trans, hr1, one_mul]
  have h2 : loopMatrix L.dual.toArithmeticSystem s (q.trans r) = R p := by
    rw [FibreSpanRotations.loopMatrix_trans, hq1, mul_one, hres r p hrp]
  refine Submodule.subset_span ⟨q.trans r, FibreSpanRotations.fixedBase_trans hq hr, ?_⟩
  rw [Coeff.tensor_toArithmeticSystem, loopMatrix_tensor, h1, h2]

end SectionConjecture.LogBound.PlaneAnchor
