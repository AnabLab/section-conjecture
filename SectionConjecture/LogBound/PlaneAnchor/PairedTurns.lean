import SectionConjecture.LogBound.PlaneAnchor.PencilBoundary
import SectionConjecture.LogBound.PlaneAnchor.NilpotentFactor

/-!
# Matching periods on the full face to one marked ray

For trperiod, Lemma `lem:gen`, compare the local loop basis with the given
ray at positive time. Cancellation only uses a smooth period matrix. Thus the
limit in the adapted basis is determined before its rank is known.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open scoped Topology unitInterval

local notation "φ" => algebraMap ℚ ℂ

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {n : Type} [Fintype n] [DecidableEq n]

/-- Local loops at a point of the face and their companions on the zero
section. The reference periods are read at both ends of a single turn.
The local basis need not be the one used to define the ray. -/
structure PairedTurns (P : PlaneChart S z f) (V : Panel 2 P.star.U.H n)
    (x : P.Y.Pt) (N : Matrix n n ℚ) (l : I → ℂ) (A : I → Matrix n n ℂ) where
  D : Matrix n n ℚ
  square : D * D = 0
  R : GL n ℚ
  C : GL n ℚ
  W : P.Y.Pt → Matrix n n ℂ
  W₀ : I → Matrix n n ℂ
  matchFace : Tendsto W₀ (𝓝[>] 0) (𝓝 (W x))
  sheets : ∀ᶠ y in 𝓝 x, ContinuousAt W y ∧
    ∀ v, Puiseux.q v = y (P.p (MvPolynomial.X none)) →
      ∃ t, ∃ B : Matrix n n ℂ, P.star.loc.pt (P.star.U.H.loc t) = y ∧
        R.val.map φ * (V.P t).val = W y + v • B ∧
        W y + (v + 1) • B = (1 + D.map φ) * (R.val.map φ * (V.P t).val)
  sectionTurn : ∀ᶠ i in 𝓝[>] (0 : I), ∃ B : Matrix n n ℂ,
    let T := W₀ i + l i • B
    let T' := W₀ i + (l i + 1) • B
    T' = (1 + D.map φ) * T ∧ C.val.map φ * T = A i ∧
      C.val.map φ * T' = (1 + N.map φ) * A i

namespace PairedTurns

variable {V : Panel 2 P.star.U.H n} {x : P.Y.Pt}
    {N : Matrix n n ℚ} {l : I → ℂ} {A : I → Matrix n n ℂ}
    (d : P.PairedTurns V x N l A)

omit [Current] [Finite ι] [Finite τ] in
private theorem intertwines (unit : ∀ i, IsUnit (A i)) :
    d.C.val.map φ * d.D.map φ = N.map φ * d.C.val.map φ := by
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  obtain ⟨i, B, h, e, e'⟩ := d.sectionTurn.exists
  let T := d.W₀ i + l i • B
  have u : IsUnit T := isUnit_of_mul_isUnit_right (show IsUnit (d.C.val.map φ * T) from
    (show d.C.val.map φ * T = A i from e).symm ▸ unit i)
  apply u.mul_right_cancel
  rw [Matrix.mul_assoc, Matrix.mul_assoc, show d.C.val.map φ * T = A i from e]
  rw [h, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, e, Matrix.add_mul,
    Matrix.one_mul] at e'
  exact add_left_cancel e'

omit [Current] [Finite ι] [Finite τ] in
/-- Untwist the ray with the prescribed logarithm in its original basis. -/
theorem limit (square : N * N = 0) :
    Tendsto (fun i => (1 - l i • N.map φ) * A i) (𝓝[>] 0)
      (𝓝 (d.C.val.map φ * d.W x)) := by
  have sq : N.map φ * N.map φ = 0 := by
    rw [← Matrix.map_mul, square, Matrix.map_zero _ (map_zero _)]
  apply (tendsto_const_nhds.mul d.matchFace).congr'
  filter_upwards [d.sectionTurn] with i hi
  obtain ⟨B, -, e, e'⟩ := hi
  rw [Matrix.mul_add, Matrix.mul_smul] at e e'
  have h := (factor_of_turn sq e.symm rfl e').2
  have inv : (1 - l i • N.map φ) * (1 + l i • N.map φ) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, sq, smul_zero, smul_zero, add_zero, add_sub_cancel_right]
  rw [h, ← Matrix.mul_assoc, inv]
  exact (Matrix.one_mul _).symm

omit [Current] [Finite ι] [Finite τ] in
/-- The transported regular part works on the entire local logarithmic cover. -/
theorem expansion (unit : ∀ i, IsUnit (A i)) :
    ∃ (B : GL n ℚ) (W : P.Y.Pt → Matrix n n ℂ), W x = d.C.val.map φ * d.W x ∧
      ∀ᶠ y in 𝓝 x, ContinuousAt W y ∧
        ∀ v, Puiseux.q v = y (P.p (MvPolynomial.X none)) →
          ∃ t, P.star.loc.pt (P.star.U.H.loc t) = y ∧
            B.val.map φ * (V.P t).val = (1 + v • N.map φ) * W y := by
  have sq : d.D.map φ * d.D.map φ = 0 := by
    rw [← Matrix.map_mul, d.square, Matrix.map_zero _ (map_zero _)]
  refine ⟨d.C * d.R, fun y => d.C.val.map φ * d.W y, rfl, ?_⟩
  filter_upwards [d.sheets] with y hy
  refine ⟨continuousAt_const.mul hy.1, fun v hv => ?_⟩
  obtain ⟨t, B, ht, he, ht'⟩ := hy.2 v hv
  refine ⟨t, ht, ?_⟩
  rw [Units.val_mul, Matrix.map_mul, Matrix.mul_assoc, (factor_of_turn sq he rfl ht').2,
    ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, d.intertwines unit,
    Matrix.add_mul (1 : Matrix n n ℂ), Matrix.one_mul, Matrix.smul_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_assoc]

omit [Current] [Finite ι] [Finite τ] in
/-- Equality of limits makes the transported value independent of the
free coordinates. One ray above each base point suffices. -/
theorem boundary {V : Panel 2 P.star.U.H n} {N : Matrix n n ℚ} (square : N * N = 0)
    (l : S.H.Mark → I → ℂ) (A : S.H.Mark → I → Matrix n n ℂ)
    (same : ∀ s t, S.H.loc s = S.H.loc t → l s = l t ∧ A s = A t)
    (unit : ∀ s i, IsUnit (A s i))
    (pairs : ∀ (s : S.H.Mark) (x : P.Y.Pt), x (P.p (MvPolynomial.X none)) = 0 →
      P.x.pt x = S.H.loc s → Nonempty (P.PairedTurns V x N (l s) (A s))) :
    ∃ U : S.H.Pt → Matrix n n ℂ, P.Boundary V N U ∧
      ∀ s, Tendsto (fun i => (1 - l s i • N.map φ) * A s i)
        (𝓝[>] (0 : I)) (𝓝 (U (S.H.loc s))) := by
  obtain ⟨j, hj, hz, -⟩ := P.sectionAt 0
  choose s hs using S.H.surjective
  have atBase (x : S.H.Pt) : P.x.pt (j.pt x) = S.H.loc (s x) := by
    rw [hs]
    exact DFunLike.congr_fun (congrArg Hom.pt hj) x
  have time (x : S.H.Pt) : j.pt x (P.p (MvPolynomial.X none)) = 0 :=
    (congrArg x.toRingHom hz).trans (map_zero _)
  let d := fun x => Classical.choice (pairs (s x) (j.pt x) (time x) (atBase x))
  let U := fun x => (d x).C.val.map φ * (d x).W (j.pt x)
  have lim (t : S.H.Mark) : Tendsto (fun i => (1 - l t i • N.map φ) * A t i)
      (𝓝[>] (0 : I)) (𝓝 (U (S.H.loc t))) := by
    obtain ⟨hl, ha⟩ := same t (s (S.H.loc t)) (hs _).symm
    simp only [hl, ha]
    exact (d _).limit square
  refine ⟨U, ⟨square, ?_⟩, lim⟩
  intro x hx
  obtain ⟨p⟩ := pairs (s (P.x.pt x)) x hx (hs _).symm
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  have h := lim (s (P.x.pt x))
  rw [hs] at h
  rw [← tendsto_nhds_unique (p.limit square) h]
  exact p.expansion (unit _)

end PairedTurns

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
