import SectionConjecture.LogBound.PlaneAnchor.RotationWitnesses
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.FieldTheory.Separable

/-!
# A common eigenbasis of the Fermat rotations from one detecting functional

Let `Rx`, `Ry` be commuting complex matrices of finite order `d`, and let `c` be a linear
functional, in the C2 plan the evaluation at the vanishing cycle `δ` of a single node on the
Fermat fibre. Suppose that a vector `w` vanishes as soon as `c` vanishes on all its translates
`Rx ^ k * Ry ^ l *ᵥ w`. On the Fermat curve this follows from the graph argument: the translates
of `δ` generate the first homology (Davis–Pries–Wickelgren §4.1, oai-miner on #3672).

Then every joint eigenspace of `Rx` and `Ry` is a line on which `c` is nonzero. In a basis of
joint eigenvectors the rotations are diagonal with distinct pairs of characters, and the
functional `c` has no zero coordinate. If `T` fixes the kernel of `c`, preserves an invertible
form `J₀` together with the rotations, and is not the identity, then `T` has no zero off-diagonal
entry in this basis. These are the hypotheses of `Fermat.span_full`.

`rotation_witnesses_of_detect` is `rotation_witnesses` with this input in place of the Fermat
period formula. It needs neither the list of characters nor the periods of the eigenbasis.
Part of #2920 (Prefix piece III, the vertical span), C2 steps 6 and 10 on #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Routes

open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection
open Matrix Module Module.End

namespace FermatBasis

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A complex matrix of finite order acts semisimply. -/
theorem isSemisimple_of_pow_eq_one {d : ℕ} (hd : 0 < d) {A : Matrix n n ℂ} (h : A ^ d = 1) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' A) := by
  have hA : (Matrix.toLinAlgEquiv' A) ^ d = 1 := by rw [← map_pow, h, map_one]
  refine isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (n := d) (1 : ℂ) (by exact_mod_cast hd.ne')
      one_ne_zero).squarefree ?_
  simp [hA]

/-- A joint eigenvector of `Rx` and `Ry` is an eigenvector of every monomial in them. -/
theorem monomial_mulVec {Rx Ry : Matrix n n ℂ} {a b : ℂ} {w : n → ℂ}
    (hx : Rx *ᵥ w = a • w) (hy : Ry *ᵥ w = b • w) (k l : ℕ) :
    (Rx ^ k * Ry ^ l) *ᵥ w = (a ^ k * b ^ l) • w := by
  have pw : ∀ {A : Matrix n n ℂ} {z : ℂ}, A *ᵥ w = z • w → ∀ m : ℕ, A ^ m *ᵥ w = z ^ m • w := by
    intro A z h m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  rw [← mulVec_mulVec, pw hy l, mulVec_smul, pw hx k, smul_smul, mul_comm]

/-- Two rotations, a detecting functional and a twist fixing its kernel give a joint
eigenbasis with distinct characters, in which the twist has no zero off-diagonal entry. -/
theorem exists_fermat_basis {d : ℕ} (hd : 0 < d) (Rx Ry T J₀ : Matrix n n ℂ) (c : n → ℂ)
    (ox : Rx ^ d = 1) (oy : Ry ^ d = 1) (comm : Rx * Ry = Ry * Rx)
    (detect : ∀ w : n → ℂ, (∀ k l : ℕ, c ⬝ᵥ ((Rx ^ k * Ry ^ l) *ᵥ w) = 0) → w = 0)
    (unit : J₀.det ≠ 0)
    (pres : ∀ A ∈ ({Rx, Ry, T} : Set (Matrix n n ℂ)), A * J₀ * Aᵀ = J₀)
    (fix : ∀ w : n → ℂ, c ⬝ᵥ w = 0 → T *ᵥ w = w) (move : T ≠ 1) :
    ∃ (e : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ) (x y : n → ℂ),
      e Rx = diagonal x ∧ e Ry = diagonal y ∧ Function.Injective (fun i => (x i, y i)) ∧
      ∀ i j, i ≠ j → e T i j ≠ 0 := by
  classical
  -- The two rotations as a commuting family of semisimple endomorphisms.
  let F : Fin 2 → Module.End ℂ (n → ℂ) := ![Matrix.toLinAlgEquiv' Rx, Matrix.toLinAlgEquiv' Ry]
  have hss : ∀ i, (F i).IsSemisimple := by
    intro i
    fin_cases i
    · exact isSemisimple_of_pow_eq_one hd ox
    · exact isSemisimple_of_pow_eq_one hd oy
  have hc : Commute (Matrix.toLinAlgEquiv' Rx) (Matrix.toLinAlgEquiv' Ry) := by
    change _ * _ = _ * _
    rw [← map_mul, ← map_mul, comm]
  have hcomm : ∀ i j, Commute (F i) (F j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Commute.refl _
    · exact hc
    · exact hc.symm
    · exact Commute.refl _
  -- Joint eigenspaces.
  let E : (Fin 2 → ℂ) → Submodule ℂ (n → ℂ) := fun χ => ⨅ i, (F i).eigenspace (χ i)
  have hE : ∀ χ, ⨅ i, (F i).maxGenEigenspace (χ i) = E χ := fun χ =>
    iInf_congr fun i => (hss i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace (χ i)
  have memE : ∀ {χ w}, w ∈ E χ → Rx *ᵥ w = χ 0 • w ∧ Ry *ᵥ w = χ 1 • w := by
    intro χ w hw
    simp only [E, Submodule.mem_iInf, mem_eigenspace_iff] at hw
    exact ⟨hw 0, hw 1⟩
  have top : ⨆ χ, E χ = ⊤ := by
    rw [show (⨆ χ, E χ) = ⨆ χ : Fin 2 → ℂ, ⨅ i, (F i).maxGenEigenspace (χ i) by
      simp only [hE]]
    exact iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute F
      (fun i j _ => hcomm i j) fun i => iSup_maxGenEigenspace_eq_top (F i)
  have indep : iSupIndep E := by
    have h := independent_iInf_maxGenEigenspace_of_forall_mapsTo F
      fun i j φ => mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ
    simpa only [hE] using h
  have internal : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top indep top
  -- The functional is injective on each joint eigenspace.
  have zero : ∀ {χ w}, w ∈ E χ → c ⬝ᵥ w = 0 → w = 0 := by
    intro χ w hw h0
    obtain ⟨hx, hy⟩ := memE hw
    refine detect w fun k l => ?_
    rw [monomial_mulVec hx hy k l, dotProduct_smul, h0, smul_zero]
  let φ : (n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => c ⬝ᵥ w
      map_add' := dotProduct_add c
      map_smul' := fun r w => dotProduct_smul r c w }
  have small : ∀ χ, finrank ℂ (E χ) ≤ 1 := by
    intro χ
    have hinj : Function.Injective (φ.comp (E χ).subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      exact Subtype.ext (zero w.2 hw)
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  -- A basis of joint eigenvectors, indexed by `n`.
  let B := internal.collectedBasis fun χ => Module.finBasis ℂ (E χ)
  let σ := (Pi.basisFun ℂ n).indexEquiv B
  let q : Basis n ℂ (n → ℂ) := B.reindex σ.symm
  have memq : ∀ i, q i ∈ E (σ i).1 := by
    intro i
    simp only [q, Basis.reindex_apply, Equiv.symm_symm]
    exact internal.collectedBasis_mem _ _
  let x : n → ℂ := fun i => (σ i).1 0
  let y : n → ℂ := fun i => (σ i).1 1
  have hxq : ∀ i, Rx *ᵥ q i = x i • q i := fun i => (memE (memq i)).1
  have hyq : ∀ i, Ry *ᵥ q i = y i • q i := fun i => (memE (memq i)).2
  have sep : Function.Injective fun i => (x i, y i) := by
    intro i j hij
    simp only [Prod.mk.injEq] at hij
    have h1 : (σ i).1 = (σ j).1 := by
      funext k
      fin_cases k
      · exact hij.1
      · exact hij.2
    apply σ.injective
    revert h1
    generalize σ i = s₁
    generalize σ j = s₂
    intro h1
    obtain ⟨χ, a⟩ := s₁
    obtain ⟨χ', b⟩ := s₂
    simp only at h1
    subst h1
    rw [Sigma.mk.injEq]
    exact ⟨rfl, heq_of_eq (Fin.ext (by have := a.isLt; have := b.isLt; have := small χ; omega))⟩
  -- The functional in the new coordinates.
  let v : n → ℂ := fun i => c ⬝ᵥ q i
  have hv : ∀ i, v i ≠ 0 := fun i h => q.ne_zero i (zero (memq i) h)
  have hvrepr : ∀ w : n → ℂ, v ⬝ᵥ ⇑(q.repr w) = c ⬝ᵥ w := by
    intro w
    have h := congrArg φ (q.sum_repr w)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change ∑ i, v i * q.repr w i = φ w
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- The change of basis.
  let e : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ :=
    Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv q)
  have he : ∀ A, e A = LinearMap.toMatrix q q (Matrix.toLin' A) := fun _ => rfl
  have emul : ∀ A (w : n → ℂ), e A *ᵥ ⇑(q.repr w) = ⇑(q.repr (A *ᵥ w)) := by
    intro A w
    rw [he, LinearMap.toMatrix_mulVec_repr, Matrix.toLin'_apply]
  have ediag : ∀ {A : Matrix n n ℂ} {z : n → ℂ}, (∀ i, A *ᵥ q i = z i • q i) →
      e A = diagonal z := by
    intro A z hA
    ext i j
    rw [he, LinearMap.toMatrix_apply, Matrix.toLin'_apply, hA, map_smul, Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, diagonal_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  -- The form in the new coordinates.
  let Q' := q.toMatrix (Pi.basisFun ℂ n)
  let Q := (Pi.basisFun ℂ n).toMatrix q
  have hQ : Q * Q' = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hQ' : Q' * Q = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hconj : ∀ A, e A = Q' * A * Q := by
    intro A
    rw [he, ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := q)
      (b' := Pi.basisFun ℂ n) (c := q) (c' := Pi.basisFun ℂ n), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  let J := Q' * J₀ * Q'ᵀ
  have presJ : ∀ A ∈ ({Rx, Ry, T} : Set (Matrix n n ℂ)), e A * J * (e A)ᵀ = J := by
    intro A hA
    have hT : Q'ᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQ, transpose_one]
    calc e A * J * (e A)ᵀ = Q' * (A * ((Q * Q') * (J₀ * ((Q'ᵀ * Qᵀ) * (Aᵀ * Q'ᵀ))))) := by
          simp only [hconj, J, transpose_mul, Matrix.mul_assoc]
      _ = Q' * (A * J₀ * Aᵀ) * Q'ᵀ := by
          rw [hQ, hT]
          simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = J := by rw [pres A hA]
  have inv : ∀ {z : n → ℂ} {A : Matrix n n ℂ}, A ∈ ({Rx, Ry, T} : Set (Matrix n n ℂ)) →
      e A = diagonal z → ∀ i j, z i * z j * J i j = J i j := by
    intro z A hA hz i j
    have h := congrFun₂ (presJ A hA) i j
    rw [hz, diagonal_transpose, mul_diagonal, diagonal_mul] at h
    calc z i * z j * J i j = z i * J i j * z j := by ring
      _ = J i j := h
  have row : ∀ i, ∃ j, J i j ≠ 0 := by
    intro i
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    have hdet : Q'.det * Q.det = 1 := by rw [← det_mul, hQ', det_one]
    have hQ'0 : Q'.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have h0 : (Q' * J₀ * Q'ᵀ).det = 0 := det_eq_zero_of_row_eq_zero i h
    rw [det_mul, det_mul, det_transpose] at h0
    exact mul_ne_zero (mul_ne_zero hQ'0 unit) hQ'0 h0
  have fixJ : ∀ w : n → ℂ, v ⬝ᵥ w = 0 → e T *ᵥ w = w := by
    intro w hw
    have hrw : ⇑(q.repr (q.equivFun.symm w)) = w := by
      simpa only [Basis.equivFun_apply] using q.equivFun.apply_symm_apply w
    rw [← hrw] at hw ⊢
    rw [emul, fix _ (by rwa [hvrepr] at hw)]
  have moveJ : e T ≠ 1 := fun h => move (e.injective (by rw [h, map_one]))
  have ex := ediag hxq
  have ey := ediag hyq
  have hJ := Fermat.opposite x y sep J (inv (by simp) ex) (inv (by simp) ey) row v hv
  exact ⟨e, x, y, ex, ey, sep, fun i j hij =>
    RotationWitnesses.apply_ne_zero hv hJ (presJ T (by simp)) fixJ moveJ hij⟩

end FermatBasis

/-- `rotation_witnesses` with a detecting functional in place of the Fermat periods: the two
rotations have finite order and commute, the translates of the vanishing cycle detect every
class, and the twist preserves an invertible form with the rotations, fixes the kernel of the
vanishing cycle and is not the identity. The change of basis to the eigenbasis is part of the
conclusion. -/
theorem rotation_witnesses_of_detect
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
    (rx ry twist : Path t t) {d : ℕ} (hd : 0 < d)
    (ox : R rx ^ d = 1) (oy : R ry ^ d = 1) (comm : R rx * R ry = R ry * R rx)
    (c : n → ℂ)
    (detect : ∀ w : n → ℂ, (∀ k l : ℕ, c ⬝ᵥ ((R rx ^ k * R ry ^ l) *ᵥ w) = 0) → w = 0)
    (J₀ : Matrix n n ℂ) (unit : J₀.det ≠ 0)
    (pres : ∀ A ∈ ({R rx, R ry, R twist} : Set (Matrix n n ℂ)), A * J₀ * Aᵀ = J₀)
    (fix : ∀ w : n → ℂ, c ⬝ᵥ w = 0 → R twist *ᵥ w = w) (move : R twist ≠ 1) :
    ∃ (e' : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ) (x y : n → ℂ) (T : Matrix n n ℂ),
      (∀ p : Path (g (ι b)) (g (ι b)), ∃ q : Path (ι b) (ι b), FixedBase base q ∧
        M q = 1 ∧ (q.map g.continuous).Homotopic p) ∧
      (Function.Injective fun i => (x i, y i)) ∧
      (∀ i j, i ≠ j → T i j ≠ 0) ∧
      ∀ A ∈ ({diagonal x, diagonal y, T} : Set (Matrix n n ℂ)),
        ∃ q : Path (ι b) (ι b), FixedBase base q ∧
          (q.map g.continuous).Homotopic (.refl _) ∧ e' (M q) = A := by
  obtain ⟨eF, x, y, hx, hy, sep, nz⟩ := FermatBasis.exists_fermat_basis hd (R rx) (R ry)
    (R twist) J₀ c ox oy comm detect unit pres fix move
  -- A pair of loops lifts to a vertical loop whose matrix is read off in `X`.
  have key : ∀ (p : Path t t) (r : Path (g (ι b)) (g (ι b))),
      ∃ q : Path (ι b) (ι b), FixedBase base q ∧
        (q.map g.continuous).Homotopic r ∧ e (M q) = R p := by
    intro p r
    obtain ⟨w, hw, hr⟩ := both p r
    refine ⟨w.map ι.continuous, fun s => fixed (w s), ?_, transport w p hw⟩
    rw [Path.refl_symm] at hr
    exact hr.trans ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans r))
  refine ⟨e.trans eF, x, y, eF (R twist), fun p => ?_, sep, nz, ?_⟩
  · obtain ⟨q, hq, hqp, hM⟩ := key (.refl t) p
    exact ⟨q, hq, e.injective (by rw [hM, hR, map_one]), hqp⟩
  · rintro A (rfl | rfl | rfl)
    · obtain ⟨q, hq, hg, hM⟩ := key rx (.refl _)
      exact ⟨q, hq, hg, by rw [AlgEquiv.trans_apply, hM, hx]⟩
    · obtain ⟨q, hq, hg, hM⟩ := key ry (.refl _)
      exact ⟨q, hq, hg, by rw [AlgEquiv.trans_apply, hM, hy]⟩
    · obtain ⟨q, hq, hg, hM⟩ := key twist (.refl _)
      exact ⟨q, hq, hg, by rw [AlgEquiv.trans_apply, hM]⟩

end SectionConjecture.LogBound.PlaneAnchor.Routes
