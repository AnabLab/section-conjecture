import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight

/-!
# Weights on the coinvariants of Hom from a rank-two degeneration

Represent each column by the pair `(f(j), f(k))`, where `N_L j = 0` and
`N_L k = a • j`. The projection uses a rational choice of `k`, with no
equivariance requirement. The monodromy weight filtration on Hom is
centered at zero. Its image on the quotient has steps in degrees 0, 1, 2.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitWeight

open Matrix Function
open OAI.NumberTheory.Transcendence.MumfordTate.Spec

variable {m n : Type*} [Fintype m]

section

variable [DecidableEq m] {N : Matrix m m ℂ} {q : Matrix n m ℂ}

/-- After projection killing the image of `N`, only the terms of `mw` with
range exponent zero contribute. This does not require nilpotence. -/
theorem map_mw_eq_map_ker (h : q * N = 0) (i : ℤ) :
    (mw N i).map q.mulVecLin =
      (LinearMap.ker (N ^ (i + 1).toNat).mulVecLin).map q.mulVecLin := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    refine mw_le.mpr ?_
    intro j k hjk x hx
    cases j with
    | zero =>
      refine ⟨_, ?_, rfl⟩
      change N ^ (i + 1).toNat *ᵥ (N ^ 0 *ᵥ x) = 0
      rw [show (i + 1).toNat = (i + 1).toNat - (k + 1) + (k + 1) by omega,
        pow_add, ← mulVec_mulVec, hx, mulVec_zero]
    | succ j =>
      change q *ᵥ (N ^ (j + 1) *ᵥ x) ∈
        (LinearMap.ker (N ^ (i + 1).toNat).mulVecLin).map q.mulVecLin
      rw [pow_succ', mulVec_mulVec, ← Matrix.mul_assoc, h, Matrix.zero_mul, zero_mulVec]
      exact zero_mem _
  · apply Submodule.map_mono
    intro x hx
    change N ^ (i + 1).toNat *ᵥ x = 0 at hx
    cases he : (i + 1).toNat with
    | zero =>
      simp [he] at hx
      rw [hx]
      exact zero_mem _
    | succ k =>
      rw [he] at hx
      simpa using (mem_mw (N := N) (a := i) (j := 0) (k := k) (v := x)
        (by omega) (by simpa using hx))

end

variable {𝕜 : Type*} [Field 𝕜] {N : Matrix m m 𝕜} {q : Matrix n m 𝕜}
  {A : Module.End 𝕜 (n → 𝕜)} {a : 𝕜}

/-- The two evaluations in the given marking, with the actual logarithm
and the full coinvariant projection. -/
structure Columns (N : Matrix m m 𝕜) (q : Matrix n m 𝕜)
    (A : Module.End 𝕜 (n → 𝕜)) (a : 𝕜) where
  pair : (m → 𝕜) ≃ₗ[𝕜] ((n → 𝕜) × (n → 𝕜))
  ne : a ≠ 0
  sq (u) : A (A u) = 0
  log (x) : pair (N *ᵥ x) = (A (pair x).1, A (pair x).2 - a • (pair x).1)
  proj (x) : q *ᵥ x = (pair x).1 + a⁻¹ • A (pair x).2

namespace Columns

variable (d : Columns N q A a)

include d

theorem onto : Surjective q.mulVec := by
  intro u
  exact ⟨d.pair.symm (u, 0), by simp [d.proj]⟩

theorem kill : q * N = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [← mulVec_mulVec, d.proj, d.log, zero_mulVec]
  simp [d.sq, smul_smul, d.ne]

theorem ker_eq_range : LinearMap.ker q.mulVecLin = LinearMap.range N.mulVecLin := by
  ext x
  constructor
  · intro hx
    change q *ᵥ x = 0 at hx
    rw [d.proj] at hx
    refine ⟨d.pair.symm (-(a⁻¹ • (d.pair x).2), 0), d.pair.injective ?_⟩
    rw [mulVecLin_apply, d.log, LinearEquiv.apply_symm_apply]
    exact Prod.ext (by simp [eq_neg_of_add_eq_zero_left hx]) (by simp [smul_smul, d.ne])
  · rintro ⟨z, rfl⟩
    change q *ᵥ (N *ᵥ z) = 0
    rw [mulVec_mulVec, d.kill, zero_mulVec]

/-- On Hom into the invariant subspace, projection is evaluation at `j`. -/
theorem central (x : m → 𝕜) (h : (d.pair x).2 ∈ LinearMap.ker A) :
    q *ᵥ x = (d.pair x).1 := by
  rw [d.proj, LinearMap.mem_ker.mp h, smul_zero, add_zero]

variable [DecidableEq m]

theorem square (x : m → 𝕜) :
    d.pair (N ^ 2 *ᵥ x) = (0, -((2 : 𝕜) • a • A (q *ᵥ x))) := by
  rw [pow_two, ← mulVec_mulVec, d.log, d.log, d.proj]
  simp [d.sq, two_smul, sub_eq_add_neg]

theorem cube : N ^ 3 = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  apply d.pair.injective
  rw [pow_succ, ← mulVec_mulVec, d.square, mulVec_mulVec, d.kill]
  simp

variable [CharZero 𝕜]

omit [DecidableEq m] in
/-- The image of the invariant part of Hom is the weight-zero step. -/
theorem map_ker :
    (LinearMap.ker N.mulVecLin).map q.mulVecLin = LinearMap.range A := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change N *ᵥ x = 0 at hx
    have e := congrArg Prod.snd (d.log x).symm
    rw [hx, map_zero] at e
    have h : A (d.pair x).2 = a • (d.pair x).1 := sub_eq_zero.mp e
    have h' : a⁻¹ • A (d.pair x).2 = (d.pair x).1 := by
      rw [h, inv_smul_smul₀ d.ne]
    refine ⟨a⁻¹ • (d.pair x).2 + a⁻¹ • (d.pair x).2, ?_⟩
    rw [mulVecLin_apply, d.proj, map_add, map_smul, h']
  · rintro ⟨z, rfl⟩
    let w := (2 : 𝕜)⁻¹ • z
    refine ⟨d.pair.symm (A w, a • w), ?_, ?_⟩
    · apply d.pair.injective
      rw [mulVecLin_apply, d.log, LinearEquiv.apply_symm_apply]
      simp [d.sq]
    · rw [mulVecLin_apply, d.proj, LinearEquiv.apply_symm_apply]
      change A w + a⁻¹ • A (a • w) = A z
      rw [map_smul A a w, inv_smul_smul₀ d.ne, ← two_smul 𝕜]
      unfold w
      rw [map_smul, smul_inv_smul₀ two_ne_zero]

/-- The next kernel projects onto the invariant part of the plane factor. -/
theorem map_ker_square :
    (LinearMap.ker (N ^ 2).mulVecLin).map q.mulVecLin = LinearMap.ker A := by
  have test (x : m → 𝕜) : N ^ 2 *ᵥ x = 0 ↔ A (q *ᵥ x) = 0 := by
    rw [← d.pair.injective.eq_iff, d.square, map_zero]
    simp [d.ne]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (test x).mp hx
  · intro hy
    obtain ⟨x, rfl⟩ := d.onto y
    exact ⟨x, (test x).mpr hy, rfl⟩

end Columns

/-- In the coordinates of the quotient the weights agree with those of
the limit of the weight-one factor. -/
def weight (A : Module.End 𝕜 (n → 𝕜)) (i : ℤ) : Submodule 𝕜 (n → 𝕜) :=
  if i < 0 then ⊥ else if i = 0 then LinearMap.range A
  else if i = 1 then LinearMap.ker A else ⊤

/-- For either weight-one factor, `mw` must be shifted by one. -/
theorem mw_weight_one [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (sq : A ^ 2 = 0)
    (i : ℤ) : mw A (i - 1) = weight A.mulVecLin i := by
  unfold weight
  split_ifs with h h0 h1
  · refine bot_unique (mw_le.mpr ?_)
    intro j k hjk x _
    rw [pow_eq_zero_of_le (by omega : 2 ≤ j) sq, zero_mulVec]
    exact zero_mem _
  · subst i
    apply le_antisymm
    · refine mw_le.mpr ?_
      intro j k hjk x _
      cases j with
      | zero => omega
      | succ j =>
        refine ⟨A ^ j *ᵥ x, ?_⟩
        rw [mulVecLin_apply, mulVec_mulVec, ← pow_succ']
    · rintro _ ⟨x, rfl⟩
      simpa using (mem_mw (N := A) (j := 1) (k := 0) (a := 0 - 1) (v := x)
        (by decide) (by rw [mulVec_mulVec, ← pow_add, sq, zero_mulVec]))
  · subst i
    apply le_antisymm
    · refine mw_le.mpr ?_
      intro j k hjk x hx
      change A *ᵥ (A ^ j *ᵥ x) = 0
      cases j with
      | zero =>
        have hk : k = 0 := by omega
        simpa [hk] using hx
      | succ j =>
        rw [mulVec_mulVec, ← pow_succ', pow_eq_zero_of_le (by omega : 2 ≤ j + 1 + 1) sq,
          zero_mulVec]
    · intro x hx
      change A *ᵥ x = 0 at hx
      simpa using (mem_mw (N := A) (j := 0) (k := 0) (a := 1 - 1) (v := x)
        (by decide) (by simpa using hx))
  · apply top_unique
    intro x _
    simpa using (mem_mw (N := A) (j := 0) (k := 1) (a := i - 1) (v := x)
      (by omega) (by rw [sq, zero_mulVec]))

section

variable [DecidableEq m] {N : Matrix m m ℂ} {q : Matrix n m ℂ}
  {A : Module.End ℂ (n → ℂ)} {a : ℂ}

/-- Exact image of the monodromy weight filtration. Its forward inclusion
is the weight hypothesis for the turn in the quotient coordinates. -/
theorem Columns.map_mw (d : Columns N q A a) (i : ℤ) :
    (mw N i).map q.mulVecLin = weight A i := by
  rw [map_mw_eq_map_ker d.kill]
  unfold weight
  split_ifs with h h0 h1
  · rw [show (i + 1).toNat = 0 by omega]
    simp
  · subst i
    simpa using d.map_ker
  · subst i
    exact d.map_ker_square
  · rw [pow_eq_zero_of_le (by omega : 3 ≤ (i + 1).toNat) d.cube]
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := d.onto y
    exact ⟨x, by simp, rfl⟩

/-- The same identity in any chosen Betti frame on the quotient. -/
theorem Columns.map_mw_mul [Fintype n] {y : Type*} (d : Columns N q A a)
    (g : Matrix y n ℂ) (i : ℤ) :
    (mw N i).map (g * q).mulVecLin = (weight A i).map g.mulVecLin := by
  rw [mulVecLin_mul, Submodule.map_comp, d.map_mw]

end

end SectionConjecture.LogBound.PlaneAnchor.LimitWeight
