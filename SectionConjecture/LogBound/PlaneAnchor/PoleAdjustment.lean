import SectionConjecture.LogBound.PlaneAnchor.PoleMoments

/-! # Correction of numerators preserving a central face

Here V is the module of allowed numerators, res is the residue at the
finite pole divisor, and S is the family of degree d−2 test numerators.
The pole formula and trace zero are inputs. Correction needs no division
in the base ring except by units.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Polynomial Matrix

variable {A : Type*} [CommRing A] {V : Type*} [AddCommGroup V] [Module A V]
    {f : A[X]} {u : AdjoinRoot f} {n : ℕ}

/-- All d−1 correction residues are independent on the central fibre,
even over a base ring with zero divisors. -/
theorem poleTerm_independent (hf : f.Monic)
    (hu : AdjoinRoot.mk f (derivative f) * u = 1) (hn : n + 1 = f.natDegree) :
    LinearIndependent A (fun i : Fin n => poleTerm f u i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  suffices c = 0 by simp [this]
  apply Matrix.mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (poleMatrix_unit hf hu hn))
  rw [← poleMoments_sum, hc, mulVec_zero]
  funext i
  simp [poleMoments]

/-- A relation among test numerators and residue-free numerators has
zero coefficient on every test numerator. -/
theorem drop_corrections (hf : f.Monic)
    (hu : AdjoinRoot.mk f (derivative f) * u = 1) (hn : n + 1 = f.natDegree)
    (res : V →ₗ[A] AdjoinRoot f) (S : Fin n → V)
    (hs : ∀ j, res (S j) = poleTerm f u j.val)
    {c : Fin n → A} {b : V} (hb : res b = 0) (he : res ((∑ j, c j • S j) + b) = 0) :
    ∀ j, c j = 0 := by
  simp only [map_add, hb, add_zero, map_sum, map_smul, hs] at he
  have hi := poleTerm_independent hf hu hn
  rw [Fintype.linearIndependent_iff] at hi
  exact hi c he

/-- Simultaneous correction on the module of allowed numerators. On a
face where the measured traces vanish, every correction is a multiple
of the face parameter. -/
theorem correct_numerators (hf : f.Monic)
    (hu : AdjoinRoot.mk f (derivative f) * u = 1) (hn : n + 1 = f.natDegree)
    (res : V →ₗ[A] AdjoinRoot f) (h0 : ∀ b, Algebra.trace A (AdjoinRoot f) (res b) = 0)
    (S : Fin n → V) (hs : ∀ j, res (S j) = poleTerm f u j.val) :
    ∃ T : V →ₗ[A] V, (∀ b, res (T b) = 0) ∧ (∀ b, res b = 0 → T b = b) ∧
      (∀ j, T (S j) = 0) ∧
      ∀ (w : A) (b : V), (∀ i, w ∣ poleMoments f 1 n (res b) i) →
        ∃ v : V, T b - b = w • v := by
  let L : V →ₗ[A] (Fin n → A) :=
    { toFun := fun b => poleMoments f 1 n (res b)
      map_add' := by intros; ext; simp [poleMoments, mul_add]
      map_smul' := by intros; ext; simp [poleMoments] }
  let c := (poleMatrix f u 1 n)⁻¹.mulVecLin.comp L
  let T : V →ₗ[A] V := LinearMap.id - (Fintype.linearCombination A S).comp c
  have ht (b : V) : T b = b - ∑ j, c b j • S j := rfl
  have hz (b : V) : res (T b) = 0 := by
    simp only [ht, map_sub, map_sum, map_smul, hs, sub_eq_zero]
    exact (pole_correction hf hu hn (res b) (h0 b)).1
  refine ⟨T, hz, ?_, ?_, ?_⟩
  · intro b hb
    have hl : L b = 0 := by ext; simp [L, poleMoments, hb]
    have hc : c b = 0 := by simp [c, hl]
    simp [ht, hc]
  · intro j
    have hL : L (S j) = (poleMatrix f u 1 n) *ᵥ (Pi.single j 1) := by
      rw [mulVec_single_one]
      funext i
      change poleMoments f 1 n (res (S j)) i = _
      rw [hs]
      rfl
    have hc : c (S j) = Pi.single j 1 := by
      change (poleMatrix f u 1 n)⁻¹ *ᵥ L (S j) = _
      rw [hL, mulVec_mulVec, nonsing_inv_mul _ (poleMatrix_unit hf hu hn), one_mulVec]
    change S j - Fintype.linearCombination A S (c (S j)) = 0
    rw [hc, Fintype.linearCombination_apply_single, one_smul, sub_self]
  · intro w b hw
    have hc : ∀ i, w ∣ c b i := (pole_correction hf hu hn (res b) (h0 b)).2 w hw
    choose a ha using hc
    refine ⟨-∑ i, a i • S i, ?_⟩
    simp only [ht, ha, mul_smul, smul_neg, Finset.smul_sum]
    abel

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
