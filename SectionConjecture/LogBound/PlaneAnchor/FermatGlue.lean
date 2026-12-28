import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy

/-!
# From marked transports to complex matrices

Prefix piece III, the glue between the topological inputs and
`rotation_witnesses_of_detect` (part of #2920). The Stiff transport of a Betti-stiff family
along a loop has the matrix `betti` in the basis of any marking (`tr_betti`). The single
twist and the graph lemma are stated on rational classes; `fix_map` and `detect_map` carry
them to the complex coordinates used by `FermatBasis`. Loop matrices of a good coefficient
system preserve its pairing, which gives the `pres` input (`loopMatrix_isom`, `conj_pres`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatGlue

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies IteratedPeriods
open Matrix

section Transport

variable [BettiMarkingLaws] {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [Fintype n]
  [DecidableEq n] {X : Cell (AlgebraicGeometry.SchFT H.A)} {i : ℤ}

omit [BettiMarkingLaws] in
private theorem remark_tr (hX : Etale.BettiStiff X) {s : H.Mark} {c : H.Pt} (ez : c = H.loc s)
    (δ : Path.Homotopic.Quotient (H.loc s) (H.loc s)) (v : X.HB (H.seat (H.loc s)) ℚ i) :
    Marking.remark ez (hX.tr ℚ i ((δ.cast rfl ez).map H.seat) v) =
      hX.tr ℚ i (δ.map H.seat) v := by
  subst ez
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- The Stiff transport along a loop of the base acts on a marked basis by the marked Betti
transport `betti` of the arithmetic system the marking defines. -/
theorem tr_betti (hX : Etale.BettiStiff X) (m : Marking H n X i) {R : ArithmeticSystem p H n}
    (hR : m.DefinesArithmeticTransport R) (s : H.Mark)
    (γ : Path.Homotopic.Quotient (H.loc s) (H.loc s)) (j : n) :
    hX.tr ℚ i (γ.map H.seat) (m.b s j) = ∑ k, (R.betti s s γ).val k j • m.b s k := by
  let e := H.covering.monodromy γ ⟨s, rfl⟩
  let Γ : Path.Homotopic.Quotient s e.val := H.covering.liftPathQuotient γ ⟨s, rfl⟩
  have ez : H.loc e.val = H.loc s := e.property
  have hm : Γ.map H.loc = γ.cast rfl ez := H.covering.map_liftPathQuotient γ ⟨s, rfl⟩
  have hb : R.betti s s γ = R.shift e.val s ez :=
    R.betti_lift s e.val s Γ γ ez (by rw [hm]; exact Path.Homotopic.Quotient.cast_heq rfl ez)
  rw [hb, ← hR.shift e.val s ez j, ← BettiMarkingLaws.move hX m Γ j,
    Path.Homotopic.Quotient.map_comp, hm]
  exact (remark_tr hX ez γ (m.b s j)).symm

/-- In coordinates: the transport of `∑ w j • b j` has coordinates `betti *ᵥ w`. -/
theorem tr_sum (hX : Etale.BettiStiff X) (m : Marking H n X i) {R : ArithmeticSystem p H n}
    (hR : m.DefinesArithmeticTransport R) (s : H.Mark)
    (γ : Path.Homotopic.Quotient (H.loc s) (H.loc s)) (w : n → ℚ) :
    hX.tr ℚ i (γ.map H.seat) (∑ j, w j • m.b s j) =
      ∑ k, ((R.betti s s γ).val *ᵥ w) k • m.b s k := by
  let T : X.HB (H.seat (H.loc s)) ℚ i ≃ₗ[ℚ] X.HB (H.seat (H.loc s)) ℚ i :=
    hX.tr ℚ i (γ.map H.seat)
  have hT : ∀ j, T (m.b s j) = ∑ k, (R.betti s s γ).val k j • m.b s k := tr_betti hX m hR s γ
  show T (∑ j, w j • m.b s j) = _
  rw [map_sum]
  simp_rw [map_smul, hT, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp [mulVec, dotProduct, mul_comm]

end Transport

section Glue

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A rational matrix that fixes the kernel of a rational covector fixes its complex kernel. -/
theorem fix_map (B : Matrix n n ℚ) (c : n → ℚ) (h : ∀ w : n → ℚ, c ⬝ᵥ w = 0 → B *ᵥ w = w) :
    ∀ w : n → ℂ, (fun j => (c j : ℂ)) ⬝ᵥ w = 0 → B.map (algebraMap ℚ ℂ) *ᵥ w = w := by
  obtain ⟨u, hu⟩ : ∃ u : n → ℚ, ∀ w : n → ℚ, B *ᵥ w - w = (c ⬝ᵥ w) • u := by
    by_cases hc : c = 0
    · refine ⟨0, fun w => ?_⟩
      rw [h w (by simp [hc]), sub_self, smul_zero]
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
      let e : n → ℚ := Pi.single j₀ (c j₀)⁻¹
      have hj : c j₀ ≠ 0 := hj₀
      have he : c ⬝ᵥ e = 1 := by simp [e, hj]
      refine ⟨B *ᵥ e - e, fun w => ?_⟩
      have h₀ := h (w - (c ⬝ᵥ w) • e) (by rw [dotProduct_sub, dotProduct_smul, he]; simp)
      rw [mulVec_sub, mulVec_smul] at h₀
      rw [smul_sub]
      linear_combination (norm := module) h₀
  have hB : B - 1 = vecMulVec u c := by
    ext k j
    calc (B - 1) k j = (B *ᵥ (Pi.single j 1 : n → ℚ) - Pi.single j 1 : n → ℚ) k := by
          simp [Matrix.sub_apply, Matrix.one_apply, Pi.single_apply]
      _ = ((c ⬝ᵥ (Pi.single j 1 : n → ℚ)) • u : n → ℚ) k := by rw [hu]
      _ = vecMulVec u c k j := by simp [vecMulVec_apply, mul_comm]
  intro w hw
  have hB' : B.map (algebraMap ℚ ℂ) =
      1 + vecMulVec (fun k => (u k : ℂ)) (fun j => (c j : ℂ)) := by
    ext k j
    have := congrFun (congrFun hB k) j
    rw [Matrix.sub_apply, vecMulVec_apply, sub_eq_iff_eq_add'] at this
    simp only [Matrix.map_apply, Matrix.add_apply, vecMulVec_apply, this, map_add, map_mul,
      Matrix.one_apply]
    split_ifs <;> simp
  rw [hB', add_mulVec, one_mulVec, vecMulVec_mulVec, hw]
  simp

/-- If rational covectors have no common zero but `0` over `ℚ`, they have none over `ℂ`. -/
theorem detect_map {κ : Type} (r : κ → n → ℚ)
    (h : ∀ w : n → ℚ, (∀ k, r k ⬝ᵥ w = 0) → w = 0) :
    ∀ w : n → ℂ, (∀ k, (fun j => (r k j : ℂ)) ⬝ᵥ w = 0) → w = 0 := by
  have key : ∀ (f : (n → ℚ) →ₗ[ℚ] ℚ) (v : n → ℚ), f v = v ⬝ᵥ fun j => f (Pi.single j 1) := by
    intro f v
    rw [LinearMap.pi_apply_eq_sum_univ f v, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul]
    congr 2
    funext i
    simp [Pi.single_apply, eq_comm]
  have span : Submodule.span ℚ (Set.range r) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    have hw := h (fun j => f (Pi.single j 1)) fun k => by
      rw [← key]
      exact hle (Submodule.subset_span ⟨k, rfl⟩)
    exact hf (LinearMap.ext fun v => by rw [key f v, hw, dotProduct_zero, LinearMap.zero_apply])
  intro w hw
  let φ : (n → ℚ) →ₗ[ℚ] ℂ :=
    { toFun := fun v => (fun j => (v j : ℂ)) ⬝ᵥ w
      map_add' := fun a b => by
        simp only [dotProduct, Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun q a => by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, RingHom.id_apply,
          Rat.smul_def, Finset.mul_sum, mul_assoc] }
  have hφ : ∀ v ∈ Submodule.span ℚ (Set.range r), φ v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hw k
    | zero => exact map_zero φ
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  funext j
  have := hφ (Pi.single j 1) (span ▸ Submodule.mem_top)
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct] at this
  rwa [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp),
    Pi.single_eq_same, Rat.cast_one, one_mul] at this

/-- Conjugation by an invertible matrix as an algebra automorphism. -/
def conjAlg (G : GL n ℂ) : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ where
  toFun A := G.val * A * G⁻¹.val
  invFun A := G⁻¹.val * A * G.val
  left_inv A := by
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  right_inv A := by
    simp only [← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_assoc, Units.mul_inv, mul_one]
  map_mul' A B := by
    simp only [mul_assoc]
    rw [← mul_assoc G⁻¹.val, Units.inv_mul, one_mul]
  map_add' A B := by rw [mul_add, add_mul]
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv]

@[simp] theorem conjAlg_apply (G : GL n ℂ) (A : Matrix n n ℂ) :
    conjAlg G A = G.val * A * G⁻¹.val := rfl

end Glue

section Pres

open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]

private theorem cancel_congr (A : GL n ℂ) {X Y : Matrix n n ℂ}
    (h : A.valᵀ * X * A.val = A.valᵀ * Y * A.val) : X = Y := by
  have key : ∀ Z : Matrix n n ℂ, Z = (A⁻¹).valᵀ * (A.valᵀ * Z * A.val) * (A⁻¹).val := by
    intro Z
    calc Z = (A.val * (A⁻¹).val)ᵀ * Z * (A.val * (A⁻¹).val) := by simp
      _ = _ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [key X, key Y, h]

/-- Shifts of a good coefficient system are isometries of its pairing. -/
theorem shift_isom (V : Coeff H n) (hV : V.Good) (s t : H.Mark) (e : H.loc s = H.loc t) :
    ((V.shift s t e).val.map (algebraMap ℚ ℂ))ᵀ * V.B.Q *
      (V.shift s t e).val.map (algebraMap ℚ ℂ) = V.B.Q := by
  have hP : (V.P t).val = (V.shift s t e).val.map (algebraMap ℚ ℂ) * (V.P s).val := by
    rw [hV.P_eq s t e]
    rfl
  have hev : H.eval t = H.eval s := by rw [Hall.eval, Hall.eval, e]
  have h := hV.pol t
  rw [hP, hev, ← hV.pol s, transpose_mul] at h
  refine cancel_congr (V.P s) ?_
  simpa only [Matrix.mul_assoc] using h

/-- Loop matrices of a good coefficient system are isometries of its pairing. -/
theorem loopMatrix_isom (V : Coeff H n) (hV : V.Good) (x : H.Mark)
    (q : Path (H.loc x) (H.loc x)) :
    (loopMatrix V.toArithmeticSystem x q)ᵀ * V.B.Q * loopMatrix V.toArithmeticSystem x q =
      V.B.Q :=
  shift_isom V hV _ x _

/-- Conjugating an isometry of `Q` by `G` preserves the form `G Q⁻¹ Gᵀ` in the shape used
by `FermatBasis`. -/
theorem conj_pres (Q : Matrix n n ℂ) (hQ : IsUnit Q) (G : GL n ℂ) (M : Matrix n n ℂ)
    (hM : Mᵀ * Q * M = Q) :
    conjAlg G M * (G.val * Q⁻¹ * G.valᵀ) * (conjAlg G M)ᵀ = G.val * Q⁻¹ * G.valᵀ := by
  have hQd : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have key : M * Q⁻¹ * Mᵀ = Q⁻¹ := by
    have h1 : (Q⁻¹ * Mᵀ * Q) * M = 1 := by
      rw [show Q⁻¹ * Mᵀ * Q * M = Q⁻¹ * (Mᵀ * Q * M) by simp only [Matrix.mul_assoc], hM,
        Matrix.nonsing_inv_mul Q hQd]
    have h2 : M * (Q⁻¹ * Mᵀ * Q) = 1 := mul_eq_one_comm.mp h1
    calc M * Q⁻¹ * Mᵀ = M * (Q⁻¹ * Mᵀ * Q) * Q⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQd, Matrix.mul_one]
      _ = Q⁻¹ := by rw [h2, Matrix.one_mul]
  have e1 : (G⁻¹).val * G.val = 1 := Units.inv_mul G
  have e2 : G.valᵀ * (G⁻¹).valᵀ = 1 := by rw [← transpose_mul, e1, transpose_one]
  simp only [conjAlg_apply, transpose_mul]
  calc _ = G.val * M * ((G⁻¹).val * G.val) * Q⁻¹ * (G.valᵀ * (G⁻¹).valᵀ) * Mᵀ * G.valᵀ := by
        simp only [Matrix.mul_assoc]
    _ = G.val * (M * Q⁻¹ * Mᵀ) * G.valᵀ := by
        rw [e1, e2]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [key]

/-- The conjugated form is nondegenerate. -/
theorem conj_form_det (Q : Matrix n n ℂ) (hQ : IsUnit Q) (G : GL n ℂ) :
    (G.val * Q⁻¹ * G.valᵀ).det ≠ 0 := by
  have hQd : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hG : G.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp G.isUnit).ne_zero
  rw [det_mul, det_mul, det_transpose]
  exact mul_ne_zero (mul_ne_zero hG (Matrix.isUnit_nonsing_inv_det Q hQd).ne_zero) hG

end Pres

end SectionConjecture.LogBound.PlaneAnchor.FermatGlue
