import SectionConjecture.Phase2.ProductTheorem.RegularSequence

/-!
# Counting functions of polynomials in a box, modulo an ideal

Step 2 of the proof of the product theorem used in §8 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `08-cut.tex`, `eq:cut-product-threshold`). It replaces the multihomogeneous
Bézout estimate `eq:cut-bezout`.

`box w T` is the space of polynomials of degree at most `T * w i` in each variable `X i`, and
`hilb w J T` is the dimension of its image modulo `J`. If `g` has degrees at most `w` and is a
nonzerodivisor modulo `J`, the function of an ideal containing `J` and `g` is at most the
difference of two consecutive values of that of `J`. For a regular sequence of length `c` in the
local ring at a prime this gives the bound `exists_ideal_hilb_le`.
-/

open MvPolynomial

namespace SectionConjecture.Phase2.ProductTheorem

variable {k ι : Type*} [Field k] [Finite ι] (w : ι → ℕ)

/-- The exponents at most `T * w i` in each variable. -/
def boxSet (T : ℕ) : Set (ι →₀ ℕ) := {a | ∀ i, a i ≤ T * w i}

variable (k) in
/-- The polynomials of degree at most `T * w i` in each variable `X i`. -/
noncomputable def box (T : ℕ) : Submodule k (MvPolynomial ι k) := restrictSupport k (boxSet w T)

/-- The set of exponents of a box is finite. -/
theorem finite_boxSet (T : ℕ) : (boxSet w T).Finite := by
  let f : boxSet w T → ∀ i, Fin (T * w i + 1) := fun a i => ⟨a.1 i, Nat.lt_succ_of_le (a.2 i)⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective f fun a b hab => ?_)
  ext i
  exact Fin.val_eq_of_eq (congrFun hab i)

instance (T : ℕ) : Module.Finite k (box k w T) :=
  have := (finite_boxSet w T).to_subtype
  Module.Finite.of_basis (basisRestrictSupport k (boxSet w T))

/-- The box has dimension at most `∏ i, (T * w i + 1)`. -/
theorem finrank_box_le [Fintype ι] (T : ℕ) :
    Module.finrank k (box k w T) ≤ ∏ i, (T * w i + 1) := by
  classical
  have := (finite_boxSet w T).fintype
  rw [box, Module.finrank_eq_card_basis (basisRestrictSupport k (boxSet w T))]
  let f : boxSet w T → ∀ i, Fin (T * w i + 1) := fun a i => ⟨a.1 i, Nat.lt_succ_of_le (a.2 i)⟩
  have hf : Function.Injective f := by
    intro a b hab
    ext i
    exact Fin.val_eq_of_eq (congrFun hab i)
  simpa using Fintype.card_le_of_injective f hf

omit [Finite ι] in
theorem box_mono {S T : ℕ} (h : S ≤ T) : box k w S ≤ box k w T :=
  restrictSupport_mono k fun _ ha i => (ha i).trans (Nat.mul_le_mul_right _ h)

omit [Finite ι] in
theorem mul_mem_box {S T : ℕ} {f g : MvPolynomial ι k} (hf : f ∈ box k w S)
    (hg : g ∈ box k w T) : f * g ∈ box k w (S + T) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [box, box, ← restrictSupport_add] at h
  refine restrictSupport_mono k ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩ i
  rw [add_mul]
  exact add_le_add (ha i) (hb i)

omit [Finite ι] in
theorem prod_mem_box {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι k) (T : κ → ℕ)
    (h : ∀ j ∈ s, f j ∈ box k w (T j)) : ∏ j ∈ s, f j ∈ box k w (∑ j ∈ s, T j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine (mem_restrictSupport_iff (R := k)).mpr fun a ha i => ?_
    have : a = 0 := by
      by_contra hne
      exact mem_support_iff.mp ha (by simp [coeff_one, Ne.symm hne])
    simp [this]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_box w (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Finite ι] in
theorem pow_mem_box {f : MvPolynomial ι k} {T : ℕ} (h : f ∈ box k w T) (n : ℕ) :
    f ^ n ∈ box k w (n * T) := by
  simpa using prod_mem_box w (Finset.range n) (fun _ => f) (fun _ => T) fun _ _ => h

/-- The image of the box in the quotient by an ideal. -/
noncomputable def boxMod (J : Ideal (MvPolynomial ι k)) (T : ℕ) :
    Submodule k (MvPolynomial ι k ⧸ J) :=
  (box k w T).map (Ideal.Quotient.mkₐ k J).toLinearMap

instance (J : Ideal (MvPolynomial ι k)) (T : ℕ) : Module.Finite k (boxMod w J T) := by
  unfold boxMod
  infer_instance

/-- The dimension of the space of polynomials in the box, modulo an ideal. -/
noncomputable def hilb (J : Ideal (MvPolynomial ι k)) (T : ℕ) : ℕ :=
  Module.finrank k (boxMod w J T)

/-- `hilb` is monotone in the size of the box. -/
theorem hilb_mono (J : Ideal (MvPolynomial ι k)) {S T : ℕ} (h : S ≤ T) :
    hilb w J S ≤ hilb w J T :=
  Submodule.finrank_mono (Submodule.map_mono (box_mono w h))

/-- `hilb` is at most the dimension bound `∏ i, (T * w i + 1)` of the box. -/
theorem hilb_le [Fintype ι] (J : Ideal (MvPolynomial ι k)) (T : ℕ) :
    hilb w J T ≤ ∏ i, (T * w i + 1) :=
  (Submodule.finrank_map_le _ _).trans (finrank_box_le w T)

/-- Adding an equation `g` of degrees at most `w` that is a nonzerodivisor modulo `J`. -/
theorem hilb_add_le {J J' : Ideal (MvPolynomial ι k)} (hJ : J ≤ J') {g : MvPolynomial ι k}
    (hg : g ∈ box k w 1) (hgJ : g ∈ J') (hreg : ∀ x, g * x ∈ J → x ∈ J) (T : ℕ) :
    hilb w J' (T + 1) + hilb w J T ≤ hilb w J (T + 1) := by
  let φ : (MvPolynomial ι k ⧸ J) →ₗ[k] (MvPolynomial ι k ⧸ J') :=
    (Ideal.Quotient.factorₐ k hJ).toLinearMap
  let ψ := φ.domRestrict (boxMod w J (T + 1))
  have hr : LinearMap.range ψ = boxMod w J' (T + 1) := by
    rw [LinearMap.range_domRestrict, boxMod, boxMod, ← Submodule.map_comp]
    congr 1
  have hmul : ∀ x ∈ boxMod w J T, Ideal.Quotient.mk J g * x ∈ boxMod w J (T + 1) := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨g * f, ?_, ?_⟩
    · rw [add_comm]
      exact mul_mem_box w hg hf
    · simp
  let μ : boxMod w J T →ₗ[k] LinearMap.ker ψ :=
    ((LinearMap.mulLeft k (Ideal.Quotient.mk J g)).restrict hmul).codRestrict _ (by
      intro x
      refine LinearMap.mem_ker.mpr ?_
      change φ (Ideal.Quotient.mk J g * x.1) = 0
      change (Ideal.Quotient.factorₐ k hJ) (Ideal.Quotient.mk J g * x.1) = 0
      rw [map_mul]
      have : (Ideal.Quotient.factorₐ k hJ) (Ideal.Quotient.mk J g) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hgJ
      rw [this, zero_mul])
  have hμ : Function.Injective μ := by
    refine (injective_iff_map_eq_zero μ).mpr fun x hx => ?_
    have hx0 : Ideal.Quotient.mk J g * x.1 = 0 :=
      congrArg (fun y : LinearMap.ker ψ => y.1.1) hx
    apply Subtype.ext
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x.1
    rw [← hf, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx0
    rw [← hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hreg f hx0)
  have h1 := LinearMap.finrank_le_finrank_of_injective hμ
  have h2 := ψ.finrank_range_add_finrank_ker
  rw [hr] at h2
  unfold hilb
  omega

/-- The summed form of `hilb_add_le`. -/
theorem mul_hilb_le {J J' : Ideal (MvPolynomial ι k)} (hJ : J ≤ J') {g : MvPolynomial ι k}
    (hg : g ∈ box k w 1) (hgJ : g ∈ J') (hreg : ∀ x, g * x ∈ J → x ∈ J) (T : ℕ) :
    T * hilb w J' T ≤ hilb w J (2 * T) := by
  have (n : ℕ) : n * hilb w J' T + hilb w J T ≤ hilb w J (T + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hilb_add_le w hJ hg hgJ hreg (T + n)
      have h2 := hilb_mono w J' (show T ≤ T + n + 1 by omega)
      rw [add_mul, one_mul, ← add_assoc T n 1]
      omega
  have := this T
  rw [two_mul]
  omega

/-- Let `p` be a prime minimal over the ideal of a linear space `V` of polynomials of degrees at
most `w`. There is an ideal, contained in each ideal that contains `V` and is saturated with
respect to the complement of `p`, whose counting function has order `n - ht p` in `T`. -/
theorem exists_ideal_hilb_le [Fintype ι] [Infinite k] (V : Submodule k (MvPolynomial ι k))
    (hV : V ≤ box k w 1) (p : Ideal (MvPolynomial ι k)) [p.IsPrime]
    (hp : (Ideal.span (V : Set (MvPolynomial ι k))).IsMinimalPrime p) {c : ℕ}
    (hc : p.height = c) :
    ∃ J : Ideal (MvPolynomial ι k),
      (∀ M : Ideal (MvPolynomial ι k), (V : Set (MvPolynomial ι k)) ⊆ M →
        (∀ s f, s ∉ p → s * f ∈ M → f ∈ M) → J ≤ M) ∧
      ∀ T, T ^ c * hilb w J T ≤ ∏ i, (2 ^ c * T * w i + 1) := by
  obtain ⟨gs, hlen, hgV, hreg⟩ := exists_isRegular V p hp hc
  let L := Localization.AtPrime p
  let J (i : ℕ) : Ideal (MvPolynomial ι k) :=
    (Ideal.ofList ((gs.take i).map (algebraMap _ L))).comap (algebraMap _ L)
  have hstep (i : ℕ) (hi : i ≤ c) (T : ℕ) :
      T ^ i * hilb w (J i) T ≤ hilb w (J 0) (2 ^ i * T) := by
    induction i generalizing T with
    | zero => simp
    | succ i ih =>
      have hi' : i < gs.length := by omega
      have hle : J i ≤ J (i + 1) := by
        refine Ideal.comap_mono (Ideal.span_mono ?_)
        intro x hx
        rw [Set.mem_ofPred_eq] at hx ⊢
        rw [List.take_succ_eq_append_getElem hi', List.map_append]
        exact List.mem_append_left _ hx
      have hmem : gs[i] ∈ J (i + 1) := by
        change algebraMap _ L gs[i] ∈ Ideal.ofList _
        refine Ideal.subset_span ?_
        rw [Set.mem_ofPred_eq, List.take_succ_eq_append_getElem hi', List.map_append]
        exact List.mem_append_right _ (by simp)
      have h := mul_hilb_le w hle (hV (hgV _ (List.getElem_mem hi'))) hmem (fun x hx => by
        have h0 := hreg.regular_mod_prev i (by simpa using hi')
        rw [← List.map_take, smul_eq_mul, Ideal.mul_top] at h0
        have h1 : (gs.map (algebraMap _ L))[i]'(by simpa using hi') •
            (Submodule.Quotient.mk (algebraMap _ L x) :
              L ⧸ Ideal.ofList ((gs.take i).map (algebraMap _ L))) = 0 := by
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, List.getElem_map,
            smul_eq_mul, ← map_mul]
          exact hx
        have h2 := h0 (h1.trans (smul_zero _).symm)
        exact (Submodule.Quotient.mk_eq_zero
          (Ideal.ofList ((gs.take i).map (algebraMap _ L)))).mp h2) T
      calc T ^ (i + 1) * hilb w (J (i + 1)) T = T ^ i * (T * hilb w (J (i + 1)) T) := by ring
        _ ≤ (2 * T) ^ i * hilb w (J i) (2 * T) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) i) h
        _ ≤ hilb w (J 0) (2 ^ i * (2 * T)) := ih (by omega) (2 * T)
        _ = _ := by congr 1; ring
  refine ⟨J c, fun M hVM hM f hf => ?_, fun T => (hstep c le_rfl T).trans (hilb_le w _ _)⟩
  have hf' : algebraMap _ L f ∈ M.map (algebraMap _ L) := by
    refine Ideal.span_le.mpr ?_ hf
    rintro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact Ideal.mem_map_of_mem _ (hVM (hgV g (List.mem_of_mem_take hg)))
  obtain ⟨s, hs, hsf⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl L M f).mp hf'
  exact hM s f hs hsf

end SectionConjecture.Phase2.ProductTheorem
