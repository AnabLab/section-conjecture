import Mathlib

/-!
# Independent conjugates from a cocycle

For the surface group calculation in §5, take a free-group cocycle with the
coordinate vectors as its values on generators. After projection it vanishes
on the relator and has sum zero along a transversal. Averaging then puts every
value in the rational span of the values on the normal subgroup. Restricting
to that subgroup gives a homomorphism, so we can clear denominators and detect
independence in its integral abelianization.
-/

namespace SectionConjecture.Standard

/-- The action of a group on a module over its group algebra, on the multiplicatively
written additive group of the module. -/
private noncomputable def groupRingAut (G W : Type*) [Group G] [AddCommGroup W]
    [Module (MonoidAlgebra ℚ G) W] : G →* MulAut (Multiplicative W) :=
  let : DistribMulAction G W := DistribMulAction.compHom W (MonoidAlgebra.of ℚ G)
  (MulAutMultiplicative W).symm.toMonoidHom.comp (DistribMulAction.toAddAut G W)

/-- The free-group cocycle with the coordinate vectors as its prescribed values on the
generators. It is the first coordinate of the homomorphism to a semidirect product
specified by these values and the given quotient homomorphism. -/
theorem exists_freeGroup_cocycle {ι G : Type*} [DecidableEq ι] [Group G]
    (π : FreeGroup ι →* G) :
    ∃ d : FreeGroup ι → (ι → MonoidAlgebra ℚ G),
      (∀ x y, d (x * y) = d x + (MonoidAlgebra.of ℚ G (π x)) • d y) ∧
      ∀ i, d (FreeGroup.of i) = Pi.single i 1 := by
  let W := ι → MonoidAlgebra ℚ G
  let ρ := groupRingAut G W
  let a (i : ι) : Multiplicative W ⋊[ρ] G :=
    ⟨Multiplicative.ofAdd (Pi.single i 1), π (FreeGroup.of i)⟩
  let u := FreeGroup.lift a
  have hr (x : FreeGroup ι) : (u x).right = π x := by
    change (SemidirectProduct.rightHom.comp u) x = π x
    exact (FreeGroup.lift_unique (SemidirectProduct.rightHom.comp u) (fun i ↦
      by simp [u, a, SemidirectProduct.rightHom])).trans
      (FreeGroup.lift_unique π (fun _ ↦ rfl)).symm
  refine ⟨fun x ↦ (u x).left.toAdd, fun x y ↦ ?_, fun i ↦ ?_⟩
  · change (u (x * y)).left.toAdd = _
    rw [map_mul u, SemidirectProduct.mul_left, hr]
    rfl
  · simp [u, a]

/-- A free-group cocycle through a presented group descends if it vanishes on the
defining relators. The associated homomorphism to the semidirect product kills the
normal closure of the relators. -/
theorem exists_presentedGroup_cocycle {ι G W : Type*} [Group G] [AddCommGroup W]
    [Module (MonoidAlgebra ℚ G) W] (rels : Set (FreeGroup ι)) (φ : PresentedGroup rels →* G)
    (d : FreeGroup ι → W)
    (hd : ∀ x y, d (x * y) = d x +
      (MonoidAlgebra.of ℚ G (φ (PresentedGroup.mk rels x))) • d y)
    (hrels : ∀ r ∈ rels, d r = 0) :
    ∃ c : PresentedGroup rels → W,
      (∀ x y, c (x * y) = c x + (MonoidAlgebra.of ℚ G (φ x)) • c y) ∧
      ∀ t, c (PresentedGroup.mk rels t) = d t := by
  let ρ := groupRingAut G W
  let u : FreeGroup ι →* Multiplicative W ⋊[ρ] G :=
    { toFun := fun x ↦ ⟨Multiplicative.ofAdd (d x), φ (PresentedGroup.mk rels x)⟩
      map_one' := by
        have h := hd 1 1
        simp only [mul_one, map_one, one_smul, left_eq_add] at h
        exact SemidirectProduct.ext h (by simp)
      map_mul' := fun x y ↦ SemidirectProduct.ext (hd x y) (by simp) }
  have hker : Subgroup.normalClosure rels ≤ u.ker := by
    apply Subgroup.normalClosure_le_normal
    intro r hr
    apply MonoidHom.mem_ker.mpr
    refine SemidirectProduct.ext (hrels r hr) ?_
    change φ (PresentedGroup.mk rels r) = 1
    rw [PresentedGroup.one_of_mem hr, map_one]
  let v : PresentedGroup rels →* Multiplicative W ⋊[ρ] G := QuotientGroup.lift _ u hker
  have hvr (x : PresentedGroup rels) : (v x).right = φ x := by
    obtain ⟨t, rfl⟩ := PresentedGroup.mk_surjective rels x
    rfl
  refine ⟨fun x ↦ (v x).left.toAdd, fun x y ↦ ?_, fun _ ↦ rfl⟩
  change (v (x * y)).left.toAdd = _
  rw [map_mul v, SemidirectProduct.mul_left, hvr]
  rfl

/-- After killing the sum of the cocycle values along a transversal, its restriction
to the subgroup spans every value of the cocycle. This accounts for one of the two
regular summands removed in the surface group calculation of draft §5. -/
theorem mem_span_restriction_of_sum_eq_zero {Γ : Type} [Group Γ]
    (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)] (m : ℕ)
    (d : Γ → (Fin m → MonoidAlgebra ℚ (Γ ⧸ N)))
    (hd : ∀ x y, d (x * y) = d x + MonoidAlgebra.of ℚ (Γ ⧸ N) (QuotientGroup.mk' N x) • d y)
    (hs : ∑ q : Γ ⧸ N, d (Quotient.out q) = 0) (x : Γ) :
    d x ∈ Submodule.span ℚ (Set.range fun n : N ↦ d n.val) := by
  classical
  let G := Γ ⧸ N
  let π := QuotientGroup.mk' N
  let s : G → Γ := Quotient.out
  have hπ (q : G) : π (s q) = q := Quotient.out_eq q
  let U := Submodule.span ℚ (Set.range fun n : N ↦ d n.val)
  have hy (y : Γ) : d y - d (s (π y)) ∈ U := by
    let n := y * (s (π y))⁻¹
    have hn : π n = 1 := by unfold n; rw [map_mul, map_inv, hπ, mul_inv_cancel]
    have h : n ∈ N := (QuotientGroup.eq_one_iff _).mp hn
    have he := hd n (s (π y))
    rw [show n * s (π y) = y from inv_mul_cancel_right _ _, hn, map_one, one_smul] at he
    rw [he, add_sub_cancel_right]
    exact Submodule.subset_span ⟨⟨n, h⟩, rfl⟩
  have hsum : ∑ q : G, (d (x * s q) - d (s (π (x * s q)))) ∈ U :=
    U.sum_mem fun q _ ↦ hy (x * s q)
  have hzero : ∑ q : G, d (s (π x * q)) = 0 :=
    (Equiv.sum_comp (Equiv.mulLeft (π x)) (fun q ↦ d (s q))).trans hs
  change ∑ q : G, d (s q) = 0 at hs
  simp only [map_mul, hπ, Finset.sum_sub_distrib, hzero, sub_zero, hd, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, hs, smul_zero, add_zero] at hsum
  have hcard : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul := U.smul_mem (Fintype.card G : ℚ)⁻¹ hsum
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hcard] at hmul
  exact hmul

/-- A quotient of the universal cocycle which vanishes in sum along a transversal
spans its target already on the normal subgroup. -/
theorem span_restriction_eq_top {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]
    (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)] (m : ℕ)
    (d : Γ → (Fin m → MonoidAlgebra ℚ (Γ ⧸ N)))
    (hd : ∀ x y, d (x * y) = d x + MonoidAlgebra.of ℚ (Γ ⧸ N) (QuotientGroup.mk' N x) • d y)
    (hs : ∑ q : Γ ⧸ N, d (Quotient.out q) = 0)
    (P : (ι → MonoidAlgebra ℚ (Γ ⧸ N)) →ₗ[MonoidAlgebra ℚ (Γ ⧸ N)]
      (Fin m → MonoidAlgebra ℚ (Γ ⧸ N)))
    (hP : Function.Surjective P)
    (hgen : ∀ i, ∃ x, d x = P (Pi.single i 1)) :
    Submodule.span ℚ (Set.range fun n : N ↦ d n.val) = ⊤ := by
  classical
  let U := Submodule.span ℚ (Set.range fun n : N ↦ d n.val)
  have hu : ∀ x, d x ∈ U := mem_span_restriction_of_sum_eq_zero N m d hd hs
  have hsmul (x : Γ) (r : MonoidAlgebra ℚ (Γ ⧸ N)) : r • d x ∈ U := by
    induction r using MonoidAlgebra.induction_on with
    | of q =>
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N q
      have h := U.sub_mem (hu (y * x)) (hu y)
      rwa [hd, add_sub_cancel_left] at h
    | add a b ha hb => rw [add_smul]; exact U.add_mem ha hb
    | smul a b hb => rw [smul_assoc]; exact U.smul_mem a hb
  refine eq_top_iff.mpr fun w _ ↦ ?_
  obtain ⟨v, rfl⟩ := hP w
  rw [← Finset.univ_sum_single v, map_sum]
  refine U.sum_mem fun i _ ↦ ?_
  obtain ⟨x, hx⟩ := hgen i
  have hi : Pi.single i (v i) = v i • (Pi.single i 1 : ι → MonoidAlgebra ℚ (Γ ⧸ N)) := by
    ext1 j
    by_cases h : j = i <;> simp [h]
  rw [hi, map_smul, ← hx]
  exact hsmul x _

private theorem exists_denominator_smul_mem_range {A V : Type*} [AddGroup A] [AddCommGroup V]
    [Module ℚ V] (f : A →+ V) {v : V} (hv : v ∈ Submodule.span ℚ (Set.range f)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ x : A, f x = (n : ℚ) • v := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    exact ⟨1, one_ne_zero, x, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨n, hn, x, hx⟩ := hv
    obtain ⟨m, hm, y, hy⟩ := hw
    refine ⟨n * m, mul_ne_zero hn hm, m • x + n • y, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hx, hy, ← Nat.cast_smul_eq_nsmul ℚ,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul, Nat.cast_mul, smul_add, mul_comm (m : ℚ)]
  | smul a v _ hv =>
    obtain ⟨n, hn, x, hx⟩ := hv
    refine ⟨n * a.den, mul_ne_zero hn a.den_nz, a.num • x, ?_⟩
    have hden : (a.den : ℚ) * a = a.num := by
      calc
        _ = (a.den : ℚ) * ((a.num : ℚ) / (a.den : ℚ)) :=
          congrArg (fun q : ℚ ↦ (a.den : ℚ) * q) a.num_div_den.symm
        _ = _ := by rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast a.den_nz)]
    rw [map_zsmul, hx, ← Int.cast_smul_eq_zsmul ℚ, Nat.cast_mul, smul_smul, smul_smul,
      mul_comm (a.num : ℚ), mul_assoc, hden]

/-- A cocycle spanning the rational regular coordinates on the normal subgroup
detects integrally independent conjugates in its abelianization. This is the
lattice step of the Chevalley–Weil formula used in draft §5, `splitglobal.tex`. -/
theorem exists_independent_conjugates_of_cocycle {Γ : Type*} [Group Γ]
    (N : Subgroup Γ) [N.Normal] (m : ℕ) (d : Γ → (Fin m → MonoidAlgebra ℚ (Γ ⧸ N)))
    (hd : ∀ x y, d (x * y) =
      d x + (MonoidAlgebra.of ℚ (Γ ⧸ N) (QuotientGroup.mk' N x)) • d y)
    (hs : Submodule.span ℚ (Set.range fun n : N ↦ d n.val) = ⊤) :
    ∃ x : Fin m → N, LinearIndependent ℤ fun i : Fin m × (Γ ⧸ N) ↦
      Additive.ofMul (Abelianization.of (MulAut.conjNormal (Quotient.out i.2) (x i.1))) := by
  classical
  let G := Γ ⧸ N
  let R := MonoidAlgebra ℚ G
  let π := QuotientGroup.mk' N
  let ρ := MonoidAlgebra.of ℚ G
  have hN (x : N) : ρ (π x.val) = 1 := by
    rw [show π x.val = 1 from (QuotientGroup.eq_one_iff _).mpr x.property, map_one]
  have hmul (x y : N) : d (x * y).val = d x.val + d y.val := by
    change d (x.val * y.val) = _
    rw [hd, hN x, one_smul]
  let e : N →* Multiplicative (Fin m → R) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (d x.val)
      map_one' := by
        have h := hmul 1 1
        rw [mul_one] at h
        change d (1 : N).val = 0
        exact (add_left_cancel ((add_zero _).trans h)).symm
      map_mul' := hmul }
  let f : Additive N →+ (Fin m → R) := MonoidHom.toAdditiveLeft e
  have hsp (i : Fin m) : Pi.single i (1 : R) ∈ Submodule.span ℚ (Set.range f) := by
    change Pi.single i (1 : R) ∈ Submodule.span ℚ (Set.range fun n : N ↦ d n.val)
    rw [hs]
    exact Submodule.mem_top
  choose n hn x hx using fun i ↦ exists_denominator_smul_mem_range f (hsp i)
  have hx' (i : Fin m) : d (x i).toMul.val = (n i : ℚ) • Pi.single i (1 : R) := hx i
  have hconj (r : Γ) (y : N) : d (MulAut.conjNormal r y).val = ρ (π r) • d y.val := by
    have h : r * y.val = (MulAut.conjNormal r y).val * r := by
      rw [MulAut.conjNormal_apply, mul_assoc (r * y.val), inv_mul_cancel, mul_one]
    have he := (hd r y.val).symm.trans ((congrArg d h).trans (hd _ _))
    rw [hN (MulAut.conjNormal r y), one_smul, add_comm (d r)] at he
    exact add_right_cancel he.symm
  let b : Additive (Abelianization N) →+ (Fin m → R) :=
    MonoidHom.toAdditiveLeft (Abelianization.lift e)
  let c : (Fin m → R) →ₗ[ℤ] (Fin m × G → ℚ) :=
    { toFun := fun v i ↦ (v i.1).coeff i.2
      map_add' := by intro v w; funext i; rfl
      map_smul' := by intro a v; funext i; rfl }
  let F := c.comp b.toIntLinearMap
  refine ⟨fun i ↦ (x i).toMul, LinearIndependent.of_comp F ?_⟩
  have hcoeff : (F ∘ fun i : Fin m × G ↦
      Additive.ofMul (Abelianization.of (MulAut.conjNormal (Quotient.out i.2) (x i.1).toMul))) =
      fun i : Fin m × G ↦ Pi.single i (n i.1 : ℚ) := by
    funext i j
    change (d (MulAut.conjNormal (Quotient.out i.2) (x i.1).toMul).val j.1).coeff j.2 =
      (Pi.single i (n i.1 : ℚ) : Fin m × G → ℚ) j
    rw [hconj, show π (Quotient.out i.2) = i.2 from Quotient.out_eq' i.2, hx']
    rcases i with ⟨i, g⟩
    rcases j with ⟨j, h⟩
    by_cases hij : i = j
    · subst j
      rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, smul_comm, smul_eq_mul, mul_one,
        MonoidAlgebra.coeff_smul_apply]
      change (n i : ℚ) * (MonoidAlgebra.single g (1 : ℚ)).coeff h = _
      simp [Pi.single_apply, Finsupp.single_apply, eq_comm, mul_ite]
    · simp [Ne.symm hij]
  rw [hcoeff]
  exact Pi.linearIndependent_single_of_ne_zero (fun i ↦ by exact_mod_cast hn i.1)

end SectionConjecture.Standard
