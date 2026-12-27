import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import SectionConjecture.AbelianVarieties.Cyclic
import SectionConjecture.AbelianVarieties.RationalPoints
import SectionConjecture.Masser.S9.Bridge.Laws
import SectionConjecture.Phase2.HighScales
import SectionConjecture.Phase2.NeronTatePairing
import Mathlib.NumberTheory.Height.NumberField

/-!
# Northcott's theorem for finitely generated groups of points

Let `G` be an abelian variety over a field `k` algebraic over `ℚ`, embedded in a projective space
by sections `s` of a line bundle. A finitely generated subgroup of `G(k)` has only finitely many
points of bounded Weil height, and so only finitely many points of bounded height norm. §2 of
*The Abelian Zilber–Pink Conjecture* (24 September 2026) uses this for the real height space.

The points of a finitely generated group have homogeneous coordinates in one number field: a
translation is given by finitely many tuples of forms in the coordinates
(`Masser.Bridge.exists_law`), so adjoin to `ℚ` the coefficients for the generators and the
coordinates of the origin. Then apply Mathlib's theorem of Northcott for number fields to the
ratios of the coordinates.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.Phase2

open AV Scheme LineBundle

variable {k : Type} [Field k] {G : AbVar k} {σ : Type} {L : G.sch.left.Line}
  {s : σ → G.sch.left.Raw}

/-- A point is determined by its homogeneous coordinates in a projective embedding. -/
theorem eq_of_eval_eq_mul (hs : L.Generates s) (hi : IsImmersion (prod.lift G.sch.hom hs.hom))
    {y z : G.Point k} {c : k} (hc : c ≠ 0)
    (h : ∀ i, (schemePt y).eval (s i) = c * (schemePt z).eval (s i)) : y = z := by
  have h₁ : G.sch.hom.pt (schemePt y) = G.sch.hom.pt (schemePt z) :=
    Scheme.pt.ext ((Over.w (Additive.toMul y)).trans (Over.w (Additive.toMul z)).symm)
  have h₂ : hs.hom.pt (schemePt y) = hs.hom.pt (schemePt z) := by
    refine (hs.hasCoords.rep (schemePt y)).unique ?_
    have e : (fun i => (schemePt y).eval (s i)) =
        (Units.mk0 c hc) • fun i => (schemePt z).eval (s i) := funext h
    rw [e]
    exact (hs.hasCoords.rep (schemePt z)).unit_smul _
  have e : (prod.lift G.sch.hom hs.hom).pt (schemePt y) =
      (prod.lift G.sch.hom hs.hom).pt (schemePt z) := by
    refine Scheme.pt.ext (prod.hom_ext ?_ ?_)
    · rw [Scheme.pt.hom_pt, Scheme.pt.hom_pt, Category.assoc, Category.assoc, prod.lift_fst]
      exact congrArg Scheme.pt.hom h₁
    · rw [Scheme.pt.hom_pt, Scheme.pt.hom_pt, Category.assoc, Category.assoc, prod.lift_snd]
      exact congrArg Scheme.pt.hom h₂
  exact congrArg Additive.ofMul
    (Over.OverMorphism.ext (congrArg Scheme.pt.hom (Scheme.Hom.pt_injective _ e)))

/-- The value of a polynomial in the sections at a rational point. -/
theorem eval_polyRaw_schemePt (y : G.Point k) (P : MvPolynomial σ k) :
    (schemePt y).eval (G.sch.hom.polyRaw s P) =
      MvPolynomial.eval (fun i => (schemePt y).eval (s i)) P := by
  rw [Scheme.pt.eval_polyRaw, toRingHom_pt_schemePt_k]
  rfl

/-- A form with coefficients in a subfield takes values in the subfield, up to a power of the
common factor of the coordinates. -/
theorem pow_mul_eval_mem {K : Type*} [Field K] (F : Subfield K) {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) (hF : ∀ e, P.coeff e ∈ F) {c : K} {x : σ → K}
    (hx : ∀ i, c * x i ∈ F) : c ^ d * MvPolynomial.eval x P ∈ F := by
  have e : c ^ d * MvPolynomial.eval x P = MvPolynomial.eval (fun i => c * x i) P := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hd : ∑ i ∈ m.support, m i = d := by
      have := hP (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
    ring
  rw [e, MvPolynomial.eval_eq]
  exact F.sum_mem fun m _ => F.mul_mem (hF m) (F.prod_mem fun i _ => F.pow_mem (hx i) _)

/-- A morphism `u : G → G` preserves rationality of homogeneous coordinates over every subfield
containing a certain finite set. -/
theorem exists_finite_forall_rational [Finite σ] (hs : L.Generates s)
    (hi : IsImmersion (prod.lift G.sch.hom hs.hom)) (u : G.sch ⟶ G.sch) :
    ∃ S : Set k, S.Finite ∧ ∀ F : Subfield k, S ⊆ F → ∀ y : G.Point k,
      (∃ c : k, c ≠ 0 ∧ ∀ i, c * (schemePt y).eval (s i) ∈ F) →
      ∃ c : k, c ≠ 0 ∧ ∀ i,
        c * (schemePt (Additive.ofMul (Additive.toMul y ≫ u) : G.Point k)).eval (s i) ∈ F := by
  have : CompactSpace G.sch.left := (quasiCompact_iff_compactSpace G.sch.hom).mp inferInstance
  have : QuasiSeparatedSpace G.sch.left := quasiSeparatedSpace_of_quasiSeparated G.sch.hom
  have : IsClosedImmersion (prod.lift G.sch.hom hs.hom) :=
    Standard.isClosedImmersion_of_isImmersion _ _
  obtain ⟨J, _, d, P, hP, hlaw⟩ := Masser.Bridge.exists_law hs G.sch.hom (hs.pull u.left)
  refine ⟨⋃ j, ⋃ i, Set.range (P j i).coeff, Set.finite_iUnion fun j => Set.finite_iUnion
    fun i => ?_, fun F hF y ⟨c, hc, hy⟩ => ?_⟩
  · exact (AddMonoidAlgebra.coeff (P j i)).finite_range
  obtain ⟨⟨j, hj⟩, hprop⟩ := hlaw (schemePt y)
  obtain ⟨a, ha⟩ := hprop j
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hj (by rw [ha, zero_smul])
  refine ⟨c ^ d * a, mul_ne_zero (pow_ne_zero _ hc) ha0, fun i => ?_⟩
  have e : a * (schemePt (Additive.ofMul (Additive.toMul y ≫ u) : G.Point k)).eval (s i) =
      MvPolynomial.eval (fun i => (schemePt y).eval (s i)) (P j i) := by
    rw [← eval_polyRaw_schemePt]
    refine Eq.trans ?_ (congrFun ha i).symm
    rw [Pi.smul_apply, smul_eq_mul, ← Scheme.pt.eval_pt]
    rfl
  rw [mul_assoc, e]
  exact pow_mul_eval_mem F (hP j i) (fun m => hF (Set.mem_iUnion₂.mpr ⟨j, i, m, rfl⟩)) hy

/-- The points of a finitely generated subgroup of `G(k)` have homogeneous coordinates in one
subfield generated by finitely many elements. -/
theorem exists_finite_forall_closure_rational [Finite σ] (hs : L.Generates s)
    (hi : IsImmersion (prod.lift G.sch.hom hs.hom)) {T : Set (G.Point k)} (hT : T.Finite) :
    ∃ S : Set k, S.Finite ∧ ∀ F : Subfield k, S ⊆ F → ∀ y ∈ AddSubgroup.closure T,
      ∃ c : k, c ≠ 0 ∧ ∀ i, c * (schemePt y).eval (s i) ∈ F := by
  choose S hS hSF using fun a : G.Point k => exists_finite_forall_rational hs hi (shift a)
  have hshift (a y : G.Point k) :
      (Additive.ofMul (Additive.toMul y ≫ shift a) : G.Point k) = y - a := by
    apply image_injective
    rw [← shift_image]
    rfl
  refine ⟨Set.range (fun i => (schemePt (0 : G.Point k)).eval (s i)) ∪
    ⋃ a ∈ T, S a ∪ S (-a), (Set.finite_range _).union
      (hT.biUnion fun a _ => (hS a).union (hS (-a))), fun F hF y hy => ?_⟩
  have hF' (a) (ha : a ∈ T) : S a ∪ S (-a) ⊆ (F : Set k) :=
    (Set.subset_biUnion_of_mem (u := fun a => S a ∪ S (-a)) ha).trans
      (Set.subset_union_right.trans hF)
  induction hy using AddSubgroup.closure_induction_left with
  | zero => exact ⟨1, one_ne_zero, fun i => by
      rw [one_mul]
      exact hF (Or.inl ⟨i, rfl⟩)⟩
  | add_left a ha y _ ih =>
    have := hSF (-a) F (Set.subset_union_right.trans (hF' a ha)) y ih
    rwa [hshift, sub_neg_eq_add, add_comm] at this
  | neg_add_cancel a ha y _ ih =>
    have := hSF a F (Set.subset_union_left.trans (hF' a ha)) y ih
    rwa [hshift, sub_eq_neg_add] at this

/-- **Northcott's theorem** for points with homogeneous coordinates in a number field `F ⊆ k`:
only finitely many have bounded Weil height. -/
theorem finite_weilHeight_le_of_rational [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite σ]
    (hs : L.Generates s) (hi : IsImmersion (prod.lift G.sch.hom hs.hom))
    (F : IntermediateField ℚ k) [FiniteDimensional ℚ F] (B : ℝ) :
    {y : G.Point k | (∃ c : k, c ≠ 0 ∧ ∀ i, c * (schemePt y).eval (s i) ∈ F) ∧
      weilHeight s y ≤ B}.Finite := by
  have : NumberField F := ⟨⟩
  choose i₀ hi₀ using fun y : G.Point k => Function.ne_iff.mp (eval_ne_zero_k G hs y)
  let r (y : G.Point k) (i : σ) : k :=
    (schemePt y).eval (s i) / (schemePt y).eval (s (i₀ y))
  let T : Set F := {a | Height.logHeight₁ a ≤ Module.finrank ℚ F * B}
  have hT : T.Finite := NumberField.finite_setOfPred_logHeight₁_le F _
  refine Set.Finite.of_finite_image (f := r) ((Set.Finite.pi' fun _ : σ =>
    hT.image (algebraMap F k)).subset ?_) fun y _ z _ hyz => ?_
  · rintro _ ⟨y, ⟨⟨c, hc, hy⟩, hB⟩, rfl⟩ i
    let x (i : σ) : F := ⟨_, hy i⟩
    refine ⟨x i / x (i₀ y), ?_, ?_⟩
    · have hx : weilHeight s y = Height.logHeight x / Module.finrank ℚ F := by
        rw [← Arith.projectiveHeight_eq (Set.finite_range x),
          ← Arith.projectiveHeight_map (algebraMap F k) x]
        exact (Arith.projectiveHeight_mul (Set.finite_range _) hc).symm
      have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
      rw [hx, div_le_iff₀' hd] at hB
      change Height.logHeight₁ _ ≤ _
      rw [Height.logHeight₁_div_eq_logHeight]
      refine le_trans ?_ hB
      have := Height.logHeight_comp_le ![i, i₀ y] x
      convert this using 2
      ext j
      fin_cases j <;> rfl
    · rw [map_div₀]
      exact mul_div_mul_left _ _ hc
  · refine eq_of_eval_eq_mul hs hi (div_ne_zero (hi₀ y) (hi₀ z)) fun i => ?_
    have := congrFun hyz i
    have h₁ : (schemePt y).eval (s (i₀ y)) ≠ 0 := hi₀ y
    have h₂ : (schemePt z).eval (s (i₀ z)) ≠ 0 := hi₀ z
    simp only [r] at this
    field_simp at this ⊢
    exact this

/-- **Northcott's theorem for a height norm** (used in §2, `lemma:real-calculus`, of *The Abelian
Zilber–Pink Conjecture*, 24 September 2026, for the real height space): a finitely generated
group of points has only finitely many points of bounded height norm. See Hindry–Silverman,
*Diophantine Geometry*, Theorem B.2.3, for Northcott's theorem in projective space. -/
theorem IsHeightNorm.finite_norm_le [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : G.Point k →+ V}
    (hh : IsHeightNorm h) {T : Set (G.Point k)} (hT : T.Finite) (R : ℝ) :
    {y | y ∈ AddSubgroup.closure T ∧ ‖h y‖ ≤ R}.Finite := by
  obtain ⟨σ, hσ, L, s, hs, hi, c, hc, hcmp⟩ := hh
  obtain ⟨S, hS, hSF⟩ := exists_finite_forall_closure_rational hs hi hT
  let F := IntermediateField.adjoin ℚ S
  have := hS.to_subtype
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  refine (finite_weilHeight_le_of_rational hs hi F (c * (1 + R ^ 2))).subset
    fun y ⟨hy, hR⟩ => ⟨hSF F.toSubfield (IntermediateField.subset_adjoin ℚ S) y hy, ?_⟩
  refine (hcmp y).2.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  gcongr

/-- A height norm vanishes only on torsion points. -/
theorem IsHeightNorm.exists_nsmul_eq_zero [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : G.Point k →+ V}
    (hh : IsHeightNorm h) {q : G.Point k} (hq : h q = 0) : ∃ n : ℕ, 0 < n ∧ n • q = 0 := by
  have hmem (n : ℕ) : n • q ∈ AddSubgroup.closure {q} ∧ ‖h (n • q)‖ ≤ 0 :=
    ⟨nsmul_mem (AddSubgroup.subset_closure (Set.mem_singleton q)) n, by
      rw [map_nsmul, hq, nsmul_zero, norm_zero]⟩
  have hfin : (Set.range fun n : ℕ => n • q).Finite :=
    (hh.finite_norm_le (Set.finite_singleton q) 0).subset (Set.range_subset_iff.mpr hmem)
  by_contra hinf
  exact Set.infinite_range_of_injective (injective_nsmul_iff_not_isOfFinAddOrder.mpr
    fun ho => hinf (isOfFinAddOrder_iff_nsmul_eq_zero.mp ho)) hfin

end SectionConjecture.Phase2
