import Mathlib.LinearAlgebra.Matrix.Rank
import SectionConjecture.Phase2.FiniteProjection.Degree
import SectionConjecture.Phase2.FiniteProjection.Parametrization

/-!
# The finite projection of one factor

The projection of one factor in §8 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`08-cut.tex`, lines 47–62), for the cone `V` of the common zeros of forms over an infinite field
`K` in an algebraic, algebraically closed extension `k`. If `V` is irreducible of dimension at
least `d + 1` and the forms have gradients of corank `d + 1` at a nonzero point `v` of `V`, then
there are `d + 1` linear forms over `K` which define a finite projection étale at `v`, together
with the formal parameters of `V` at `v` given by the projection, and the degree of the projection
is bounded in terms of the number of variables and the degrees of the forms (`exists_chart`).
-/

open MvPolynomial

namespace SectionConjecture.Phase2.FiniteProjection

variable {K k σ : Type} [Field K] [Field k] [Algebra K k] [Fintype σ]

/-- The extension of scalars of a linear form over `K`. -/
noncomputable def form (L : σ → K) : MvPolynomial σ k := lin (algebraMap K k ∘ L)

/-- The projection by the linear forms `L` is finite on the cone `V` and étale at `v`, and `φ` are
the formal parameters of `V` at `v` that it defines, dehomogenized by the first form. The number `U`
bounds the degree over the coordinates of the projection of each coordinate on `V`. -/
structure IsChart {d : ℕ} (V : Set (σ → k)) (v : σ → k) (L : Fin (d + 1) → σ → K)
    (φ : σ → MvPowerSeries (Fin d) k) (U : ℕ) : Prop where
  ne_zero : aeval v (form (k := k) (L 0)) ≠ 0
  center : ∀ j, MvPowerSeries.constantCoeff (φ j) = (aeval v (form (k := k) (L 0)))⁻¹ * v j
  first : aeval φ (form (k := k) (L 0)) = 1
  coords : ∀ i : Fin d, aeval φ (form (k := k) (L i.succ)) =
    MvPowerSeries.C ((aeval v (form (k := k) (L 0)))⁻¹ * aeval v (form (k := k) (L i.succ))) +
      MvPowerSeries.X i
  vanish : ∀ P ∈ vanishingIdeal k V, aeval φ P = 0
  mem_of_vanish : ∀ (P : MvPolynomial σ k) (n : ℕ), P.IsHomogeneous n → aeval φ P = 0 →
    P ∈ vanishingIdeal k V
  finite : (proj V fun i => algebraMap K k ∘ L i).toRingHom.IsIntegral
  relation : ∀ j, ∃ N ≤ U, ∃ G : MvPolynomial (Fin (d + 2)) K, G.IsHomogeneous N ∧ G ≠ 0 ∧
    ∀ w ∈ V, aeval (Fin.cons (w j) fun i => aeval w (form (k := k) (L i)) :
      Fin (d + 2) → k) G = 0

omit [Fintype σ] in
/-- Algebraic extensions of the coefficients do not decrease heights under contraction. -/
theorem height_le_height_comap [Algebra.IsAlgebraic K k] (I : Ideal (MvPolynomial σ k))
    [hI : I.IsPrime] : I.height ≤ (I.comap (map (algebraMap K k))).height := by
  let _ : Algebra (MvPolynomial σ K) (MvPolynomial σ k) := algebraMvPolynomial
  have : Algebra.IsIntegral K k :=
    ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral⟩
  let f : PrimeSpectrum (MvPolynomial σ k) → PrimeSpectrum (MvPolynomial σ K) :=
    PrimeSpectrum.comap (map (algebraMap K k))
  have hf : StrictMono f := fun p q hpq =>
    Ideal.IsIntegral.under_lt_under (R := MvPolynomial σ K) hpq
  have h := Order.height_le_height_apply_of_strictMono f hf ⟨I, hI⟩
  rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h
  exact h

variable {ι : Type} {d D : ℕ}

/-- The dimension of a variety at a point is at most the corank of the gradients of equations. -/
theorem card_le_height_add_of_rank [IsAlgClosed k] {V : Set (σ → k)}
    [(vanishingIdeal k V).IsPrime] {E : ι → MvPolynomial σ k}
    (hE : ∀ a, E a ∈ vanishingIdeal k V) {v : σ → k} (hv : v ∈ V)
    (hrank : Module.finrank k (Submodule.span k (Set.range fun a j => eval v (pderiv j (E a)))) +
      D = Fintype.card σ) :
    (Fintype.card σ : ℕ∞) ≤ (vanishingIdeal k V).height + D := by
  classical
  set I := vanishingIdeal k V
  set W := Submodule.span k (Set.range fun a j => eval v (pderiv j (E a)))
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  have hW'd : Module.finrank k W' = D := by
    have := Submodule.finrank_add_eq_of_isCompl hW'
    rw [Module.finrank_fintype_fun_eq_card, ← hrank] at this
    exact Nat.add_left_cancel this
  let b := Module.finBasisOfFinrankEq k W' hW'd
  let g : ι ⊕ Fin D → MvPolynomial σ k := Sum.elim E fun i => lin (b i : σ → k)
  have hg : Submodule.span k (Set.range fun t j => eval v (pderiv j (g t))) = ⊤ := by
    rw [eq_top_iff, ← hW'.sup_eq_top]
    refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨.inl a, rfl⟩
    · have h1 := congrArg (Submodule.map W'.subtype) b.span_eq
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h1
      rw [← h1, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨.inr i, funext fun j => ?_⟩
      simp [g, lin, Derivation.leibniz, pderiv_X, Pi.single_apply]
  refine card_le_height_add (v := v) (vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hv))
    (fun i => lin (b i : σ → k) - C (eval v (lin (b i : σ → k)))) ?_ fun i => by simp
  refine (vanishingIdeal_singleton_le_sup_sq v g hg).trans (sup_le_sup_right ?_ _)
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨a | i, rfl⟩
  · refine Ideal.mem_sup_left ?_
    have : eval v (E a) = 0 := (mem_vanishingIdeal_iff.mp (hE a)) v hv
    change E a - C (eval v (E a)) ∈ I
    rw [this, map_zero, sub_zero]
    exact hE a
  · exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)

/-- The bounded relations of `exists_relation` on the cone, over the field of definition. -/
theorem exists_relation_cone [Infinite K] [IsAlgClosed k] [Algebra.IsAlgebraic K k]
    {E : ι → MvPolynomial σ K}
    (hE : ∀ a, ∃ e ≤ D, (E a).IsHomogeneous e) {V : Set (σ → k)} (hV : IsCone V)
    (hVE : ∀ w, w ∈ V ↔ ∀ a, aeval w (E a) = 0) [hprime : (vanishingIdeal k V).IsPrime]
    (hdim : (Fintype.card σ : ℕ∞) ≤ (vanishingIdeal k V).height + (d + 1 : ℕ))
    (L : Fin (d + 1) → σ → K) (j : σ) :
    ∃ N ≤ relationBound (Fintype.card σ) D d, ∃ G : MvPolynomial (Fin (d + 2)) K,
      G.IsHomogeneous N ∧ G ≠ 0 ∧
      ∀ w ∈ V, aeval (Fin.cons (w j) fun i => aeval w (form (k := k) (L i)) :
        Fin (d + 2) → k) G = 0 := by
  have : Infinite k := Infinite.of_injective _ (algebraMap K k).injective
  let p := (vanishingIdeal k V).comap (map (algebraMap K k))
  have hpm {P : MvPolynomial σ K} : P ∈ p ↔ ∀ w ∈ V, aeval w P = 0 := by
    rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
    simp only [aeval_map_algebraMap]
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hrad : p = (Ideal.span (Set.range E)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    ext P
    rw [hpm, mem_vanishingIdeal_iff]
    refine forall_congr' fun w => imp_congr_left ?_
    rw [hVE, zeroLocus_span]
    simp
  have hpmin : (Ideal.span (Set.range E)).IsMinimalPrime p :=
    ⟨⟨hp, hrad ▸ Ideal.le_radical⟩, fun q ⟨hq, hEq⟩ _ => hrad ▸ hq.radical_le_iff.mpr hEq⟩
  have hhom (P : MvPolynomial σ K) (hP : P ∈ p) (N : ℕ) : homogeneousComponent N P ∈ p := by
    rw [Ideal.mem_comap] at hP ⊢
    have : map (algebraMap K k) (homogeneousComponent N P) =
        homogeneousComponent N (map (algebraMap K k) P) := by
      ext a
      simp only [coeff_map, coeff_homogeneousComponent]
      split_ifs <;> simp
    rw [this]
    exact homogeneousComponent_mem hV hP N
  let l : Fin (d + 2) → MvPolynomial σ K := Fin.cons (X j) fun i => lin (L i)
  obtain ⟨N, hN, G, hG, hG0, hGp⟩ := exists_relation (D := D) (d := d) (E := E)
    (fun a => by obtain ⟨e, he, h⟩ := hE a; exact h.totalDegree_le.trans he) p hpmin hhom
    (hdim.trans (by gcongr; exact height_le_height_comap _)) (l := l)
    (Fin.cases (isHomogeneous_X _ _) fun i => isHomogeneous_lin _)
  refine ⟨N, hN, G, hG, hG0, fun w hw => ?_⟩
  rw [← hpm.mp hGp w hw, ← AlgHom.comp_apply]
  congr 1
  ext1 i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [l]
  · simp [l, form]

/-- The kernel of the gradients has dimension the corank. -/
theorem exists_tangent [Finite ι] (w : ι → σ → k)
    (hrank : Module.finrank k (Submodule.span k (Set.range w)) + D = Fintype.card σ) :
    ∃ T : Submodule k (σ → k), Module.finrank k T ≤ D ∧
      ∀ t : σ → k, (∀ a, ∑ j, w a j * t j = 0) → t ∈ T := by
  have := Fintype.ofFinite ι
  let M : Matrix ι σ k := Matrix.of w
  refine ⟨LinearMap.ker M.mulVecLin, ?_, fun t ht => ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h2 : Module.finrank k (LinearMap.range M.mulVecLin) =
        Module.finrank k (Submodule.span k (Set.range w)) := Matrix.rank_eq_finrank_span_row M
    rw [h2, Module.finrank_fintype_fun_eq_card, ← hrank] at h1
    exact (Nat.add_left_cancel h1).le
  · ext a
    exact ht a

/-- **The finite projection of a factor**: linear forms over the field of definition give a finite
projection étale at the marked smooth point, with formal parameters and uniformly bounded coordinate
relations. This is the factorwise projection and completed-local-ring step of §8 (`08-cut.tex`,
lines 50–62 and 88–93). -/
theorem exists_chart [Finite ι] [Infinite K] [IsAlgClosed k] [Algebra.IsAlgebraic K k]
    {E : ι → MvPolynomial σ K}
    (hE : ∀ a, ∃ e ≤ D, (E a).IsHomogeneous e) {V : Set (σ → k)}
    (hVE : ∀ w, w ∈ V ↔ ∀ a, aeval w (E a) = 0) [hprime : (vanishingIdeal k V).IsPrime]
    {v : σ → k} (hv : v ∈ V) (hv0 : v ≠ 0)
    (hrank : Module.finrank k
      (Submodule.span k (Set.range fun a j => aeval v (pderiv j (E a)))) + (d + 1) =
        Fintype.card σ)
    (hdim : (vanishingIdeal k V).height + (d + 1 : ℕ) ≤ Fintype.card σ) :
    ∃ (L : Fin (d + 1) → σ → K) (φ : σ → MvPowerSeries (Fin d) k),
      IsChart V v L φ (relationBound (Fintype.card σ) D d) := by
  have : Infinite k := Infinite.of_injective _ (algebraMap K k).injective
  have hV : IsCone V := fun w hw c => (hVE _).mpr fun a => by
    obtain ⟨e, -, he⟩ := hE a
    rw [aeval_smul_of_isHomogeneous he, (hVE w).mp hw a, mul_zero]
  let E' : ι → MvPolynomial σ k := fun a => map (algebraMap K k) (E a)
  have hE'I (a : ι) : E' a ∈ vanishingIdeal k V := mem_vanishingIdeal_iff.mpr fun w hw =>
    (aeval_map_algebraMap k w (E a)).trans ((hVE w).mp hw a)
  have hgrad : (fun a j => eval v (pderiv j (E' a))) = fun a j => aeval v (pderiv j (E a)) := by
    funext a j
    rw [pderiv_map]
    exact aeval_map_algebraMap k v _
  rw [← hgrad] at hrank
  obtain ⟨T, hT, hTm⟩ := exists_tangent _ hrank
  have hdim' := card_le_height_add_of_rank hE'I hv hrank
  obtain ⟨L, hL0, hLT, hLq⟩ := exists_forms (K := K) hV T hv0 (d + 1) hT hdim'
  have hfin := proj_isIntegral hV (fun i => algebraMap K k ∘ L i) hLq
  set c := aeval v (form (k := k) (L 0)) with hc
  have hform (w : σ → k) (i : Fin (d + 1)) :
      aeval w (form (k := k) (L i)) = ∑ j, algebraMap K k (L i j) * w j := by
    simp [form]
  have hc0 : c ≠ 0 := by
    rw [hc, hform]
    exact hL0 0
  -- normalize the forms at the marked point and then scale back
  obtain ⟨φ', hφc, hφ0, hφi, hφV⟩ := exists_param hE'I hv
    (fun i j => c⁻¹ * algebraMap K k (L i j))
    (by simp only [mul_assoc]; rw [← Finset.mul_sum, ← hform, ← hc, inv_mul_cancel₀ hc0])
    hrank
    (fun t h1 h2 => hLT t (hTm t h1) fun i => by
      have := h2 i
      simp only [mul_assoc] at this
      rw [← Finset.mul_sum] at this
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hc0)) hdim
  let φ : σ → MvPowerSeries (Fin d) k :=
    (MvPowerSeries.C c⁻¹ : MvPowerSeries (Fin d) k) • φ'
  have hφL (i : Fin (d + 1)) : aeval φ (form (k := k) (L i)) =
      aeval φ' (lin fun j => c⁻¹ * algebraMap K k (L i j)) := by
    rw [form, aeval_lin, aeval_lin]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [φ, Pi.smul_apply, smul_eq_mul, map_mul, ← MvPowerSeries.c_eq_algebraMap,
      Function.comp_apply]
    ring
  have hφV' (P : MvPolynomial σ k) (hP : P ∈ vanishingIdeal k V) : aeval φ P = 0 := by
    rw [← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [aeval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous n P),
      hφV _ (homogeneousComponent_mem hV hP n), mul_zero]
  have hφi' (i : Fin d) : aeval φ (form (k := k) (L i.succ)) =
      MvPowerSeries.C (c⁻¹ * aeval v (form (k := k) (L i.succ))) + MvPowerSeries.X i := by
    rw [hφL, hφi, hform, Finset.mul_sum]
    simp only [mul_assoc]
  have hφ0' : aeval φ (form (k := k) (L 0)) = 1 := by rw [hφL, hφ0]
  refine ⟨L, φ, hc0, fun j => ?_, hφ0', hφi', hφV', fun P n hP h => ?_, hfin,
    exists_relation_cone hE hV hVE hdim' L⟩
  · simp [φ, hφc, hc]
  · exact mem_vanishingIdeal_of_aeval_param hV _ hfin hφ0' hφi' hφV' hP h

/-- Integrality of the coordinates over the linear forms, at any point of the cone with values in an
algebra. -/
theorem isIntegralElem_of_finite {d : ℕ} {V : Set (σ → k)} {L : Fin (d + 1) → σ → k}
    (h : (proj V L).toRingHom.IsIntegral) {B : Type*} [CommRing B] [Algebra k B] (u : σ → B)
    (hu : ∀ P ∈ vanishingIdeal k V, aeval u P = 0) (j : σ) :
    (aeval (R := k) fun i => aeval u (lin (L i))).toRingHom.IsIntegralElem (u j) := by
  obtain ⟨p, hp, hp0⟩ := h (Ideal.Quotient.mk _ (X j))
  refine ⟨p, hp, ?_⟩
  let Θ : MvPolynomial σ k ⧸ vanishingIdeal k V →ₐ[k] B :=
    Ideal.Quotient.liftₐ _ (aeval u) hu
  have hΘ (P : MvPolynomial σ k) : Θ (Ideal.Quotient.mk _ P) = aeval u P := rfl
  have h1 : (aeval (R := k) fun i => aeval u (lin (L i))) = Θ.comp (proj V L) := by
    ext1 i
    rw [AlgHom.comp_apply, proj, aeval_X, aeval_X, hΘ]
  have h2 := congrArg Θ hp0
  rw [map_zero] at h2
  rw [h1, ← h2]
  change _ = Θ.toRingHom _
  rw [Polynomial.hom_eval₂]
  congr 1
  exact ((hΘ (X j)).trans (aeval_X _ _)).symm

end SectionConjecture.Phase2.FiniteProjection
