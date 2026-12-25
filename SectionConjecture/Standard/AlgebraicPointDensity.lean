import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Unramified.Field
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian

/-!
# Algebraic points are dense in the `ℂ_p`-points of a smooth variety

Weak approximation for the Henselian field `ℚ̄_p`, whose completion is `ℂ_p`: on a smooth variety
over a number field `k ⊆ ℂ_p`, every `ℂ_p`-point is a limit of points with coordinates in `ℚ̄_p`
(`Standard.exists_tendsto_isAlgebraic_of_smooth`). Together with the compactness of `A(L)` for
finite extensions `L` of `ℚ_p`, this shows that `A(ℂ_p)` is torsion modulo every open subgroup
(`Standard.exists_scaledLaw_forall_exists_pos_nsmul_mem_chartBall`).

* `derivation_eval₂`: the chain rule for a derivation applied to a polynomial expression.
* `isAlgebraic_of_eval₂_eq_zero`: a common zero of polynomials with an invertible Jacobian minor
  is algebraic once the other coordinates and the coefficients are: its Kähler differentials
  vanish, so the field it generates is unramified, hence separable algebraic, over the algebraic
  closure of the base.
* `eventually_exists_aeval_zero_mem`: the implicit function theorem over a complete field, with
  the coordinates outside the minor prescribed.
* `exists_tendsto_isAlgebraic_of_smooth`: weak approximation, from a submersive presentation near
  the point.
-/

open MvPolynomial Filter Topology

namespace SectionConjecture.Standard

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- Chain rule for a derivation applied to the evaluation of a polynomial whose coefficients
it kills. -/
theorem derivation_eval₂ {R A M K : Type*} [CommRing R] [CommRing A] [AddCommGroup M]
    [Module A M] [CommRing K] [Algebra R A] [Module R M] [IsScalarTower R A M]
    (D : Derivation R A M) (φ : K →+* A) (hφ : ∀ c, D (φ c) = 0) (y : ι → A)
    (q : MvPolynomial ι K) :
    D (eval₂ φ y q) = ∑ i, eval₂ φ y (pderiv i q) • D (y i) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [hφ]
  | add q r hq hr => simp only [eval₂_add, map_add, hq, hr, add_smul, Finset.sum_add_distrib]
  | mul_X q j hq =>
    have h (i : ι) : eval₂ φ y (pderiv i (q * X j)) =
        eval₂ φ y q * (if j = i then 1 else 0) + y j * eval₂ φ y (pderiv i q) := by
      rw [(pderiv i).leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul,
        eval₂_mul, eval₂_X, Pi.single_apply]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    simp_rw [h, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [eval₂_mul, eval₂_X, D.leibniz, hq, add_comm]

/-- **Isolated solutions are algebraic.** Let `y` be a common zero of polynomials `p_b` whose
Jacobian minor `(∂p_b/∂X_{m a})(y)` is invertible, with coefficients and the coordinates `y_i`,
`i ∉ m(σ)`, algebraic over `K₀`. Then every coordinate of `y` is algebraic over `K₀`: in the field
`E = A(y)` over the algebraic closure `A` of `K₀`, the relations `∑_a ∂p_b/∂X_{m a} dy_{m a} = 0`
kill the Kähler differentials, so `E/A` is unramified, hence algebraic. -/
theorem isAlgebraic_of_eval₂_eq_zero {K₀ F K : Type} [Field K₀] [Field F] [Algebra K₀ F]
    [CommRing K] (φ : K →+* F) (hφ : ∀ c, IsAlgebraic K₀ (φ c)) (p : σ → MvPolynomial ι K)
    (y : ι → F) (hy : ∀ j, eval₂ φ y (p j) = 0) (m : σ → ι) (hm : Function.Injective m)
    (hdet : (Matrix.of fun a b => eval₂ φ y (pderiv (m a) (p b))).det ≠ 0)
    (hfree : ∀ i, i ∉ Set.range m → IsAlgebraic K₀ (y i)) (i : ι) : IsAlgebraic K₀ (y i) := by
  classical
  let A := algebraicClosure K₀ F
  let E := IntermediateField.adjoin A (Set.range y)
  let y' : ι → E := fun i => ⟨y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hA (z : F) (hz : IsAlgebraic K₀ z) : z ∈ A := mem_algebraicClosure_iff.mpr hz
  let ψ : A →+* E := algebraMap A E
  let φ' : K →+* E := ψ.comp ((φ.codRestrict A.toSubfield fun c => hA _ (hφ c)))
  have hval (q : MvPolynomial ι K) : ((eval₂ φ' y' q : E) : F) = eval₂ φ y q := by
    change E.val.toRingHom (eval₂ φ' y' q) = _
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  let D := KaehlerDifferential.D A E
  have hD0 (c : K) : D (φ' c) = 0 := D.map_algebraMap _
  have hfree' (i : ι) (hi : i ∉ Set.range m) : D (y' i) = 0 := by
    have : y' i = algebraMap A E ⟨y i, hA _ (hfree i hi)⟩ := rfl
    rw [this]
    exact D.map_algebraMap _
  -- the relations `∑_a M a b • D (y' (m a)) = 0`
  let M : Matrix σ σ E := Matrix.of fun a b => eval₂ φ' y' (pderiv (m a) (p b))
  have hrel (b : σ) : ∑ a, M a b • D (y' (m a)) = 0 := by
    have h := derivation_eval₂ D φ' hD0 y' (p b)
    have h0 : eval₂ φ' y' (p b) = 0 := Subtype.ext ((hval _).trans (hy b))
    rw [h0, D.map_zero] at h
    change ∑ a, eval₂ φ' y' (pderiv (m a) (p b)) • D (y' (m a)) = 0
    rw [h]
    have e := Finset.sum_image (s := Finset.univ) (g := m)
      (f := fun i => eval₂ φ' y' (pderiv i (p b)) • D (y' i)) (fun a _ b _ hab => hm hab)
    refine e.symm.trans (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_)
    rw [hfree' i fun ⟨a, ha⟩ => hi (ha ▸ Finset.mem_image_of_mem m (Finset.mem_univ a)), smul_zero]
  have hdetM : IsUnit M.det := by
    refine isUnit_iff_ne_zero.mpr fun h => hdet ?_
    have h' : E.val M.det = 0 := by rw [h, map_zero]
    rw [AlgHom.map_det] at h'
    convert h' using 2
    ext a b
    simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply]
    exact (hval _).symm
  have hdep (c : σ) : D (y' (m c)) = 0 := by
    have hinv := Matrix.mul_nonsing_inv M hdetM
    calc D (y' (m c)) = ∑ a, (M * M⁻¹) a c • D (y' (m a)) := by
          rw [hinv]; simp [Matrix.one_apply]
      _ = ∑ b, M⁻¹ b c • ∑ a, M a b • D (y' (m a)) := by
          simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
      _ = 0 := by simp [hrel]
  have hy' (i : ι) : D (y' i) = 0 := by
    by_cases hi : i ∈ Set.range m
    · obtain ⟨c, rfl⟩ := hi
      exact hdep c
    · exact hfree' i hi
  -- `D` vanishes on `E`
  have hDE (e : E) : D e = 0 := by
    obtain ⟨x, hx⟩ := e
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hy' i
    | algebraMap a => exact D.map_algebraMap a
    | add x x' hx hx' h h' =>
      exact (D.map_add ⟨x, hx⟩ ⟨x', hx'⟩).trans (by rw [h, h', add_zero])
    | mul x x' hx hx' h h' =>
      exact (D.leibniz ⟨x, hx⟩ ⟨x', hx'⟩).trans (by rw [h, h', smul_zero, smul_zero, add_zero])
    | inv x hx h =>
      exact (D.leibniz_inv ⟨x, hx⟩).trans (by rw [h, smul_zero])
  have : Subsingleton Ω[E⁄A] := by
    refine ⟨fun ω ω' => ?_⟩
    have hspan := KaehlerDifferential.span_range_derivation A E
    have hrange : Set.range (KaehlerDifferential.D A E) ⊆ {0} := by
      rintro _ ⟨e, rfl⟩
      exact hDE e
    have h0 : (⊤ : Submodule E Ω[E⁄A]) = ⊥ := by
      rw [← hspan, eq_bot_iff, Submodule.span_le]
      exact hrange.trans (by simp)
    have hω : ω ∈ (⊥ : Submodule E Ω[E⁄A]) := h0 ▸ Submodule.mem_top
    have hω' : ω' ∈ (⊥ : Submodule E Ω[E⁄A]) := h0 ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hω hω'
    rw [hω, hω']
  have : Algebra.FormallyUnramified A E := ⟨this⟩
  have : Algebra.EssFiniteType A E := by
    rw [IntermediateField.essFiniteType_iff]
    exact ⟨Finset.univ.image y, by simp [E]⟩
  have : Algebra.IsSeparable A E := Algebra.FormallyUnramified.isSeparable A E
  have hyA : IsAlgebraic A (y' i) := Algebra.IsAlgebraic.isAlgebraic _
  exact (hyA.algHom E.val).restrictScalars K₀


open scoped ContDiff in
open OAI.NumberTheory.Transcendence.PolyImplicit in
/-- **Implicit functions.** If the Jacobian minor `(∂p_b/∂X_{m a})(x)` at a common zero `x` is
invertible, the coordinates outside `m(σ)` can be prescribed near those of `x`: for every
neighbourhood `W` of `x`, every `t` near `(x_i)_{i ∉ m(σ)}` is `(y_i)_{i ∉ m(σ)}` for a common
zero `y ∈ W` (inverse function theorem for `y ↦ ((y_i)_{i ∉ m(σ)}, (p_b(y))_b)`). -/
theorem eventually_exists_aeval_zero_mem {K F : Type} [Field K] [NontriviallyNormedField F]
    [CompleteSpace F] [Algebra K F] (p : σ → MvPolynomial ι K) (x : ι → F)
    (hx : ∀ j, aeval x (p j) = 0) (m : σ → ι)
    (hdet : (Matrix.of fun a b ↦ aeval x (pderiv (m a) (p b))).det ≠ 0) {W : Set (ι → F)}
    (hW : W ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝 (fun i : {i // i ∉ Set.range m} ↦ x i), ∃ y ∈ W,
      (∀ i : {i // i ∉ Set.range m}, y i = t i) ∧ ∀ j, aeval y (p j) = 0 := by
  let J := {i // i ∉ Set.range m}
  let d (j : σ) : (ι → F) →L[F] F := fderiv F (fun y ↦ aeval y (p j)) x
  have hd (j : σ) : HasStrictFDerivAt (fun y : ι → F ↦ aeval y (p j)) (d j) x :=
    ((contDiff_aeval (n := ω) (p j)).analyticOnNhd x (Set.mem_univ _)).hasStrictFDerivAt
  have hdSingle (j : σ) (k : ι) : d j (Pi.single k 1) = aeval x (pderiv k (p j)) :=
    fderiv_aeval_single (p j) x k
  let f (y : ι → F) : (J → F) × (σ → F) := (fun i ↦ y i, fun j ↦ aeval y (p j))
  let D : (ι → F) →L[F] (J → F) × (σ → F) :=
    (ContinuousLinearMap.pi fun i : J ↦ ContinuousLinearMap.proj (i : ι)).prod
      (ContinuousLinearMap.pi d)
  have hf : HasStrictFDerivAt f D x :=
    (hasStrictFDerivAt_pi.mpr fun i : J ↦ hasStrictFDerivAt_apply (𝕜 := F) (i : ι) x).prodMk
      (hasStrictFDerivAt_pi.mpr hd)
  have hD : D.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨t, v⟩
    let A : Matrix σ σ F := Matrix.of fun a b ↦ aeval x (pderiv (m a) (p b))
    have hA : Function.Surjective A.vecMul :=
      Matrix.vecMul_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ι → F, y₀ = ∑ i : J, t i • Pi.single (i : ι) 1 := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ := hA (fun j ↦ v j - d j y₀)
    let y : ι → F := y₀ + ∑ a, u a • Pi.single (m a) 1
    refine ⟨y, Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)⟩
    · change y i = t i
      have him (a : σ) : m a ≠ (i : ι) := fun h ↦ i.2 ⟨a, h⟩
      simp [y, hy₀, him, Pi.single_apply, Finset.sum_apply, Subtype.coe_inj]
    · change d j y = v j
      simp only [y, map_add, map_sum, map_smul, smul_eq_mul, hdSingle j (m _)]
      have huj : (∑ a, u a * aeval x (pderiv (m a) (p j))) = v j - d j y₀ := by
        simpa [Matrix.vecMul_apply_eq_sum, A] using congrFun hu j
      rw [huj, add_sub_cancel]
  have himg : f '' W ∈ 𝓝 (f x) := by
    rw [← hf.map_nhds_eq_of_surj hD]
    exact Filter.image_mem_map hW
  have hfx : f x = ((fun i : J ↦ x i), 0) := Prod.ext rfl (funext hx)
  have htendsto : Tendsto (fun t : J → F ↦ (t, (0 : σ → F))) (𝓝 (fun i : J ↦ x i)) (𝓝 (f x)) := by
    rw [hfx]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [htendsto.eventually himg] with t ht
  obtain ⟨y, hyW, hy⟩ := ht
  exact ⟨y, hyW, fun i ↦ congrFun (congrArg Prod.fst hy) i,
    fun j ↦ congrFun (congrArg Prod.snd hy) j⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F] in
/-- A common zero of the relations of a presentation is a point of the algebra. -/
theorem exists_algHom_of_relations {S ι' σ' : Type} [CommRing S] [Algebra K S]
    (P : Algebra.Presentation K S ι' σ') (y : ι' → F) (hy : ∀ j, aeval y (P.relation j) = 0) :
    ∃ φ : S →ₐ[K] F, ∀ i, φ (P.val i) = y i := by
  have h : RingHom.ker (aeval (R := K) P.val).toRingHom ≤
      RingHom.ker (aeval (R := K) y).toRingHom := by
    change RingHom.ker (aeval (R := K) P.val) ≤ _
    rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact hy j
  refine ⟨AlgHom.liftOfSurjective _ P.aeval_val_surjective _ h, fun i ↦ ?_⟩
  have hi := DFunLike.congr_fun (AlgHom.liftOfSurjective_comp _ P.aeval_val_surjective _ h) (X i)
  simpa only [AlgHom.comp_apply, aeval_X] using hi

/-- **Weak approximation.** Let `k` be a number field with an embedding `k → ℂ_p`, and `S` a
smooth `k`-algebra. Every `ℂ_p`-point `b` of `Spec S` is a limit of `ℂ_p`-points whose
coordinates are algebraic over `ℚ_p`, that is, of `ℚ̄_p`-points; convergence means convergence of
every coordinate `x(s)`, `s ∈ S`.

This is weak approximation for the Henselian valued field `F = ℚ̄_p` and the smooth `F`-variety
`Spec (ℚ̄_p ⊗_k S)`: O. Gabber, P. Gille, L. Moret-Bailly, *Fibrés principaux sur les corps valués
henséliens*, Algebraic Geometry 1 (2014), Proposition 2.5.2 (arXiv:1309.6430), where `F̂ = ℂ_p`.

Proof: near `b`, `S[1/g]` has a submersive presentation (`exists_notMem_isStandardSmooth`). By
the implicit function theorem (`eventually_exists_aeval_zero_mem`), the coordinates outside the
Jacobian minor can be prescribed near those of `b`, and `ℚ̄_p` is dense in `ℂ_p`. The remaining
coordinates of such a zero are algebraic too (`isAlgebraic_of_eval₂_eq_zero`). -/
theorem exists_tendsto_isAlgebraic_of_smooth {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [NumberField k] [Algebra k ℂ_[p]] {S : Type} [CommRing S] [Algebra k S] [Algebra.Smooth k S]
    (b : S →ₐ[k] ℂ_[p]) :
    ∃ x : ℕ → S →ₐ[k] ℂ_[p], (∀ n s, IsAlgebraic ℚ_[p] (x n s)) ∧
      ∀ s, Tendsto (fun n => x n s) atTop (𝓝 (b s)) := by
  classical
  -- a submersive presentation of a neighbourhood `S[1/g]` of `b`
  have hp : (RingHom.ker b).IsPrime := RingHom.ker_isPrime _
  have : Algebra.IsSmoothAt k (RingHom.ker b) := by
    have h : (⟨RingHom.ker b, hp⟩ : PrimeSpectrum S) ∈ Algebra.smoothLocus k S := by
      rw [Algebra.smoothLocus_eq_univ]
      trivial
    exact h
  obtain ⟨g, hg, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k (RingHom.ker b)
  have hbg : b g ≠ 0 := fun h => hg (RingHom.mem_ker.mpr h)
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hstd.out
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  let T := Localization.Away g
  let hu : IsUnit (b.toRingHom g) := isUnit_iff_ne_zero.mpr hbg
  let bT : T →ₐ[k] ℂ_[p] :=
    { toRingHom := IsLocalization.Away.lift g hu
      commutes' := fun c => by
        rw [IsScalarTower.algebraMap_apply k S T]
        exact (IsLocalization.Away.lift_eq g hu (algebraMap k S c)).trans (b.commutes c) }
  have hbT (s : S) : bT (algebraMap S T s) = b s := IsLocalization.Away.lift_eq g hu s
  let x : ι → ℂ_[p] := fun i => bT (P.val i)
  have hx (j : σ) : aeval x (P.relation j) = 0 := by
    rw [← MvPolynomial.comp_aeval_apply, P.aeval_val_relation, map_zero]
  let det (y : ι → ℂ_[p]) : ℂ_[p] :=
    (Matrix.of fun a c ↦ aeval y (pderiv (P.map a) (P.relation c))).det
  have hdet : det x ≠ 0 := by
    have he : Matrix.of (fun a c ↦ aeval x (pderiv (P.map a) (P.relation c))) =
        (aeval x).mapMatrix P.jacobiMatrix := by
      ext a c
      simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, P.jacobiMatrix_apply]
    change (Matrix.of fun a c ↦ aeval x (pderiv (P.map a) (P.relation c))).det ≠ 0
    rw [he, ← AlgHom.map_det, ← MvPolynomial.comp_aeval_apply, ← P.algebraMap_apply,
      ← P.jacobian_eq_jacobiMatrix_det]
    exact (P.jacobian_isUnit.map bT).ne_zero
  have hcont (q : MvPolynomial ι k) : Continuous fun y : ι → ℂ_[p] => aeval y q :=
    (OAI.NumberTheory.Transcendence.PolyImplicit.contDiff_aeval (n := 0) q).continuous
  have hdetc : Continuous det :=
    Continuous.matrix_det (continuous_pi fun a => continuous_pi fun c => hcont _)
  -- tuples of algebraic numbers are dense
  let J := {i // i ∉ Set.range P.map}
  have halg (z : PadicAlgCl p) : IsAlgebraic ℚ_[p] (algebraMap (PadicAlgCl p) ℂ_[p] z) :=
    (Algebra.IsAlgebraic.isAlgebraic z).algHom (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])
  have hdense : DenseRange (Pi.map fun _ : J => algebraMap (PadicAlgCl p) ℂ_[p]) :=
    DenseRange.piMap fun _ => UniformSpace.Completion.denseRange_coe
  -- the approximating zeros
  have happrox (n : ℕ) : ∃ y : ι → ℂ_[p], dist y x < 1 / (n + 1) ∧ det y ≠ 0 ∧
      (∀ j, aeval y (P.relation j) = 0) ∧ ∀ i : J, IsAlgebraic ℚ_[p] (y i) := by
    have hW : Metric.ball x (1 / (n + 1)) ∩ {y | det y ≠ 0} ∈ 𝓝 x :=
      Filter.inter_mem (Metric.ball_mem_nhds _ (by positivity))
        (hdetc.isOpen_preimage _ isOpen_ne |>.mem_nhds hdet)
    have h := eventually_exists_aeval_zero_mem P.relation x hx P.map hdet hW
    obtain ⟨_, ht, z, rfl⟩ := mem_closure_iff_nhds.mp (hdense (fun i : J => x i)) _ h
    obtain ⟨y, ⟨hyx, hyd⟩, hyt, hy⟩ := ht
    exact ⟨y, hyx, hyd, hy, fun i => (hyt i).symm ▸ halg (z i)⟩
  choose y hyx hyd hy hyJ using happrox
  have hyalg (n : ℕ) (i : ι) : IsAlgebraic ℚ_[p] (y n i) := by
    refine isAlgebraic_of_eval₂_eq_zero (algebraMap k ℂ_[p]) (fun c => ?_) P.relation (y n)
      (hy n) P.map P.map_inj (hyd n) (fun i hi => hyJ n ⟨i, hi⟩) i
    exact ((Algebra.IsIntegral.isIntegral (R := ℚ) c).map
      (IsScalarTower.toAlgHom ℚ k ℂ_[p])).tower_top.isAlgebraic
  have hyx' : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => (hyx n).trans (lt_of_le_of_lt ?_ hN)⟩
    gcongr
  choose φ hφ using fun n => exists_algHom_of_relations P.toPresentation (y n) (hy n)
  choose q hq using fun s => P.aeval_val_surjective (algebraMap S T s)
  have hφq (n : ℕ) (s : S) :
      (φ n).comp (IsScalarTower.toAlgHom k S T) s = aeval (y n) (q s) := by
    rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ← hq, MvPolynomial.comp_aeval_apply]
    exact congrArg (fun v => aeval v (q s)) (funext fun i => hφ n i)
  have hbq (s : S) : aeval x (q s) = b s := by
    rw [← hbT s, ← hq, ← MvPolynomial.comp_aeval_apply]
  refine ⟨fun n => (φ n).comp (IsScalarTower.toAlgHom k S T), fun n s => ?_, fun s => ?_⟩
  · rw [hφq n s, ← mem_algebraicClosure_iff]
    refine MvPolynomial.eval₂_mem (fun d _ => ?_) fun i => mem_algebraicClosure_iff.mpr (hyalg n i)
    exact mem_algebraicClosure_iff.mpr ((Algebra.IsIntegral.isIntegral (R := ℚ) _).map
      (IsScalarTower.toAlgHom ℚ k ℂ_[p])).tower_top.isAlgebraic
  · have h := ((hcont (q s)).tendsto x).comp hyx'
    rw [hbq] at h
    exact h.congr fun n => (hφq n s).symm

end SectionConjecture.Standard
