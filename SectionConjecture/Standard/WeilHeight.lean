import SectionConjecture.AbelianVarieties.NeronTate
import SectionConjecture.Standard.Projective
import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple

/-!
# The Weil height machine for `AV.weilHeight`

* `exists_projectiveHeight_le`: functoriality for a morphism to projective space. On a
  principal open `D(f)` contained in the unit locus of some `t i`, the ratios `t j / t i`
  are `a j / f ^ n` with `a j ∈ R` (`exists_goodDenom`). Finitely many such `f` generate
  the unit ideal (`exists_finset_goodDenom`), so at each point some `f` does not vanish and
  the coordinates are proportional to the values of the polynomials `a j` in the generators
  `r`. These have height `O(1 + h(r(x)))` (`exists_projectiveHeight_eval_le`).
* `weilHeight_mul`: the Segre identity `projectiveHeight_mul_tuple` for nonzero tuples,
  computed with local log-sups `Emb.logs`, which are multiplicative.
* `exists_abs_weilHeight_sub_le`, without cohomology. Let `w` generate `L` with
  `φ_w` a closed immersion. On `D(w i)` every section of `𝒪` is a polynomial in the ratios
  (surjectivity on the affine chart), so `w i ^ n * t j` is a homogeneous form in `w` on
  `D(w i)` (`exists_chart_rel`), hence globally after one more power of `w i`
  (`exists_rel`, by `LineBundle.Reg.kill`). The local bound
  `exists_projectiveHeight_le_of_rel` then gives `h(t) ≤ h(w) + C`. In general, twist both
  families by a very ample family `u` (`AbVar.isProjective`): `s ⊗ u` gives a closed
  immersion (Segre), and `weilHeight_mul` removes the twist.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence SectionConjecture

namespace SectionConjecture.Standard

section Local

open Scheme LineBundle Topology

variable {R : Type} [CommRing R] {σ : Type}

/-- On the principal open `D(f)`, the family `t` is proportional to the family `a` of
elements of `R`, up to the power `f ^ n`. -/
def GoodDenom (t : σ → (Sp R).Raw) (f : R) : Prop :=
  ∃ (i : σ) (n : ℕ) (a : σ → R), ∀ z : Sp R, IsUnit (Sp.raw f z) →
    IsUnit (t i z) ∧ ∀ j, Sp.raw f z ^ n * t j z = Sp.raw (a j) z * t i z

theorem raw_eq_germ_symm (s : Γ(Sp R, ⊤)) (z : Sp R) :
    Sp.raw (Sp.global.symm s) z = (Sp R).germOs ⊤ z trivial s := by
  rw [Sp.raw_eq_germ, RingEquiv.apply_symm_apply]

theorem exists_goodDenom [Finite σ] {L : (Sp R).Line} {t : σ → (Sp R).Raw}
    (ht : L.Generates t) (y : Sp R) : ∃ f, IsUnit (Sp.raw f y) ∧ GoodDenom t f := by
  obtain ⟨i, hi⟩ := ht.exists_isUnit y
  have hu := (ht.reg i y).unitize hi
  have hw := fun j => (Sp R).regAt_𝒪.mp (hu.frame_iff.mp (ht.reg j y))
  choose U hyU sec hsec using hw
  have hsec' : ∀ j z (hz : z ∈ U j), ((unitize (t i))⁻¹).val z * t j z =
      (Sp R).germOs (U j) z hz (sec j) := fun j z hz => hsec j z hz
  have hev : ∀ᶠ z in 𝓝 y, IsUnit (t i z) ∧ ∀ j, z ∈ U j :=
    ((ht.reg i y).eventually_isUnit hi).and
      (Filter.eventually_all.mpr fun j => (U j).isOpen.mem_nhds (hyU j))
  obtain ⟨V, hVsub, hVo, hyV⟩ := mem_nhds_iff.mp hev
  obtain ⟨_, ⟨s, rfl⟩, hys, hsV⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen (Sp R)))
      (show y ∈ (⟨V, hVo⟩ : (Sp R).Opens) from hyV)
  have hsU : ∀ j, (Sp R).basicOpen s ≤ U j := fun j z hz => (hVsub (hsV hz)).2 j
  obtain ⟨⟨b, hb⟩, hb'⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers s) (fun j => (Sp R).presheaf.map (homOfLE (hsU j)).op (sec j))
  obtain ⟨n, rfl⟩ := hb
  choose a ha using hb'
  refine ⟨Sp.global.symm s, ?_, i, n, fun j => Sp.global.symm (a j), fun z hz => ?_⟩
  · rw [raw_eq_germ_symm]
    exact ((Sp R).mem_basicOpen_top s y).mp hys
  rw [raw_eq_germ_symm] at hz
  have hz' : z ∈ (Sp R).basicOpen s := ((Sp R).mem_basicOpen_top s z).mpr hz
  obtain ⟨hti, hzU⟩ := hVsub (hsV hz')
  refine ⟨hti, fun j => ?_⟩
  have hA : (Sp R).germOs ⊤ z trivial (a j) =
      (Sp R).germOs ⊤ z trivial s ^ n * (Sp R).germOs (U j) z (hzU j) (sec j) := by
    have := congrArg ((Sp R).germOs _ z hz') (ha j)
    simp only [Algebra.smul_def, map_mul, map_pow, RingHom.algebraMap_toAlgebra] at this
    rw [(Sp R).germOs_res, (Sp R).germOs_res, (Sp R).germOs_res] at this
    exact this
  have hinv : (unitize (t i)).val z * ((unitize (t i))⁻¹).val z = 1 := by
    rw [← Pi.mul_apply, Units.mul_inv]
    rfl
  have e1 : t j z = t i z * (((unitize (t i))⁻¹).val z * t j z) := by
    rw [← mul_assoc, ← unitize_apply hti, hinv, one_mul]
  rw [raw_eq_germ_symm, raw_eq_germ_symm, e1, hsec' j z (hzU j), hA]
  ring

theorem not_mem_of_isUnit_raw {f : R} {y : Sp R} (hf : IsUnit (Sp.raw f y)) :
    f ∉ y.asIdeal := by
  have h : y ∈ (Sp R).basicOpen (Sp.global f) :=
    ((Sp R).mem_basicOpen_top _ y).mpr (by rw [Sp.raw_eq_germ] at hf; exact hf)
  rw [show Sp.global f = (Scheme.ΓSpecIso (CommRingCat.of R)).inv f from rfl,
    basicOpen_eq_of_affine] at h
  exact (PrimeSpectrum.mem_basicOpen _ _).mp h

theorem exists_finset_goodDenom [Finite σ] {L : (Sp R).Line} {t : σ → (Sp R).Raw}
    (ht : L.Generates t) :
    ∃ S : Finset R, (∀ f ∈ S, GoodDenom t f) ∧ (1 : R) ∈ Ideal.span (S : Set R) := by
  have htop : Ideal.span {f | GoodDenom t f} = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf, hg⟩ := exists_goodDenom ht (⟨M, hM.isPrime⟩ : PrimeSpectrum R)
    exact not_mem_of_isUnit_raw hf (hle (Ideal.subset_span hg))
  have h1 : (1 : R) ∈ Ideal.span {f | GoodDenom t f} := htop ▸ Submodule.mem_top
  obtain ⟨S, hS, h1⟩ := Submodule.mem_span_finite_of_mem_span h1
  exact ⟨S, fun f hf => hS hf, h1⟩

/-- Evaluating the relation of `GoodDenom` at a point with values in a field. -/
theorem eval_of_goodDenom {A : Type} [Field A] {t : σ → (Sp R).Raw} {f : R} {i : σ} {n : ℕ}
    {a : σ → R} (h : ∀ z : Sp R, IsUnit (Sp.raw f z) →
      IsUnit (t i z) ∧ ∀ j, Sp.raw f z ^ n * t j z = Sp.raw (a j) z * t i z)
    (x : (Sp R).pt A) (hx : x.toRingHom f ≠ 0) :
    x.eval (t i) ≠ 0 ∧
      ∀ j, x.toRingHom f ^ n * x.eval (t j) = x.toRingHom (a j) * x.eval (t i) := by
  have hz : IsUnit (Sp.raw f x.support) := by
    refine isUnit_of_map_unit x.evalOs _ ?_
    rw [← Scheme.pt.eval_def, Sp.eval_raw]
    exact hx.isUnit
  obtain ⟨hi, hj⟩ := h _ hz
  refine ⟨(hi.map x.evalOs).ne_zero, fun j => ?_⟩
  have := congrArg x.evalOs (hj j)
  simp only [map_mul, map_pow] at this
  rw [← Sp.eval_raw, ← Sp.eval_raw, Scheme.pt.eval_def, Scheme.pt.eval_def,
    Scheme.pt.eval_def, Scheme.pt.eval_def]
  exact this

theorem exists_ne_zero_of_one_mem {A : Type} [Field A] {S : Finset R}
    (h1 : (1 : R) ∈ Ideal.span (S : Set R)) (g : R →+* A) : ∃ f ∈ S, g f ≠ 0 := by
  by_contra h
  push Not at h
  have : Ideal.span (S : Set R) ≤ RingHom.ker g :=
    Ideal.span_le.mpr fun f hf => RingHom.mem_ker.mpr (h f hf)
  exact one_ne_zero ((map_one g).symm.trans (RingHom.mem_ker.mp (this h1)))

end Local

section Heights

open Arith MvPolynomial

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem exists_height_eval_le {ι : Type} [Fintype ι] (Q : MvPolynomial ι K) :
    ∃ C₀ C₁ : ℝ, ∀ y : ι → K, height (eval y Q) ≤ C₀ + C₁ * affineHeight y := by
  refine ⟨Real.log Q.support.card + ∑ d ∈ Q.support, height (Q.coeff d),
    ∑ d ∈ Q.support, ∑ i, (d i : ℝ), fun y => ?_⟩
  rw [eval_eq']
  calc height (∑ d ∈ Q.support, Q.coeff d * ∏ i, y i ^ d i)
      ≤ Real.log Q.support.card + ∑ d ∈ Q.support, height (Q.coeff d * ∏ i, y i ^ d i) :=
        height_sum_le _ _
    _ ≤ Real.log Q.support.card + ∑ d ∈ Q.support,
          (height (Q.coeff d) + ∑ i, (d i : ℝ) * affineHeight y) := by
        gcongr with d hd
        refine (height_mul_le _ _).trans (add_le_add_right ((height_prod_le _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _)
        rw [height_pow]
        exact mul_le_mul_of_nonneg_left (height_le_affineHeight (Set.finite_range y) i)
          (Nat.cast_nonneg _)
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul]
        ring

theorem exists_projectiveHeight_eval_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (Q : κ → MvPolynomial ι K) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ι → K,
      projectiveHeight (fun k => eval y (Q k)) ≤ B * (1 + affineHeight y) := by
  choose C₀ C₁ hC using fun k => exists_height_eval_le (Q k)
  refine ⟨∑ k, (|C₀ k| + |C₁ k|), Finset.sum_nonneg fun k _ => by positivity, fun y => ?_⟩
  have hA := affineHeight_nonneg y
  calc projectiveHeight (fun k => eval y (Q k))
      ≤ affineHeight (fun k => eval y (Q k)) := projectiveHeight_le_affineHeight _
    _ ≤ ∑ k, height (eval y (Q k)) := affineHeight_le_sum _
    _ ≤ ∑ k, (|C₀ k| + |C₁ k|) * (1 + affineHeight y) := by
        refine Finset.sum_le_sum fun k _ => (hC k y).trans ?_
        nlinarith [le_abs_self (C₀ k), le_abs_self (C₁ k), abs_nonneg (C₀ k),
          abs_nonneg (C₁ k)]
    _ = _ := by rw [Finset.sum_mul]

end Heights

section HeightBounds

open Real Arith

variable {K : Type*} [Field K]

lemma Emb.logs_mul_tuple {ι ι' : Type*} [Finite ι] [Finite ι'] (v : Emb K) {x : ι → K}
    {y : ι' → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.logs (fun a : ι × ι' => x a.1 * y a.2) = v.logs x + v.logs y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have h1 : 0 < ⨆ i, v.abv (x i) :=
    (v.abv.pos hi).trans_le (Finite.le_ciSup (fun i => v.abv (x i)) i)
  have h2 : 0 < ⨆ j, v.abv (y j) :=
    (v.abv.pos hj).trans_le (Finite.le_ciSup (fun j => v.abv (y j)) j)
  simp only [Emb.logs]
  rw [iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v.abv x y, Real.log_mul h1.ne' h2.ne']

/-- The Segre identity: the height of the multiplication table is the sum of the
heights. -/
theorem projectiveHeight_mul_tuple [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι ι' : Type*}
    [Finite ι] [Finite ι'] {x : ι → K} {y : ι' → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveHeight (fun a : ι × ι' => x a.1 * y a.2) =
      projectiveHeight x + projectiveHeight y := by
  have fx : (Set.range x).Finite := Set.finite_range x
  have fy : (Set.range y).Finite := Set.finite_range y
  rw [← Emb.mean_logs (Set.finite_range _), ← Emb.mean_logs fx, ← Emb.mean_logs fy,
    ← Emb.mean_add]
  congr 1
  funext v
  exact Emb.logs_mul_tuple v hx hy

/-- Local bound for the value of a homogeneous polynomial. -/
lemma Emb.abv_eval_le {σ : Type*} (v : Emb K) {g : MvPolynomial σ K} {n : ℕ}
    (hg : g.IsHomogeneous n) {W : σ → K} {a b e : ℝ} (hc : ∀ d, v.abv (g.coeff d) ≤ exp a)
    (hW : ∀ i, v.abv (W i) ≤ exp b) (he : (g.support.card : ℝ) ≤ exp e) :
    v.abv (MvPolynomial.eval W g) ≤ exp (v.arch e + (a + n * b)) := by
  rw [MvPolynomial.eval_eq]
  refine v.abv_sum_le_of_card he fun d hd => ?_
  refine v.abv_mul_le (hc d) ?_
  have hn : (n : ℝ) = ∑ i ∈ d.support, (d i : ℝ) := by
    rw [hg.degree_eq_sum_deg_support hd]
    push_cast
    rfl
  rw [hn, Finset.sum_mul]
  exact v.abv_prod_le fun i _ => v.abv_pow_le (hW i) _

/-- The relation bound: if `W i ^ N * T j = G (i, j) (W)` with `G` homogeneous of degree
`N + 1`, then `h(T) ≤ h(W) + C`, with `C` depending only on `G`. -/
theorem exists_projectiveHeight_le_of_rel [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {σ τ : Type*} [Finite σ] [Finite τ] {N : ℕ} {G : σ × τ → MvPolynomial σ K}
    (hG : ∀ k, (G k).IsHomogeneous (N + 1)) :
    ∃ C : ℝ, ∀ (W : σ → K) (T : τ → K), W ≠ 0 → T ≠ 0 →
      (∀ i j, W i ^ N * T j = MvPolynomial.eval W (G (i, j))) →
      projectiveHeight T ≤ projectiveHeight W + C := by
  have : Fintype (σ × τ) := Fintype.ofFinite _
  let c : (σ × τ) × (σ →₀ ℕ) → K := fun a => (G a.1).coeff a.2
  have hc : (Set.range c).Finite := by
    refine (Set.finite_iUnion fun k : σ × τ =>
      (AddMonoidAlgebra.coeff (G k)).finite_range).subset ?_
    rintro _ ⟨⟨k, d⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨k, d, rfl⟩
  let B : ℝ := 1 + ∑ k, ((G k).support.card : ℝ)
  have hB : 0 < B := by positivity
  refine ⟨log B + projectiveHeight c, fun W T hW hT hrel => ?_⟩
  have fW : (Set.range W).Finite := Set.finite_range W
  have fT : (Set.range T).Finite := Set.finite_range T
  let f : Emb K → ℝ := fun v => v.arch (log B) + (v.logs c + v.logs W)
  have hf : Emb.light f :=
    (Emb.light_arch _).add ((Emb.light_logs hc).add (Emb.light_logs fW))
  have hmean : Emb.mean K f = log B + projectiveHeight c + projectiveHeight W := by
    simp only [f]
    rw [Emb.mean_add, Emb.mean_add, Emb.mean_arch, Emb.mean_logs hc, Emb.mean_logs fW,
      add_assoc]
  rw [show projectiveHeight W + (log B + projectiveHeight c) = Emb.mean K f by
    rw [hmean]; ring]
  refine Emb.projectiveHeight_le fT hT hf fun v j => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hW
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i => v.abv (W i))
  have hpos : 0 < ⨆ i, v.abv (W i) :=
    (v.abv.pos hi).trans_le (Finite.le_ciSup (fun i => v.abv (W i)) i)
  have hWi : v.abv (W i₀) = exp (v.logs W) := by
    rw [Emb.logs, ← hi₀, exp_log (hi₀ ▸ hpos)]
  have he : ((G (i₀, j)).support.card : ℝ) ≤ exp (log B) := by
    rw [exp_log hB]
    have := Finset.single_le_sum (f := fun k => ((G k).support.card : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ (i₀, j))
    simp only [B]
    linarith
  have hval := SectionConjecture.Standard.Emb.abv_eval_le v (hG (i₀, j)) (W := W)
    (fun d => v.abv_le_exp_logs hc ((i₀, j), d)) (v.abv_le_exp_logs fW) he
  rw [← hrel, map_mul, map_pow, hWi, ← exp_nat_mul] at hval
  have : v.arch (log B) + (v.logs c + ↑(N + 1) * v.logs W) =
      ↑N * v.logs W + f v := by
    simp only [f]
    push_cast
    ring
  rw [this, exp_add] at hval
  exact le_of_mul_le_mul_left hval (exp_pos _)

end HeightBounds

theorem projectiveHeight_mul_le_of_isAlgebraic {E ι : Type} [Field E] [CharZero E] [Finite ι]
    (c : E) (x : ι → E) (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    Arith.projectiveHeight (fun i => c * x i) ≤ Arith.projectiveHeight x := by
  by_cases hc : IsAlgebraic ℚ c
  · let K := algebraicClosure ℚ E
    let x' : ι → K := fun i => ⟨x i, mem_algebraicClosure_iff.mpr (hx i)⟩
    let c' : K := ⟨c, mem_algebraicClosure_iff.mpr hc⟩
    calc Arith.projectiveHeight (fun i => c * x i)
        = Arith.projectiveHeight (fun i => K.val (c' * x' i)) := rfl
      _ = Arith.projectiveHeight (fun i => c' * x' i) := Arith.projectiveHeight_map _ _
      _ ≤ Arith.projectiveHeight x' := Arith.projectiveHeight_mul_le (Set.finite_range _) c'
      _ = Arith.projectiveHeight (fun i => K.val (x' i)) := (Arith.projectiveHeight_map _ _).symm
      _ = Arith.projectiveHeight x := rfl
  by_cases h0 : ∀ i, c * x i = 0
  · have : (fun i => c * x i) = fun _ : ι => algebraMap ℚ E 0 := by
      funext i
      simp [h0 i]
    rw [this, Arith.projectiveHeight_map, Arith.projectiveHeight_const]
    exact Arith.projectiveHeight_nonneg _
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  rw [Arith.projectiveHeight_junk]
  · exact Arith.projectiveHeight_nonneg _
  rintro ⟨hf, hpos⟩
  have h1 := (Arith.jointDegree_pos_iff_of_finite hf).mp hpos i
  have hxi : x i ≠ 0 := right_ne_zero_of_mul hi
  apply hc
  have : c = c * x i / x i := (mul_div_cancel_right₀ c hxi).symm
  rw [this, ← mem_algebraicClosure_iff (F := ℚ) (E := E)]
  exact div_mem (mem_algebraicClosure_iff.mpr h1) (mem_algebraicClosure_iff.mpr (hx i))

section Chart

open Scheme LineBundle PSpace

variable {X : Scheme.{0}} {R : Type} [CommRing R] {σ : Type} {L : X.Line} {w : σ → X.Raw}

/-- On the chart `D(w i)`, a section `t` of the bundle generated by `w` is a polynomial in
`w`, up to a power of `w i`. -/
theorem exists_chart_rel (hw : L.Generates w) (f : X ⟶ Sp R)
    [IsClosedImmersion (prod.lift f hw.hom)] (i : σ) {t : X.Raw} (ht : L.Reg t) :
    ∃ (n : ℕ) (q : MvPolynomial σ R), q.IsHomogeneous (n + 1) ∧
      ∀ x ∈ X.unitOpen (w i), w i x ^ n * t x = f.polyRaw w q x := by
  set g := prod.lift f hw.hom
  have hU : g ⁻¹ᵁ relChart (Sp R) i = X.unitOpen (w i) := hw.preimage_relChart f i
  set v : X.Rawˣ := unitize (w i)
  have hv : L.RegOn (X.unitOpen (w i)) v.val :=
    ((hw.reg i).regOn _).unitize fun x hx => isUnit_of_mem_unitOpen hx
  have hr : X.RegOn (g ⁻¹ᵁ relChart (Sp R) i) (↑(v⁻¹) * t) := by
    rw [hU]
    exact hv.frame_iff'.mp (ht.regOn _)
  obtain ⟨c, hc⟩ := g.app_surjective _ (isAffineOpen_relChart (Sp R) i) hr.sectionOf
  obtain ⟨n, q, hq, rfl⟩ := exists_chartPoly i c
  have hXq : (MvPolynomial.X i * q).IsHomogeneous (n + 1) := by
    simpa [add_comm] using (MvPolynomial.isHomogeneous_X R i).mul hq
  refine ⟨n, MvPolynomial.X i * q, hXq, fun x hx => ?_⟩
  have hx' : x ∈ g ⁻¹ᵁ relChart (Sp R) i := hU ▸ hx
  have hvx : v.val x = w i x := unitize_apply (isUnit_of_mem_unitOpen hx)
  have hvv : v.val x * (↑(v⁻¹) : X.Raw) x = 1 := by
    rw [← Pi.mul_apply, Units.mul_inv]
    rfl
  have e1 : f.polyRaw w q x = w i x ^ n * ((↑(v⁻¹) : X.Raw) x * t x) := by
    rw [hw.hasCoords.polyRaw_eq f hq, Pi.mul_apply, Hom.rawMap_apply,
      poly_eq i hq _ (show g x ∈ relChart (Sp R) i from hx'), map_mul, map_pow,
      Hom.mapOs_germOs, hc, RegOn.germOs_sectionOf, ← Hom.rawMap_apply, prod_lift_rawMap_relX,
      Pi.mul_apply, Pi.pow_apply, ← mul_assoc, ← mul_pow,
      ← Pi.mul_apply, hw.hasCoords.unit_mul i]
  rw [map_mul, Pi.mul_apply, Scheme.Hom.polyRaw_X, e1, ← hvx]
  calc v.val x ^ n * t x = v.val x ^ n * ((v.val x * (↑(v⁻¹) : X.Raw) x) * t x) := by
        rw [hvv, one_mul]
    _ = _ := by ring

/-- A chart relation holds globally after one more power of `w i`. -/
theorem exists_rel [CompactSpace X] [QuasiSeparatedSpace X] (hw : L.Generates w)
    (f : X ⟶ Sp R) [IsClosedImmersion (prod.lift f hw.hom)] (i : σ) {t : X.Raw}
    (ht : L.Reg t) :
    ∃ (n : ℕ) (q : MvPolynomial σ R), q.IsHomogeneous (n + 1) ∧
      w i ^ n * t = f.polyRaw w q := by
  obtain ⟨n, q, hq, e⟩ := exists_chart_rel hw f i ht
  have hd : (L ^ (n + 1)).Reg (w i ^ n * t - f.polyRaw w q) := by
    refine Reg.sub ?_ (f.reg_polyRaw hq hw.reg)
    rw [pow_succ]
    exact ((hw.reg i).pow n).mul ht
  obtain ⟨m, hm⟩ := (hw.reg i).kill hd fun x hx => by
    rw [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, e x hx, sub_self]
  refine ⟨m + n, MvPolynomial.X i ^ m * q, ?_, ?_⟩
  · simpa [add_comm, add_left_comm, add_assoc] using
      (MvPolynomial.isHomogeneous_X_pow i m).mul hq
  · rw [mul_sub, sub_eq_zero] at hm
    rw [map_mul, map_pow, Scheme.Hom.polyRaw_X, ← hm, pow_add, mul_assoc]

/-- Uniform chart relations: one exponent `N` for all `i` and `j`. -/
theorem exists_rel_uniform [CompactSpace X] [QuasiSeparatedSpace X] [Finite σ] {τ : Type}
    [Finite τ] (hw : L.Generates w) (f : X ⟶ Sp R) [IsClosedImmersion (prod.lift f hw.hom)]
    {t : τ → X.Raw} (ht : ∀ j, L.Reg (t j)) :
    ∃ (N : ℕ) (G : σ × τ → MvPolynomial σ R), (∀ k, (G k).IsHomogeneous (N + 1)) ∧
      ∀ i j, w i ^ N * t j = f.polyRaw w (G (i, j)) := by
  have := Fintype.ofFinite (σ × τ)
  choose n q hq e using fun k : σ × τ => exists_rel hw f k.1 (ht k.2)
  let N := Finset.univ.sup n
  have hn : ∀ k, n k ≤ N := fun k => Finset.le_sup (Finset.mem_univ k)
  refine ⟨N, fun k => MvPolynomial.X k.1 ^ (N - n k) * q k, fun k => ?_, fun i j => ?_⟩
  · have := (MvPolynomial.isHomogeneous_X_pow k.1 (N - n k)).mul (hq k)
    rwa [← add_assoc, Nat.sub_add_cancel (hn k)] at this
  · rw [map_mul, map_pow, Scheme.Hom.polyRaw_X, ← e (i, j), ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hn (i, j))]

end Chart

section Immersion

open Scheme LineBundle PSpace

variable {X S : Scheme.{0}}

/-- An immersion into projective space over `S`, through a proper map, is closed. -/
theorem isClosedImmersion_of_isImmersion {ι : Type} (f : X ⟶ S) [IsProper f]
    (g : X ⟶ PSpace ι) [Finite ι] [IsImmersion (prod.lift f g)] :
    IsClosedImmersion (prod.lift f g) := by
  have : IsProper (prod.lift f g) :=
    (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
  exact ⟨⟨(prod.lift f g).isEmbedding, (prod.lift f g).isClosedMap.isClosed_range⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The Segre product with an immersion is an immersion. -/
theorem isImmersion_prod_lift_segre {ι κ : Type} [Finite ι] [Finite κ] (f : X ⟶ S)
    (a : X ⟶ PSpace ι) (b : X ⟶ PSpace κ) [IsImmersion (prod.lift f b)] :
    IsImmersion (prod.lift f (prod.lift a b ≫ PSpace.segre ι κ)) := by
  have : IsImmersion (prod.lift f (prod.lift a b)) := by
    have : IsImmersion (prod.lift f (prod.lift a b) ≫ prod.map (𝟙 S) prod.snd) := by
      simpa [prod.lift_snd]
    exact .of_comp _ (prod.map (𝟙 S) prod.snd)
  have : IsImmersion (prod.map (𝟙 S) (PSpace.segre ι κ)) :=
    MorphismProperty.prod_map_mem (@IsImmersion : MorphismProperty Scheme)
      (by infer_instance) (by infer_instance)
  simpa using IsImmersion.comp (prod.lift f (prod.lift a b)) (prod.map (𝟙 S) (PSpace.segre ι κ))

theorem Generates.hom_mul {σ τ : Type} {L M : X.Line} {s : σ → X.Raw} {t : τ → X.Raw}
    (hs : L.Generates s) (ht : M.Generates t) :
    (hs.mul ht).hom = prod.lift hs.hom ht.hom ≫ PSpace.segre σ τ :=
  ((hs.mul ht).hom_eq_iff _).mpr (hs.hasCoords.segre ht.hasCoords)

end Immersion

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

theorem toRingHom_specMap {R : Type} [CommRing R] [Algebra F R] (g : R →ₐ[F] ℂ_[p]) :
    (⟨(specMap g).left⟩ : (spec F R).left.pt ℂ_[p]).toRingHom = g.toRingHom :=
  Sp.toRingHom_pt g.toRingHom

/-- Functoriality of the Weil height for a morphism to projective
space. Let `F` be a number field, `R` an `F`-algebra generated by a finite set `r`, and
`φ : Spec R → ℙ^σ` the morphism given by sections `t` generating a line bundle. Then
there is `B` with `h(φ(x)) ≤ B (1 + h(r(x)))` for every point `x` of `Spec R` with
algebraic coordinates, where `h(r(x))` is the affine height of the coordinates
`(ρ(x))_{ρ ∈ r}` of `x` in the embedding `Spec R ⊆ 𝔸^r`.

Hindry–Silverman, *Diophantine Geometry*, Theorem B.2.5(a): a rational map
`ℙ^n ⇢ ℙ^m` of degree `d` satisfies `h(φ(x)) ≤ d h(x) + O(1)` where it is defined.
Here `φ` is given by finitely many such rational maps (the ratios `t j / t i`, written
as quotients of polynomials in `r` on finitely many principal opens covering
`Spec R`); compare Bombieri–Gubler, *Heights in Diophantine Geometry*, §2.4 (the
Weil height machine, functoriality). -/
theorem exists_projectiveHeight_le [FiniteDimensional ℚ F] {R : Type} [CommRing R]
    [Algebra F R] {σ : Type} [Finite σ] {L : (spec F R).left.Line}
    {t : σ → (spec F R).left.Raw} (ht : L.Generates t) (r : Finset R)
    (hr : Algebra.adjoin F (r : Set R) = ⊤) :
    ∃ B : ℝ, ∀ g : R →ₐ[F] ℂ_[p], (∀ x, IsAlgebraic ℚ (g x)) →
      Arith.projectiveHeight
          (fun i => (⟨(specMap g).left⟩ : (spec F R).left.pt ℂ_[p]).eval (t i)) ≤
        B * (1 + Arith.affineHeight fun x : r => g x) := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨S, hS, h1⟩ := exists_finset_goodDenom (R := R) ht
  choose i n a ha using hS
  have hpoly : ∀ b : R, ∃ P : MvPolynomial r F,
      MvPolynomial.aeval (fun x : r => (x : R)) P = b := by
    intro b
    have hb : b ∈ Algebra.adjoin F (Set.range (fun x : r => (x : R))) := by
      rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hr]
      trivial
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    exact hb
  choose P hP using hpoly
  let K := algebraicClosure ℚ ℂ_[p]
  have hFK : F ≤ K.restrictScalars ℚ := fun c hc =>
    mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic (⟨c, hc⟩ : F)).algHom F.val)
  let ι : F →+* K := (IntermediateField.inclusion hFK).toRingHom
  let Q : S → σ → MvPolynomial r K := fun f j => (P (a f.1 f.2 j)).map ι
  choose B hB0 hB using fun f : S => exists_projectiveHeight_eval_le (Q f)
  refine ⟨∑ f, B f, fun g hg => ?_⟩
  set x : (spec F R).left.pt ℂ_[p] := ⟨(specMap g).left⟩
  have hx : x.toRingHom = g.toRingHom := toRingHom_specMap g
  obtain ⟨f, hfS, hf⟩ := exists_ne_zero_of_one_mem h1 g.toRingHom
  obtain ⟨hti, hrel⟩ := eval_of_goodDenom (ha f hfS) x (by rw [hx]; exact hf)
  rw [hx] at hrel
  let y : r → K := fun c => ⟨g c, mem_algebraicClosure_iff.mpr (hg c)⟩
  have hG : ∀ j, g (a f hfS j) = K.val (MvPolynomial.eval y (Q ⟨f, hfS⟩ j)) := by
    intro j
    rw [← hP (a f hfS j), ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      MvPolynomial.aeval_def, MvPolynomial.eval_map]
    change _ = (K.val : K →+* ℂ_[p]) _
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  have hT : (fun j => x.eval (t j)) = fun j =>
      (x.eval (t (i f hfS)) / g f ^ n f hfS) * K.val (MvPolynomial.eval y (Q ⟨f, hfS⟩ j)) := by
    funext j
    have := hrel j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [← hG, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (show g f ≠ 0 from hf)),
      mul_comm _ (g f ^ _), this,
      mul_comm]
  rw [hT]
  calc _ ≤ Arith.projectiveHeight
        (fun j => K.val (MvPolynomial.eval y (Q ⟨f, hfS⟩ j))) :=
        projectiveHeight_mul_le_of_isAlgebraic _ _ fun j =>
          mem_algebraicClosure_iff.mp (MvPolynomial.eval y (Q ⟨f, hfS⟩ j)).2
    _ = Arith.projectiveHeight (fun j => MvPolynomial.eval y (Q ⟨f, hfS⟩ j)) :=
        Arith.projectiveHeight_map _ _
    _ ≤ B ⟨f, hfS⟩ * (1 + Arith.affineHeight y) := hB _ y
    _ = B ⟨f, hfS⟩ * (1 + Arith.affineHeight fun c : r => g c) := by
        rw [← Arith.affineHeight_map K.val y]
        rfl
    _ ≤ (∑ f, B f) * (1 + Arith.affineHeight fun c : r => g c) := by
        gcongr
        · have := Arith.affineHeight_nonneg fun c : r => g c
          linarith
        · exact Finset.single_le_sum (fun f _ => hB0 f) (Finset.mem_univ _)

local notation "F̄" => algebraicClosure F ℂ_[p]

section AbVarHeights

open Scheme LineBundle PSpace

variable (A : AbVar F)

theorem eval_schemePt_map (y : A.Point F̄) (r : A.sch.left.Raw) :
    (AV.schemePt (A.map F̄.val y)).eval r = F̄.val ((AV.schemePt y).eval r) := by
  have : IsLocalHom (F̄.val.toRingHom) :=
    ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩
  exact (AV.schemePt y).eval_map F̄.val.toRingHom r

theorem weilHeight_map {σ : Type} (s : σ → A.sch.left.Raw) (y : A.Point F̄) :
    AV.weilHeight s (A.map F̄.val y) =
      Arith.projectiveHeight fun i => (AV.schemePt y).eval (s i) := by
  simp only [AV.weilHeight, eval_schemePt_map]
  exact Arith.projectiveHeight_map _ _

theorem toRingHom_pt_schemePt (y : A.Point F̄) :
    (A.sch.hom.pt (AV.schemePt y)).toRingHom = algebraMap F F̄ := by
  have : A.sch.hom.pt (AV.schemePt y) = Sp.pt (algebraMap F F̄) :=
    Scheme.pt.ext (Over.w (Additive.toMul y))
  rw [this, Sp.toRingHom_pt]

theorem eval_ne_zero {σ : Type} {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}
    (hs : L.Generates s) (y : A.Point F̄) :
    (fun i => (AV.schemePt y).eval (s i)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hs.exists_isUnit (AV.schemePt y).support
  refine Function.ne_iff.mpr ⟨i, ?_⟩
  rw [Scheme.pt.eval_def]
  exact (hi.map (AV.schemePt y).evalOs).ne_zero

variable [FiniteDimensional ℚ F]

instance : Algebra.IsAlgebraic ℚ F̄ := Algebra.IsAlgebraic.trans ℚ F F̄

/-- For generating families `s` of `L` and `t` of `M`, the products `s i * t j` generate
`L ⊗ M` and the Weil height is additive: `h_{s ⊗ t} = h_s + h_t` (Segre embedding).

Hindry–Silverman, *Diophantine Geometry*, Theorem B.3.2(c); Bombieri–Gubler, *Heights in
Diophantine Geometry*, §2.4. -/
theorem weilHeight_mul {σ τ : Type} [Finite σ] [Finite τ]
    {L M : A.sch.left.Line} {s : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw}
    (hs : L.Generates s) (ht : M.Generates t) (y : A.Point F̄) :
    AV.weilHeight (fun i : σ × τ => s i.1 * t i.2) (A.map F̄.val y) =
      AV.weilHeight s (A.map F̄.val y) + AV.weilHeight t (A.map F̄.val y) := by
  rw [weilHeight_map, weilHeight_map, weilHeight_map]
  have key := projectiveHeight_mul_tuple (K := F̄) (eval_ne_zero A hs y) (eval_ne_zero A ht y)
  rw [← key]
  congr 1
  funext a
  exact map_mul _ _ _

/-- The core inequality: against a family giving a closed embedding, the Weil height of
any family generating an isomorphic bundle is bounded above up to `O(1)`. -/
theorem exists_weilHeight_le_of_isClosedImmersion {σ τ : Type} [Finite σ] [Finite τ]
    {L M : A.sch.left.Line} {w : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw}
    (hw : L.Generates w) (ht : M.Generates t) (e : M.Isomorphic L)
    [IsClosedImmersion (prod.lift A.sch.hom hw.hom)] :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      AV.weilHeight t (A.map F̄.val y) ≤ AV.weilHeight w (A.map F̄.val y) + C := by
  have : CompactSpace A.sch.left :=
    (quasiCompact_iff_compactSpace A.sch.hom).mp inferInstance
  have : QuasiSeparatedSpace A.sch.left := quasiSeparatedSpace_of_quasiSeparated A.sch.hom
  obtain ⟨u, rfl⟩ := isomorphic_iff.mp e
  obtain ⟨N, G, hG, hrel⟩ := exists_rel_uniform hw A.sch.hom (t := fun j => u.val * t j)
    fun j => reg_principalLine_mul.mpr (ht.reg j)
  obtain ⟨C, hC⟩ := exists_projectiveHeight_le_of_rel (K := F̄) (N := N)
    (G := fun k => (G k).map (algebraMap F F̄)) fun k => (hG k).map _
  refine ⟨C, fun y => ?_⟩
  rw [weilHeight_map, weilHeight_map]
  set x := AV.schemePt y
  have hu : x.eval u.val ≠ 0 := ((u.isUnit.map x.eval)).ne_zero
  have hT : (fun j => x.eval (u.val * t j)) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (eval_ne_zero A ht y)
    exact Function.ne_iff.mpr ⟨j, by simpa [map_mul] using mul_ne_zero hu hj⟩
  have key := hC (fun i => x.eval (w i)) (fun j => x.eval (u.val * t j)) (eval_ne_zero A hw y)
    hT fun i j => by
      rw [← map_pow, ← map_mul, hrel i j, Scheme.pt.eval_polyRaw, toRingHom_pt_schemePt,
        MvPolynomial.eval_map]
      rfl
  simp only [map_mul] at key
  rwa [Arith.projectiveHeight_mul (Set.finite_range _) hu] at key

/-- Two generating families of isomorphic line bundles give Weil heights differing by a
bounded amount on the algebraic points.

Hindry–Silverman, *Diophantine Geometry*, Theorem B.3.2(b); Bombieri–Gubler, *Heights in
Diophantine Geometry*, Theorem 2.4.11. -/
theorem exists_abs_weilHeight_sub_le {σ τ : Type} [Finite σ] [Finite τ]
    {L M : A.sch.left.Line} {s : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw}
    (hs : L.Generates s) (ht : M.Generates t) (e : L.Isomorphic M) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |AV.weilHeight s (A.map F̄.val y) - AV.weilHeight t (A.map F̄.val y)| ≤ C := by
  have := AbVar.isProjective A
  obtain ⟨P, hP⟩ := IsProjective.exists_isVeryAmple A.sch.hom
  obtain ⟨ι, _, g, hg, -⟩ := hP.exists_closed
  have hu := generates_pull_X g
  have key : ∀ {σ τ : Type} [Finite σ] [Finite τ] {L M : A.sch.left.Line}
      {s : σ → A.sch.left.Raw} {t : τ → A.sch.left.Raw} (hs : L.Generates s)
      (ht : M.Generates t), M.Isomorphic L → ∃ C : ℝ, ∀ y : A.Point F̄,
        AV.weilHeight t (A.map F̄.val y) ≤ AV.weilHeight s (A.map F̄.val y) + C := by
    intro σ τ _ _ L M s t hs ht e
    have : IsClosedImmersion (prod.lift A.sch.hom (hs.mul hu).hom) := by
      rw [Generates.hom_mul hs hu, generates_pull_X_hom]
      have := isImmersion_prod_lift_segre A.sch.hom hs.hom g
      exact isClosedImmersion_of_isImmersion _ _
    obtain ⟨C, hC⟩ := exists_weilHeight_le_of_isClosedImmersion A (hs.mul hu) (ht.mul hu)
      (e.mul (.refl _))
    refine ⟨C, fun y => ?_⟩
    have := hC y
    rw [weilHeight_mul A hs hu y, weilHeight_mul A ht hu y] at this
    linarith
  obtain ⟨C₁, h₁⟩ := key hs ht e.symm
  obtain ⟨C₂, h₂⟩ := key ht hs e
  refine ⟨max C₁ C₂, fun y => abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith [h₂ y, le_max_right C₁ C₂]
  · linarith [h₁ y, le_max_left C₁ C₂]

end AbVarHeights

end SectionConjecture.Standard
